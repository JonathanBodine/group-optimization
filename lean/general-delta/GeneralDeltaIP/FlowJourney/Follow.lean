import GeneralDeltaChallenges.FlowJourney
import GeneralDeltaIP.FlowPartition.Results

/-! # Pricing any complete list of offers by a ranked path search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

namespace Journey

theorem follow (search : BoardSearch) (sound : BoardSound) (chain : ChainPrice)
    {m : Ω → ℕ} {w : ∀ i, Fin (m i) → (K i).Offer} {d : ∀ i, (K i).Word}
    {I : Ω → Type} {R : ∀ i, (K i).Roots (I i)} {A : ∀ i, Atlas (K i).n G}
    {H : AddSubgroup G} {τ b : Ω → ℚ} {D N B : ℕ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (base : Binary src (fun i ↦ (K i).keys (d i)))
    (start : BitData src (fun i ↦ (K i).nodeData e (K i).startNode))
    (stop : BitData src (fun i ↦ (K i).nodeData e ((K i).stopNode (d i))))
    (offers : BitData src (fun i ↦ .vec (m i) fun j ↦ (w i j).data e))
    (ok : ∀ i, (K i).Ready r)
    (all : ∀ i, Complete (w i) (d i) (R i) (A i) H (τ i) (b i) D N B) :
    ∃ u : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (u i).data) ∧
      ∀ i, let Q := board (w i) (d i)
        ((u i).yes → (K i).feasible (u i).x) ∧
          ∀ W, Q.Path Q.first W Q.last →
            (u i).yes ∧ cost (K i).T (u i).x ≤ cost (K i).T (d i) + (W.map Q.price).sum := by
  have paths := fun i ↦ sound (ok i) (all i)
  obtain ⟨yes,L,out,res⟩ := search chain e (J := K) (w := w) (d := d)
    seed.finish data.finish base.finish start stop offers (fun i ↦ (paths i).1)
  refine ⟨fun i ↦ ⟨yes i,(K i).overlay (d i) (retrieve (w i) (L i))⟩,
    bitData_iff.mp out,fun i ↦ ⟨fun h ↦ ((paths i).2 _ ((res i).1 h)).1,?_⟩⟩
  intro W hw
  obtain ⟨hy,le⟩ := (res i).2 W hw
  exact ⟨hy,(((paths i).2 _ ((res i).1 hy)).2).le.trans (add_le_add_right le _)⟩

omit [AddCommGroup G] in
theorem sparse {y : J.Word} (F : Finset (Fin J.s)) :
    (univ.filter fun j ↦ J.setAside F y j ≠ J.x j).card ≤ F.card := by
  apply card_le_card
  intro j hj
  by_contra h
  exact (mem_filter.mp hj).2 (by simp [setAside,h])

theorem ratio {t : Ω → ℚ} {U : ℕ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (numerator : Binary src (fun i ↦ .rat (t i))) (pos : 0 < U) :
    Binary src (fun i ↦ .rat (t i / U)) :=
  Binary.map seed numerator fun F a ↦ a.divQ (Run.const F U).castQ
    fun _ ↦ by exact_mod_cast pos.ne'

end Journey

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
