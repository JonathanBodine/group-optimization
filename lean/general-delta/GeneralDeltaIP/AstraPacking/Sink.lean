import GeneralDeltaIP.AstraPacking.Wing

/-! # Orienting each edge away from a linearly labelled bank -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing GroupConstrainedIP
variable {D : Arena N n e} {I : Type} [Fintype I] {w : I → ℝ}
  {γ : (Fin N → ℤ) →+ G} {H : AddSubgroup G} {x : I → Fin n → ℤ} {k J : ℕ}

variable [Fintype G] (L : Layout D b l)

def ready (γ : (Fin N → ℤ) →+ G) (J : ℕ) (j : Fin l) (U : Finset (Fin b)) :=
  Rates (bank L U j γ) (large (bank L univ j γ) (rate (Fintype.card G) J))

theorem orient (couple : Coupled T D.E D.π) (groups : ContainsGroups (spectrum T γ) H)
    (ih : Below (spectrum T γ) H k) (rigid : Rigid (spectrum T γ))
    (f : Family D γ H x w) (big : (expense k (Fintype.card G) J : ℝ) < ∑ i, w i)
    (j : Fin l) : ready L γ J j (L.S.tree.branch j) ∨ ready L γ J j (L.S.tree.branch j)ᶜ := by
  let V := L.S.tree.branch j
  refine one_side groups ih rigid (join L j couple) (full L V j) (full L Vᶜ j)
    (sample L V j f) (sample L Vᶜ j f) (sample L univ j f) ?_ f.nn ?_ big
  · intro i
    change γ (restrict L V (x i)) + γ (restrict L Vᶜ (x i)) ∉ H
    have eq : restrict L V (x i) + restrict L Vᶜ (x i) = x i ∘ D.π := by
      ext a
      by_cases ha : L.home a ∈ V <;> simp [restrict,ha]
    rw [← map_add,eq]
    exact f.mark i
  · exact fun i a ↦ (f.atom i).unit (L.trace j a)

theorem sink (one : ∀ j, ready L γ J j (L.S.tree.branch j) ∨ ready L γ J j (L.S.tree.branch j)ᶜ) :
    ∃ u, ∀ j, L.S.incident u j → ready L γ J j (wing L.S u j) := by
  let good (v : Fin b) := ∀ j, L.S.tree.child j = v → ready L γ J j (L.S.tree.branch j)ᶜ
  let choices := univ.filter good
  have init : L.S.tree.root ∈ choices := mem_filter.mpr
    ⟨mem_univ _, fun j e ↦ (L.S.tree.not_root j e).elim⟩
  obtain ⟨u, hu, best⟩ := choices.exists_min_image (fun v ↦ (L.S.tree.down v).card)
    ⟨_, init⟩
  refine ⟨u, ?_⟩
  intro j hj
  rcases hj with hp|hc
  · have ne : L.S.tree.child j ≠ u := hp ▸ L.S.tree.distinct j
    rw [wing, ite_eq_right ne]
    apply (one j).resolve_right
    intro right
    have hg : good (L.S.tree.child j) := by
      intro i e
      rw [L.S.tree.injective e]
      exact right
    have le := best _ (mem_filter.mpr ⟨mem_univ _, hg⟩)
    rw [← hp] at le
    exact (L.S.tree.smaller j).not_ge le
  · rw [wing, ite_eq_left hc]
    exact (mem_filter.mp hu).2 j hc

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
