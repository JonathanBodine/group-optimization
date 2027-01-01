import GeneralDeltaIP.AstraWalks.Orient

/-! # Common orientation and sign after the exceptional contacts at zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open private Readings.contact from GeneralDeltaIP.BothReadings.Results

variable {B : Linkage D m} {e : (Fin r × Bool) ≃ Fin m} {u : State V → ℤ}

def touches (P : Linkage D n) (B : Linkage D m) (u : State V → ℤ) (b : Bool) (j : Fin m) :=
  univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∈ (B.paths j).verts ∧ x ∈ side u b

def clear (P : Linkage D n) (B : Linkage D m) (e : (Fin r × Bool) ≃ Fin m)
    (u : State V → ℤ) (j : Fin r) :=
  ∀ d, ∀ x ∈ (B.paths (e (j,d))).verts, tin u x ≤ 0 → 0 ≤ tout u x →
    ¬ (tin u x < tout u x ∨ P.UsesVertex x)

theorem quarter {η : ℝ} (h : Reads Q B e) {j : Fin r} (good : clear P B e u j)
    (big : j ∈ dense P Q η) :
    ∃ d b, η*n/4 ≤ ((touches P B u b (e (j,d))).card : ℝ) := by
  let F (w : Bool × Bool) := touches P B u w.2 (e (j,w.1))
  have sub : (univ.filter fun i ↦ ¬ Disjoint (used (P.paths i).verts)
      (used (Q.paths j).verts)) ⊆ univ.biUnion F := by
    intro i hi
    obtain ⟨d,x,m,t⟩ := Readings.contact (mem_filter.mp hi).2
    rw [← h] at t
    obtain ⟨b,k⟩ : ∃ b, x ∈ side u b := by
      by_cases a : 0 < tin u x
      · exact ⟨true,a⟩
      have c : tout u x < 0 := lt_of_not_ge fun le ↦ good d x t (not_lt.mp a) le (.inr ⟨i,m⟩)
      exact ⟨false,c⟩
    exact mem_biUnion.mpr ⟨(d,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,x,m,t,k⟩⟩
  obtain ⟨⟨d,b⟩,_,great⟩ := univ.exists_max_image (fun w ↦ (F w).card) univ_nonempty
  have le := (card_le_card sub).trans (card_biUnion_le_card_mul univ F _ great)
  have v : (univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [v] at le
  have up : η*n ≤ ((4*(F (d,b)).card : ℕ) : ℝ) :=
    (mem_filter.mp big).2.trans (by exact_mod_cast le)
  push_cast at up
  exact ⟨d,b,show η*n/4 ≤ ((F (d,b)).card : ℝ) by linarith⟩

theorem passes [Fintype V] {η : ℝ} (h : Reads Q B e) (t : Timed B.arcGraph u P)
    (m₀ : ℕ) (large : 5*n + 4*m₀ < (dense P Q η).card) :
    ∃ d b, ∃ J : Finset (Fin r), m₀ < J.card ∧
      (∀ j ∈ J, clear P B e u j) ∧
      ∀ j ∈ J, η*n/4 ≤ ((touches P B u b (e (j,d))).card : ℝ) := by
  let Z := univ.filter fun j ↦ ∃ x ∈ (B.paths j).verts, tin u x ≤ 0 ∧ 0 ≤ tout u x ∧
    (tin u x < tout u x ∨ P.UsesVertex x)
  have size : Z.card ≤ 3*n := timeExceptions t
  let W := Z.image fun j ↦ (e.symm j).1
  have bd : W.card ≤ 3*n := card_image_le.trans size
  let J := dense P Q η \ W
  have big : 4*m₀ < J.card := by
    have low : (dense P Q η).card - W.card ≤ J.card := le_card_sdiff ..
    omega
  have good (j) (hj : j ∈ J) : clear P B e u j := by
    intro d x m a b g
    exact (mem_sdiff.mp hj).2 (mem_image.mpr ⟨e (j,d),
      mem_filter.mpr ⟨mem_univ _,x,m,a,b,g⟩,by simp⟩)
  let F (w : Bool × Bool) := J.filter fun j ↦
    η*n/4 ≤ ((touches P B u w.2 (e (j,w.1))).card : ℝ)
  have sub : J ⊆ univ.biUnion F := by
    intro j hj
    obtain ⟨d,b,k⟩ := quarter h (good j hj) (mem_sdiff.mp hj).1
    exact mem_biUnion.mpr ⟨(d,b),mem_univ _,mem_filter.mpr ⟨hj,k⟩⟩
  obtain ⟨⟨d,b⟩,_,great⟩ := univ.exists_max_image (fun w ↦ (F w).card) univ_nonempty
  have le := (card_le_card sub).trans (card_biUnion_le_card_mul univ F _ great)
  rw [show (univ : Finset (Bool × Bool)).card = 4 by decide] at le
  exact ⟨d,b,F (d,b),by omega,fun j hj ↦ good _ (mem_filter.mp hj).1,
    fun _ m ↦ (mem_filter.mp m).2⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
