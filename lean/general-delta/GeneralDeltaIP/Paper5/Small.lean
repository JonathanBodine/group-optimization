import GeneralDeltaIP.Paper5.Cube

/-! # Low-degree functions are determined by the small subsets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
variable [AddCommGroup K] {f : Finset V → K}

omit [Fintype V] [DecidableEq V] in
theorem determined (deg : Degree d f) (small : ∀ X, X.card ≤ d → f X = 0) (X : Finset V) :
    f X = 0 := by
  obtain ⟨w,hw,he⟩ := deg
  have zero (Y : Finset V) : w Y = 0 := by
    induction Y using Finset.strongInductionOn with
    | _ Y ih =>
      by_cases lim : Y.card ≤ d
      · have h := small Y lim
        rw [he,evaluate,sum_eq_single Y] at h
        · exact h
        · exact fun Z hz ne ↦ ih Z (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hz,ne⟩)
        exact fun no ↦ (no (mem_powerset_self Y)).elim
      exact hw _ (by omega)
  simp [he,evaluate,zero]

theorem another (deg : Degree d f) (first : f ∅ ≠ 0) (S : Finset V) (many : d < S.card) :
    ∃ Y ⊆ S, Y.Nonempty ∧ f Y ≠ 0 := by
  by_contra! bad
  let u (X : Finset V) := S \ X
  have h : UnaryMap u := by
    intro v
    exact ⟨{v},by simp,fun X Y e ↦ by simp [u,e v (by simp)]⟩
  have all := determined (substitution deg h) (fun X small ↦ bad _ sdiff_subset
    (sdiff_nonempty.mpr (fun sub ↦ not_le.mpr many ((card_le_card sub).trans small)))) S
  exact first (by simpa [u] using all)

def thin (V : Type) [Fintype V] (d : ℕ) : Finset (Finset V) :=
  univ.filter (fun X ↦ X.card ≤ d)

theorem thinCard (V : Type) [Fintype V] (d : ℕ) :
    (thin V d).card ≤ (1+Fintype.card V)^d := by
  let read (a : Fin d → Option V) := univ.biUnion fun i ↦ (a i).toFinset
  have sub : thin V d ⊆ univ.image read := by
    intro S hs
    have lim := (mem_filter.mp hs).2
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin d) by simpa using lim)
    let f (i : Fin d) : Option V := if h : ∃ s, e s = i then some h.choose.val else none
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    ext x
    simp only [read,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : ∃ s, e s = i
      · rw [show f i = some h.choose.val from dite_eq_left h] at hi
        simp at hi
        subst x
        exact h.choose.property
      rw [show f i = none from dite_eq_right h] at hi
      simp at hi
    intro hx
    let s : S := ⟨x,hx⟩
    have h : ∃ y, e y = e s := ⟨s,rfl⟩
    refine ⟨e s,?_⟩
    rw [show f (e s) = some h.choose.val from dite_eq_left h,e.injective h.choose_spec]
    simp [s]
  exact (card_le_card sub).trans (card_image_le.trans (by
    simp [add_comm]))

end GroupOptimization.GeneralDeltaIP.Paper.S5
