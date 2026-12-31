import GeneralDeltaIP.InteriorStars.Basic
import GeneralDeltaIP.InteriorColor.Results
import GeneralDeltaIP.InteriorUniform.Results
import GeneralDeltaIP.InteriorSmall.Results

/-! # Recovering every deep star from the labelled potential space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

theorem off_colors (eq : LinearMap.range (Clique.cuts a z) = gradient n)
    (h : deep v) (u : Bits V) (off : ∀ e, ¬ hits v e → u (a e) = u (z e)) :
    ∃ c, ∀ e, ¬ hits v e → u (a e) = c ∧ u (z e) = c := by
  obtain ⟨e,he⟩ := miss h
  refine ⟨u (a e),?_⟩
  intro i hi
  have same : u (a i) = 1 ↔ u (a e) = 1 :=
    noSplit v _ h (uniform a z eq v u off) i e hi he
  have equal := (by decide : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y) _ _ same
  exact ⟨equal,(off i hi).symm.trans equal⟩

theorem singleton_star (eq : LinearMap.range (Clique.cuts a z) = gradient n)
    (h : deep v) (e : Edge n) (he : hits v e) {t : V} (touches : a e = t ∨ z e = t)
    (absent : ∀ i, ¬ hits v i → a i ≠ t ∧ z i ≠ t) :
    ∀ i, hits v i ↔ a i = t ∨ z i = t := by
  let y : Bits V := Pi.single t 1
  let x := Clique.cuts a z y
  have mem : x ∈ gradient n := by rw [← eq]; exact ⟨_,rfl⟩
  have active (i : Edge n) : x i ≠ 0 ↔ a i = t ∨ z i = t := by
    change y (a i) + y (z i) ≠ 0 ↔ _
    have ne := no_loops eq i
    by_cases ha : a i = t
    · subst t
      simp [y,ne.symm]
    by_cases hz : z i = t <;> simp [y,ha,hz]
  have zero (i) (hi : ¬ hits v i) : x i = 0 := by
    exact by_contra fun ne ↦ not_or.mpr (absent _ hi) ((active i).mp ne)
  intro i
  rw [← active]
  constructor
  · intro hi
    rw [starSmall v h x mem zero i e hi he]
    exact (active e).mpr touches
  exact fun nz ↦ by_contra fun miss ↦ nz (zero i miss)

theorem realStar : RealStar := by
  intro n V a z eq v h
  have mem : difference n (Pi.single v 1) ∈ LinearMap.range (Clique.cuts a z) := by
    rw [eq]
    exact ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := mem
  have changes (i) : u (a i) ≠ u (z i) ↔ hits v i := by
    rw [← single_value,← hu]
    change u (a i) ≠ u (z i) ↔ u (a i) + u (z i) ≠ 0
    exact (by decide : ∀ x y : ZMod 2, x ≠ y ↔ x + y ≠ 0) _ _
  obtain ⟨c,away⟩ := off_colors eq h u (fun i hi ↦ by_contra fun ne ↦ hi ((changes i).mp ne))
  obtain ⟨e,he⟩ := touch h
  have other : ∃ t, (a e = t ∨ z e = t) ∧ u t ≠ c := by
    by_cases h : u (a e) = c
    · exact ⟨z e,.inr rfl,fun r ↦ (changes _).mpr he (h.trans r.symm)⟩
    exact ⟨a e,.inl rfl,h⟩
  obtain ⟨t,touching,ne⟩ := other
  refine ⟨t,singleton_star eq h e he touching ?_⟩
  intro i hi
  exact ⟨fun eq ↦ ne (eq ▸ (away i hi).1),fun eq ↦ ne (eq ▸ (away i hi).2)⟩

end GroupOptimization.GeneralDeltaIP.Interior
