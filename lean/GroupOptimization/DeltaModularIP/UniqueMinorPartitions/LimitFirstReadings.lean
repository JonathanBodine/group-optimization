import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterType
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitConsecutiveJump
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitFirstReadingsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)

include recD in
private theorem limitFirstReadings_aux_progress (x : ReadingRole p) :
    (∀ a b, D.Before (D.forward x) .lt x a x b) ∧
    D.Before (D.forward x) .eq x (D.first x) x (!D.first x) := by
  obtain ⟨R,pos,hx,_,_⟩ := limitFirstReadings_aux_sample D x x x recD
  obtain ⟨_,_,L,sep,hom⟩ := recD.2.2.2.2 R 3 pos
  let W := D.sample R 3
  have strand (i : Fin 3) (a : Bool) : W.strands.strand (W.site i x,a) = D.strand x :=
    (((hom i).2.2 x hx).2.2 a).1
  have before := limitFirstReadings_aux_before D hom (D.forward x) 0 1 hx hx rfl
  have same (a b) := (strand 0 a).trans (strand 1 b).symm
  have ne := limitFirstReadings_aux_apart D hom sep hx hx
  constructor
  · have base : D.Before (D.forward x) .lt x false x false := by
      have ff := limitFirstReadings_aux_before D hom true 0 1 hx hx rfl false false
      have dist := limitFirstReadings_aux_distinct W true _ _ (same false false)
        (fun eq ↦ ne (Prod.mk.inj eq).1)
      by_cases h : D.lt .lt x false x false
      · simp [ReadingLimit.forward,h,ReadingLimit.Before]
      have nlt := mt ff.mpr h
      rw [show D.forward x = false from decide_eq_false h]
      apply (limitFirstReadings_aux_before D hom false 0 1 hx hx rfl false false).mpr
      exact neg_lt_neg (lt_of_le_of_ne (le_of_not_gt nlt) (Ne.symm dist))
    exact fun a b ↦ (before a b).mpr (limitFirstReadings_aux_segments W L _ ne same
      ((before false false).mp base) a b)
  have eq := limitFirstReadings_aux_before D hom (D.forward x) 0 0 hx hx rfl
  have dist := limitFirstReadings_aux_distinct W (D.forward x) _ _
    ((strand 0 true).trans (strand 0 false).symm) (by simp)
  by_cases h : D.Before (D.forward x) .eq x true x false
  · rw [show D.first x = true from decide_eq_true h]
    exact h
  rw [show D.first x = false from decide_eq_false h]
  exact (eq false true).mpr
    (lt_of_le_of_ne (le_of_not_gt (mt (eq true false).mpr h)) (Ne.symm dist))

end

section

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)

include recD in
private theorem limitFirstReadings_aux_own (x y : ReadingRole p) (own : ReadingLimit.Own x y) :
    D.side .eq x (D.first x) y = some (D.forward x) ∧
    D.side .eq x (!D.first x) y = some (!D.forward x) ∧
    D.M (D.first x) x y = D.A.A₀ x y ∧ D.M (!D.first x) x y = D.A.A₁ x y := by
  have jump : D.M false x y + D.M true x y = 1 :=
    (limitConsecutiveJump_aux_spatial D recD x y).mpr own
  have ne : D.M (D.first x) x y ≠ D.M (!D.first x) x y := by
    have h := (show ∀ s t : ZMod 2, s + t = 1 → s ≠ t by decide) _ _ jump
    cases D.first x
    · exact h
    exact h.symm
  obtain ⟨progress,order⟩ := limitFirstReadings_aux_progress D recD x
  have flip := (limitFirstReadings_aux_switch D recD (D.forward x) 1 1 rfl order y).mp ne
  have opposite : some (D.forward x) ≠ some (!D.forward x) := by cases D.forward x <;> decide
  refine ⟨flip.1,flip.2,Eq.symm (of_not_not fun neq ↦ ?_),of_not_not fun neq ↦ ?_⟩
  · have sw := (limitFirstReadings_aux_switch D recD (D.forward x) 0 1 rfl
      (progress false (D.first x)) y).mp neq
    exact opposite (flip.1.symm.trans sw.2)
  have sw := (limitFirstReadings_aux_switch D recD (D.forward x) 1 2 rfl
    (progress (!D.first x) false) y).mp neq
  exact opposite (sw.1.symm.trans flip.2)

end

/-- Lemma D.42, Step 4(f) (First readings). Segments progress strictly. On own
ties the first and last readings see Ā⁰ and Ā¹, with the contact inside the segment.
The first bit is constant on a cluster. For any tie, jumping is equivalent to bracketing. -/
theorem limitFirstReadings {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (x : ReadingRole p) :
    (∀ a b, D.Before (D.forward x) .lt x a x b) ∧
    D.Before (D.forward x) .eq x (D.first x) x (!D.first x) ∧
    (∀ y, ReadingLimit.Own x y →
      D.side .eq x (D.first x) y = some (D.forward x) ∧
      D.side .eq x (!D.first x) y = some (!D.forward x) ∧
      D.M (D.first x) x y = D.A.A₀ x y ∧ D.M (!D.first x) x y = D.A.A₁ x y) ∧
    (∀ x' : ReadingRole p, x.1 = x'.1 → D.first x = D.first x') ∧
    ∀ y, D.A.jump x y = 1 ↔ D.Bracketed x y := by
  obtain ⟨progress,order⟩ := limitFirstReadings_aux_progress D _rec x
  refine ⟨progress,order,limitFirstReadings_aux_own D _rec x,?_,?_⟩
  · rintro ⟨Q,j⟩ same
    obtain ⟨P,i⟩ := x
    change P = Q at same
    subst Q
    have first (w : ReadingRole p) :
        (D.M false w w = D.A.A₀ w w → D.first w = false) ∧
        (D.M false w w = D.A.A₁ w w → D.first w = true) := by
      have own : ReadingLimit.Own w w := ⟨rfl,.inl rfl⟩
      obtain ⟨_,_,left,right⟩ := limitFirstReadings_aux_own D _rec w w own
      have ne := limitFirstReadings_aux_ne D (limitConsecutiveJump D _rec w w own)
      cases e : D.first w <;> rw [e] at left right
      · exact ⟨fun _ ↦ rfl,fun eq ↦ (ne (left.symm.trans eq)).elim⟩
      exact ⟨fun eq ↦ (ne (eq.symm.trans right)).elim,fun _ ↦ rfl⟩
    rcases limitClusterType D _rec P with h|h
    · exact ((first (P,i)).1 (h i i (.inl rfl))).trans
        ((first (P,j)).1 (h j j (.inl rfl))).symm
    exact ((first (P,i)).2 (h i i (.inl rfl))).trans
      ((first (P,j)).2 (h j j (.inl rfl))).symm
  intro y
  have test (a : Bool) : D.A.jump x y = 1 ↔
      D.side .lt x a y = some (D.forward x) ∧ D.side .gt x a y = some (!D.forward x) :=
    (limitConsecutiveJump_aux_hits D x y).symm.trans
      (limitFirstReadings_aux_switch D _rec (D.forward x) 0 2 rfl (progress a a) y)
  exact ⟨fun e a ↦ (test a).mp e,fun br ↦ (test false).mpr (br false)⟩

end GroupOptimization.DeltaModularIP
end
