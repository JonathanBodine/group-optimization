import GeneralDeltaChallenges.AstraDiskLanes
import Mathlib.Tactic.FinCases

/-! # Two transitive comparisons on the roles -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

theorem lanes : Lanes := by
  intro R _ n f size inj order equal
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  let w : Fin n := ⟨2,by omega⟩
  have uv : u < v := by change 0 < 1; decide
  have vw : v < w := by change 1 < 2; decide
  let r := fun a b ↦ f a u < f b v
  have read (a b) (i j) (lt : i < j) : f a i < f b j ↔ r a b :=
    order _ _ _ _ _ _ lt uv
  have different (a b) (i j) (lt : i < j) : f a i ≠ f b j :=
    fun eq ↦ lt.ne (Prod.mk.inj (inj (a₁ := (a,i)) (a₂ := (b,j)) eq)).2
  have rev (a b i j) (lt : i < j) (h : ¬ r a b) : f b j < f a i :=
    lt_of_le_of_ne (le_of_not_gt (fun e ↦ h ((read a b i j lt).mp e))) (different a b i j lt).symm
  have yes {a b c} (h : r a b) (k : r b c) : r a c :=
    (read _ _ u w (uv.trans vw)).mp (lt_trans h ((read b c v w vw).mpr k))
  have no {a b c} (h : ¬ r a b) (k : ¬ r b c) : ¬ r a c := by
    intro l
    exact ((rev b c v w vw k).trans (rev a b u v uv h)).not_ge
      ((read a c u w (uv.trans vw)).mpr l).le
  let L := fun a b ↦ (r a b ↔ r b a)
  have left {a b} (h : L a b) (c) : r a c ↔ r b c := by
    by_cases e : r a b
    · exact ⟨yes (h.mp e),yes e⟩
    exact not_iff_not.mp ⟨no (mt h.mpr e),no e⟩
  have right {a b} (h : L a b) (c) : r c a ↔ r c b := by
    by_cases e : r a b
    · exact ⟨fun k ↦ yes k e,fun k ↦ yes k (h.mp e)⟩
    exact not_iff_not.mp ⟨fun k ↦ no k e,fun k ↦ no k (mt h.mpr e)⟩
  have apart {a b} (h : r a b) (k : ¬ r b a) (i j) : f a i < f b j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (read _ _ _ _ lt).mpr h
    · apply (equal a b v i).mp
      by_cases e : r b b
      · exact (rev b a _ _ uv k).trans ((read _ _ _ _ uv).mpr e)
      exact ((read _ _ _ _ vw).mpr h).trans (rev b b _ _ vw e)
    exact rev b a _ _ gt k
  have byLane {a b} (h : r a b) (k : ¬ r b a) (c d) (p : L a c) (q : L b d) :=
    apart ((right q _).mp ((left p _).mp h)) (mt (left q _).mpr (mt (right p _).mpr k))
  refine ⟨L,⟨fun _ ↦ Iff.rfl,fun h ↦ h.symm,fun h k ↦
    (left h _).trans (k.trans (right h _).symm)⟩,?_,?_⟩
  · intro a b h
    by_cases p : r a b
    · exact .inl (byLane p (fun q ↦ h (iff_of_true p q)))
    have q : r b a := by by_contra q; exact h (iff_of_false p q)
    exact .inr fun _ _ x y ↦ byLane q p _ _ y x
  intro a
  by_cases h : r a a
  · exact .inl fun b c x y i j lt ↦
      (read _ _ _ _ lt).mpr ((right y _).mp ((left x _).mp h))
  exact .inr fun b c x y i j lt ↦ rev c b i j lt (mt (right x _).mpr (mt (left y _).mpr h))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
