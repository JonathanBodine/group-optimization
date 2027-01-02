import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterArcs
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterClassesHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterInduced
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitFirstReadings

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)
  (x z : ReadingRole p) (gap : D.AdjacentSegments x z)

include recD gap in
private theorem limitGaps_aux_progress :
    x ≠ z ∧ D.forward x = D.forward z ∧
    (∀ a b, D.Before (D.forward x) .lt z a x b) ∧
    (∀ a b, D.Before (D.forward x) .lt x a z b) := by
  obtain ⟨R,pos,hx,hz,_⟩ := limitFirstReadings_aux_sample D x z x recD
  obtain ⟨_,_,L,sep,hom⟩ := recD.2.2.2.2 R 3 pos
  obtain ⟨a,b,face⟩ := gap.2.2 R 3 pos hx hz 0
  let W := D.sample R 3
  let f := limitFirstReadings_aux_pos W (D.forward x)
  have sx (i : Fin 3) (a : Bool) : W.strands.strand (W.site i x,a) = D.strand x :=
    (((hom i).2.2 x hx).2.2 a).1
  have sz (i : Fin 3) (a : Bool) : W.strands.strand (W.site i z,a) = D.strand x :=
    ((((hom i).2.2 z hz).2.2 a).1).trans gap.1.symm
  have same (c e) := (sz 0 c).trans (sx 1 e).symm
  have ne := limitFirstReadings_aux_apart D hom sep hz hx
  have inside (i : Fin 3) (c e) : f (W.site i x,c) < f (W.site i z,e) :=
    (limitFirstReadings_aux_before D hom _ i i hx hz gap.1 c e).mp
      (by
        rw [show compare i i = .eq from (show ∀ j : Fin 3, compare j j = .eq by decide) i]
        exact gap.2.1 c e)
  have next (c e) : f (W.site 0 x,c) < f (W.site 1 x,e) :=
    (limitFirstReadings_aux_before D hom _ 0 1 hx hx rfl c e).mp
      ((limitFirstReadings D recD x).1 c e)
  have step : f (W.site 0 z,b) < f (W.site 1 x,false) := by
    have dist := limitFirstReadings_aux_distinct W (D.forward x) _ _ (same b false)
      (fun eq ↦ ne (Prod.mk.inj eq).1)
    refine lt_of_le_of_ne (le_of_not_gt fun rev ↦ ?_) dist
    apply face.2.2 (W.site 1 x,false) ((sx 1 false).trans (sx 0 a).symm)
    have lt := next a false
    change min (W.strands.pos (W.site 0 x,a)) (W.strands.pos (W.site 0 z,b)) <
      W.strands.pos (W.site 1 x,false) ∧ W.strands.pos (W.site 1 x,false) <
      max (W.strands.pos (W.site 0 x,a)) (W.strands.pos (W.site 0 z,b))
    simp only [Fin.lt_def,Fin.val_min,Fin.val_max]
    change f (W.site 1 x,false) < f (W.site 0 z,b) at rev
    cases dir : D.forward x <;>
      simp only [f,limitFirstReadings_aux_pos,dir,Bool.false_eq_true,ite_false,ite_true] at lt rev <;>
      omega
  have across := limitFirstReadings_aux_segments W L (D.forward x) ne same step
  have pair := lt_trans (across false false) (inside 1 false false)
  have dir : D.forward x = D.forward z := by
    have ff := limitFirstReadings_aux_before D hom true 0 1 hz hz rfl false false
    change f (W.site 0 z,false) < f (W.site 1 z,false) at pair
    simp only [f,limitFirstReadings_aux_pos] at pair
    split at pair
    · rename_i h
      change D.forward x = true at h
      exact h.trans (decide_eq_true (ff.mpr pair)).symm
    rename_i h
    change ¬ D.forward x = true at h
    have rev : limitFirstReadings_aux_pos W true (W.site 1 z,false) <
        limitFirstReadings_aux_pos W true (W.site 0 z,false) := neg_lt_neg_iff.mp pair
    exact (Bool.eq_false_iff.mpr h).trans
      (decide_eq_false (fun h ↦ rev.not_ge (ff.mp h).le)).symm
  refine ⟨fun eq ↦ face.1 (congrArg (W.site 0) eq),dir,?_,?_⟩
  · intro c e
    exact (limitFirstReadings_aux_before D hom _ 0 1 hz hx gap.1.symm c e).mpr (across c e)
  intro c e
  exact (limitFirstReadings_aux_before D hom _ 0 1 hx hz gap.1 c e).mpr
    (lt_trans (next c false) (inside 1 false e))

end

section

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)

include recD

/-- A change between two readings determines the cross entries of every segment
bracketing them. All its rows on either side have the corresponding cross value. -/
private theorem limitGaps_aux_meet (d : Bool) (w : ReadingRole p) {x z y : ReadingRole p}
    {a b : Bool} (wx : D.strand w = D.strand x) (xz : D.strand x = D.strand z)
    (lt : D.Before d .eq x a z b) (ne : D.M a x y ≠ D.M b z y)
    (left : D.Before d .lt w false x a) (right : D.Before d .lt z b w false) :
    D.A.jump w y = 1 ∧ D.M a x y = D.A.A₀ w y ∧ D.M b z y = D.A.A₁ w y ∧
    ∀ c, (D.Before d .eq w c x a → D.M c w y = D.A.A₀ w y) ∧
      (D.Before d .eq z b w c → D.M c w y = D.A.A₁ w y) := by
  have sw := (limitFirstReadings_aux_switch D recD d 1 1 xz lt y).mp ne
  have opp : some d ≠ some (!d) := by cases d <;> decide
  have zw := (wx.trans xz).symm
  have first : D.M a x y = D.A.A₀ w y := by
    by_contra neq
    have e := (limitFirstReadings_aux_switch D recD d 0 1 wx left y).mp (Ne.symm neq)
    exact opp (sw.1.symm.trans e.2)
  have last : D.M b z y = D.A.A₁ w y := by
    by_contra neq
    have e := (limitFirstReadings_aux_switch D recD d 1 2 zw right y).mp neq
    exact opp (e.1.symm.trans sw.2)
  refine ⟨(limitConsecutiveJump_aux_hits D _ _).mp ?_,first,last,?_⟩
  · exact fun eq ↦ ne (first.trans (eq.trans last.symm))
  intro c
  constructor
  · intro ord
    rw [← first]
    by_contra neq
    have e := (limitFirstReadings_aux_switch D recD d 1 1 wx ord y).mp neq
    exact opp (sw.1.symm.trans e.2)
  intro ord
  rw [← last]
  by_contra neq
  have e := (limitFirstReadings_aux_switch D recD d 1 1 zw ord y).mp (Ne.symm neq)
  exact opp (e.1.symm.trans sw.2)

end

section

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)
  (x z : ReadingRole p) (gap : D.AdjacentSegments x z)

include recD gap in
private theorem limitGaps_aux_values :
    (∀ y, ReadingLimit.Own z y → D.A.jump x y = 1 ∧ ∀ a, D.M a x y = D.A.A₀ x y) ∧
    (∀ y, ReadingLimit.Own x y → D.A.jump z y = 1) ∧
    (∀ y, D.ChangesAtGap x z y → D.A.jump x y = 1 ∧ D.A.jump z y = 1 ∧
      ∀ a, D.M a x y = D.A.A₀ x y ∧ D.M a z y = D.A.A₁ z y) := by
  obtain ⟨_,dir,zx,xz⟩ := limitGaps_aux_progress D recD x z gap
  obtain ⟨px,ox,_⟩ := limitFirstReadings D recD x
  obtain ⟨pz,oz,_⟩ := limitFirstReadings D recD z
  rw [← dir] at pz oz
  have own (w y : ReadingRole p) (h : ReadingLimit.Own w y) :
      D.M (D.first w) w y ≠ D.M (!D.first w) w y := by
    obtain ⟨_,_,l,r⟩ := (limitFirstReadings D recD w).2.2.1 y h
    rw [l,r]
    exact limitFirstReadings_aux_ne D (limitConsecutiveJump D recD w y h)
  refine ⟨?_,?_,?_⟩
  · intro y h
    obtain ⟨jump,_,_,side⟩ := limitGaps_aux_meet D recD (D.forward x) x
      gap.1 rfl oz (own z y h) (xz _ _) (zx _ _)
    exact ⟨jump,fun a ↦ (side a).1 (gap.2.1 _ _)⟩
  · intro y h
    exact (limitGaps_aux_meet D recD (D.forward x) z
      gap.1.symm rfl ox (own x y h) (zx _ _) (xz _ _)).1
  intro y h
  have ord := gap.2.1 (!D.first x) (D.first z)
  obtain ⟨jx,l,_,sx⟩ := limitGaps_aux_meet D recD (D.forward x) x
    rfl gap.1 ord h (px _ _) (zx _ _)
  obtain ⟨jz,_,r,sz⟩ := limitGaps_aux_meet D recD (D.forward x) z
    gap.1.symm gap.1 ord h (zx _ _) (pz _ _)
  refine ⟨jx,jz,?_⟩
  intro a
  constructor
  · by_cases eq : a = !D.first x
    · exact eq ▸ l
    have eq' : a = D.first x := (show ∀ i j : Bool, i ≠ !j → i = j by decide) _ _ eq
    exact eq' ▸ (sx _).1 ox
  by_cases eq : a = D.first z
  · exact eq ▸ r
  have eq' : a = !D.first z := (show ∀ i j : Bool, i ≠ j → i = !j by decide) _ _ eq
  exact eq' ▸ (sz _).2 oz

private theorem limitGaps_aux_index {u v : Fin p → ℤ → ℤ}
    {classes : Setoid (Fin p)} (aligned : D.Aligned classes u v) (ne : x ≠ z)
    (adj : ∀ y, ReadingLimit.Own z y → D.A.jump x y = 1 ∧ ∀ a, D.M a x y = D.A.A₀ x y) :
    x.1 ≠ z.1 ∧ classes.r x.1 z.1 ∧ u x.1 x.2 = u z.1 z.2 ∧ D.Earlier x.1 z.1 := by
  obtain ⟨j,eq⟩ := adj z ⟨rfl,.inl rfl⟩
  have k := (adj (z.1,z.2-1) ⟨rfl,.inr (by dsimp; omega)⟩).1
  obtain ⟨cl,left⟩ := (aligned.2 x.1 z.1 x.2 z.2).mp j
  have right := ((aligned.2 x.1 z.1 x.2 (z.2-1)).mp k).2
  have ix : u x.1 x.2 = u z.1 z.2 := by
    rw [abs_eq_max_neg] at left right
    rcases limitClusterClasses_aux_formula (aligned.1 z.1) with f|f <;>
      have := f z.2 <;> have := f (z.2-1) <;> omega
  have diff : x.1 ≠ z.1 := by
    intro same
    rw [same] at ix
    apply ne
    refine Prod.ext same ?_
    rcases limitClusterClasses_aux_formula (aligned.1 z.1) with f|f <;>
      have := f x.2 <;> have := f z.2 <;> omega
  exact ⟨diff,cl,ix,diff,x.2,z.2,false,.inl ⟨j,eq false⟩⟩

include recD in
private theorem limitGaps_aux_outside (w y : ReadingRole p) (edge : D.A.jump w y = 1)
    (same : D.M false w y = D.M true w y) : w.1 ≠ y.1 := by
  rintro eq
  obtain ⟨P,i⟩ := w
  obtain ⟨Q,j⟩ := y
  change P = Q at eq
  subst Q
  have own : ReadingLimit.Own (P,i) (P,j) :=
    ⟨rfl,(limitClusterInduced D recD P i j).mp edge⟩
  have diff : D.M false (P,i) (P,j) + D.M true (P,i) (P,j) = 1 :=
    (limitConsecutiveJump_aux_spatial D recD _ _).mpr own
  rw [same,CharTwo.add_self_eq_zero] at diff
  exact zero_ne_one diff

private theorem limitGaps_aux_class {classes : Setoid (Fin p)} {u v : Fin p → ℤ → ℤ}
    (aligned : D.Aligned classes u v) {P Q : Fin p} (e : D.Earlier P Q) : classes.r P Q := by
  obtain ⟨_,i,j,_,⟨edge,_⟩|⟨edge,_⟩⟩ := e
  · exact ((aligned.2 P Q i j).mp edge).1
  exact classes.symm ((aligned.2 Q P i j).mp edge).1

end

/-- Lemma D.42, Step 4(g) (Gaps). Adjacent segments progress together on distinct,
ordered clusters at the same index. Each site meets the other's own ties. The ties
changing at the gap are exactly the two neighboring indices of every intervening
cluster, with Ā⁰ on the preceding segment and Ā¹ on the following one. -/
theorem limitGaps {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (classes : Setoid (Fin p)) (u v : Fin p → ℤ → ℤ) (_aligned : D.Aligned classes u v)
    (x x' : ReadingRole p) (_gap : D.AdjacentSegments x x') :
    D.forward x = D.forward x' ∧ (∀ a b, D.Before (D.forward x) .lt x' a x b) ∧
    (∀ y, ReadingLimit.Own x' y → D.A.jump x y = 1 ∧ ∀ a, D.M a x y = D.A.A₀ x y) ∧
    (∀ y, ReadingLimit.Own x y → D.A.jump x' y = 1) ∧
    x.1 ≠ x'.1 ∧ classes.r x.1 x'.1 ∧ u x.1 x.2 = u x'.1 x'.2 ∧ D.Earlier x.1 x'.1 ∧
    (∀ y, D.ChangesAtGap x x' y →
      D.A.jump x y = 1 ∧ D.A.jump x' y = 1 ∧ classes.r x.1 y.1 ∧
      ∀ a, D.M a x y = D.A.A₀ x y ∧ D.M a x' y = D.A.A₁ x' y) ∧
    ∀ y, D.ChangesAtGap x x' y ↔
      D.Earlier x.1 y.1 ∧ D.Earlier y.1 x'.1 ∧ |u x.1 x.2 - v y.1 y.2| = 1 := by
  obtain ⟨ne,dir,back,next⟩ := limitGaps_aux_progress D _rec x x' _gap
  obtain ⟨left,right,change⟩ := limitGaps_aux_values D _rec x x' _gap
  obtain ⟨diff,cl,ix,ord⟩ := limitGaps_aux_index D x x' _aligned ne left
  refine ⟨dir,back,left,right,diff,cl,ix,ord,?_,?_⟩
  · intro y h
    obtain ⟨jx,jz,vals⟩ := change y h
    exact ⟨jx,jz,((_aligned.2 x.1 y.1 x.2 y.2).mp jx).1,vals⟩
  intro y
  constructor
  · intro h
    obtain ⟨jx,jz,vals⟩ := change y h
    have l := limitGaps_aux_outside D _rec x y jx
      ((vals false).1.trans (vals true).1.symm)
    have r := limitGaps_aux_outside D _rec x' y jz
      ((vals false).2.trans (vals true).2.symm)
    exact ⟨⟨l,x.2,y.2,false,.inl ⟨jx,(vals false).1⟩⟩,
      ⟨r.symm,x'.2,y.2,false,.inr ⟨jz,(vals false).2⟩⟩,
      ((_aligned.2 x.1 y.1 x.2 y.2).mp jx).2⟩
  rintro ⟨xy,yz,dist⟩
  have jx : D.A.jump x y = 1 := (_aligned.2 x.1 y.1 x.2 y.2).mpr
    ⟨limitGaps_aux_class D _aligned xy,dist⟩
  have jz : D.A.jump x' y = 1 := (_aligned.2 x'.1 y.1 x'.2 y.2).mpr
    ⟨classes.symm (limitGaps_aux_class D _aligned yz),by rw [← ix]; exact dist⟩
  have alternatives (w : ReadingRole p) (a : Bool) :
      D.M a w y = D.A.A₀ w y ∨ D.M a w y = D.A.A₁ w y := by
    have e := (Shared.Cross.read _ (limitConsecutiveJump_aux_order D _rec) w y).1 a
    rw [limitConsecutiveJump_aux_inner] at e
    exact e
  have first := (alternatives x (!D.first x)).resolve_right fun eq ↦
    limitClusterArcs D _rec _ _ xy ⟨xy.1.symm,x.2,y.2,_,.inr ⟨jx,eq⟩⟩
  have last := (alternatives x' (D.first x')).resolve_left fun eq ↦
    limitClusterArcs D _rec _ _ yz ⟨yz.1.symm,x'.2,y.2,_,.inl ⟨jz,eq⟩⟩
  have lo := (((limitFirstReadings D _rec x).2.2.2.2 y).mp jx false).1
  have hi := (((limitFirstReadings D _rec x').2.2.2.2 y).mp jz false).2
  rw [← dir] at hi
  rw [ReadingLimit.ChangesAtGap,first,last]
  exact (limitFirstReadings_aux_switch D _rec (D.forward x) 0 2 _gap.1
    (next false false) y).mpr ⟨lo,hi⟩

end GroupOptimization.DeltaModularIP
end
