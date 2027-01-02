import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitConsecutiveJumpHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PathsAcrossStrandCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)

theorem limitFirstReadings_aux_sample (x z y : ReadingRole p)
    (recD : D.Recurrent h kTr) :
    ∃ R : ℕ, 1 ≤ R ∧ x ∈ D.sites R ∧ z ∈ D.sites R ∧ y ∈ D.ties R := by
  obtain ⟨R,pos,s,t⟩ := limitConsecutiveJump_aux_radius D recD
    (fun i : Bool ↦ if i then x else z) (fun _ : Unit ↦ y)
  exact ⟨R,pos,s true,s false,t ()⟩

/-- Signed coordinates allow the two directions of progression to be treated together. -/
def limitFirstReadings_aux_pos {p s r k b : ℕ} (W : ReadingList p s r k b 3)
    (d : Bool) (w : Reading W.n) : ℤ :=
  if d then (W.strands.pos w).val else -((W.strands.pos w).val : ℤ)

theorem limitFirstReadings_aux_before {R : ℕ} (hom : D.Homogeneous R 3)
    (d : Bool) (i j : Fin 3) {x z : ReadingRole p} (hx : x ∈ D.sites R) (hz : z ∈ D.sites R)
    (same : D.strand x = D.strand z) (a b : Bool) :
    let W := D.sample R 3
    let f := limitFirstReadings_aux_pos W d
    D.Before d (compare i j) x a z b ↔ f (W.site i x,a) < f (W.site j z,b) := by
  have swap : (compare i j).swap = compare j i := by revert i j; decide
  cases d
  · simp only [ReadingLimit.Before,swap,Bool.false_eq_true,ite_false,
      limitFirstReadings_aux_pos,neg_lt_neg_iff,Int.ofNat_lt]
    exact ((((hom j).2.2 z hz).2.2 b).2 i).1 x hx same.symm a
  simp only [ReadingLimit.Before,ite_true,limitFirstReadings_aux_pos,Int.ofNat_lt]
  exact ((((hom i).2.2 x hx).2.2 a).2 j).1 z hz same b

theorem limitFirstReadings_aux_apart {R : ℕ} (hom : D.Homogeneous R 3)
    (sep : D.Separated R 3) {x z : ReadingRole p} (hx : x ∈ D.sites R) (hz : z ∈ D.sites R) :
    (D.sample R 3).site 0 x ≠ (D.sample R 3).site 1 z := by
  have d := (sep 0 (x.1,2*x.2) hx).2.2.1 1 (by decide) (z.1,2*z.2) hz
  dsimp only at d
  rw [abs_eq_max_neg] at d
  have a := ((hom 0).2.2 x hx).1
  have b := ((hom 1).2.2 z hz).1
  omega

theorem limitFirstReadings_aux_distinct {p s r k b : ℕ} (W : ReadingList p s r k b 3)
    (d : Bool) (u v : Reading W.n) (same : W.strands.strand u = W.strands.strand v)
    (ne : u ≠ v) : limitFirstReadings_aux_pos W d u ≠ limitFirstReadings_aux_pos W d v := by
  intro eq
  apply ne
  apply W.strands.distinct u v same
  cases d <;> simpa [limitFirstReadings_aux_pos,Fin.ext_iff] using eq

/-- No row of another site can lie inside a segment. Hence just one comparison
between two distinct sites determines the entire order of their readings. -/
theorem limitFirstReadings_aux_segments {p s r k b : ℕ} (W : ReadingList p s r k b 3)
    (L : ReadingStrands W.strands) (d : Bool) {i j : Fin W.n} (ne : i ≠ j)
    (same : ∀ a b, W.strands.strand (i,a) = W.strands.strand (j,b)) {a b : Bool}
    (lt : limitFirstReadings_aux_pos W d (i,a) < limitFirstReadings_aux_pos W d (j,b)) :
    ∀ c e, limitFirstReadings_aux_pos W d (i,c) < limitFirstReadings_aux_pos W d (j,e) := by
  intro c e
  have extend (i j : Fin W.n) (x y z : Bool)
      (eq : W.strands.strand (j,z) = W.strands.strand (i,false)) :
      ¬ (limitFirstReadings_aux_pos W d (i,x) < limitFirstReadings_aux_pos W d (j,z) ∧
        limitFirstReadings_aux_pos W d (j,z) < limitFirstReadings_aux_pos W d (i,y)) := by
    have out := (L.2.1 i).2 (j,z) eq
    simp only [Fin.lt_def,Fin.val_min,Fin.val_max] at out
    cases d <;> cases x <;> cases y <;> simp only [limitFirstReadings_aux_pos,ite_true,
      Bool.false_eq_true,ite_false] <;> omega
  have apart (r s : Bool) := limitFirstReadings_aux_distinct W d (i,r) (j,s) (same r s)
    (fun h ↦ ne (Prod.mk.inj h).1)
  have l := extend i j a c b (same false b).symm
  have r := extend j i e b c (same c false)
  have := apart c b
  have := apart c e
  omega

end

section

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)

/-- The column is in the middle configuration of a list of three. -/
def limitFirstReadings_aux_value (i : Fin 3) (x : ReadingRole p) (a : Bool)
    (y : ReadingRole p) : ZMod 2 :=
  if i < 1 then D.A.A₀ x y else if 1 < i then D.A.A₁ x y else D.M a x y

include recD in
theorem limitFirstReadings_aux_switch (d : Bool) (i j : Fin 3)
    {x z : ReadingRole p} {a b : Bool} (same : D.strand x = D.strand z)
    (lt : D.Before d (compare i j) x a z b) (y : ReadingRole p) :
    limitFirstReadings_aux_value D i x a y ≠ limitFirstReadings_aux_value D j z b y ↔
    D.side (compare i 1) x a y = some d ∧ D.side (compare j 1) z b y = some (!d) := by
  obtain ⟨R,pos,hx,hz,hy⟩ := limitFirstReadings_aux_sample D x z y recD
  obtain ⟨_,_,_,_,hom⟩ := recD.2.2.2.2 R 3 pos
  let W := D.sample R 3
  let L := W.strands
  let u : Reading W.n := (W.site i x,a)
  let v : Reading W.n := (W.site j z,b)
  let c := W.tie 1 y
  let s := D.strand z
  have hu : L.strand u = s := ((((hom i).2.2 x hx).2.2 a).1).trans same
  have hv : L.strand v = s := (((hom j).2.2 z hz).2.2 b).1
  obtain ⟨eu,su⟩ := ((((hom i).2.2 x hx).2.2 a).2 1).2 y hy
  obtain ⟨ev,sv⟩ := ((((hom j).2.2 z hz).2.2 b).2 1).2 y hy
  rw [same] at su
  unfold limitFirstReadings_aux_value
  rw [← eu,← ev,su,sv,ne_eq]
  have eq : readingArray W.path u c = readingArray W.path v c ↔
      (L.pos u < L.gap s c ↔ L.pos v < L.gap s c) := by
    rw [← L.values _ _ _ hu,← L.values _ _ _ hv]
    exact (show ∀ x y z : ZMod 2, x = y ↔ (x = z ↔ y = z) by decide) _ _ _
  rw [eq]
  have order := (limitFirstReadings_aux_before D hom d i j hx hz same a b).mp lt
  have contact (w w' : Reading W.n) (hw : L.strand w = s) (hw' : L.strand w' = s)
      (lo : L.pos w < L.gap s c) (hi : ¬ L.pos w' < L.gap s c) :
      L.Contact s c := ⟨⟨w,hw,lo⟩,w',hw',le_of_not_gt hi⟩
  change _ ↔ (if L.Contact s c then some (decide (L.pos u < L.gap s c)) else none) = some d ∧
    (if L.Contact s c then some (decide (L.pos v < L.gap s c)) else none) = some (!d)
  by_cases hit : L.Contact s c
  · cases d
    · have rev : L.pos v < L.pos u := by
        exact Int.ofNat_lt.mp (neg_lt_neg_iff.mp order)
      simp [hit]
      grind
    have fwd : L.pos u < L.pos v := by
      exact Int.ofNat_lt.mp order
    simp [hit]
    grind
  simp only [ite_eq_right hit,reduceCtorEq,and_self,iff_false,not_not]
  exact ⟨fun lo ↦ by_contra fun hi ↦ hit (contact u v hu hv lo hi),
    fun lo ↦ by_contra fun hi ↦ hit (contact v u hv hu lo hi)⟩

theorem limitFirstReadings_aux_ne {x y : ReadingRole p} (jump : D.A.jump x y = 1) :
    D.A.A₀ x y ≠ D.A.A₁ x y :=
  (limitConsecutiveJump_aux_hits D x y).mpr jump

end
end GroupOptimization.DeltaModularIP
end
