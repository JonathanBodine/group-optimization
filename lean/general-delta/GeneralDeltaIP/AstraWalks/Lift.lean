import GeneralDeltaIP.AstraWalks.Routes

/-! # The explicit homogeneous ternary system for independently capacitated arcs -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow
open scoped Classical

variable {V I : Type} (f : I → Dart V)

private def coeff : LiftRows V I → LiftCols I → ℤ
  | .inl v, .inl i => Values f i v
  | .inr (.inl (e,v)), .inl i => if e = i then -axis (f e) v else 0
  | .inr (.inl (e,v)), .inr (.inl (g,i,b)) =>
    if e = g then (if b then axis (f i) v else -axis (f i) v) else 0
  | .inr (.inr (e,i,_)), .inl j => if i = j then (if e = i then 0 else -1) else 0
  | .inr (.inr j), .inr (.inl k) | .inr (.inr j), .inr (.inr k) => if j = k then 1 else 0
  | _, _ => 0

private theorem simple (i : I) (v : V) : |Values f i v| ≤ 1 := by
  have := (f i).diff
  simp only [Values,Dart.val,Pi.sub_apply,atom,sgn]
  split_ifs <;> norm_num <;> grind

private theorem unit (i : I) (v : V) : |axis (f i) v| ≤ 1 := by
  unfold axis
  split_ifs <;> norm_num

private theorem small (r : LiftRows V I) (c : LiftCols I) : |coeff f r c| ≤ 1 := by
  rcases r with v|⟨e,v⟩|⟨e,i,b⟩ <;> rcases c with j|⟨g,j,d⟩|k <;>
    simp only [coeff] <;> (try split_ifs) <;> norm_num [unit,simple]

variable [Fintype I] (x : LiftCols I → ℝ)

private def imageAt := ((Matrix.of (coeff f)).map (Int.cast : ℤ → ℝ)) *ᵥ x

private theorem signed (v : V) : imageAt f x (.inl v) =
    balance f (fun i ↦ x (.inl i)) v := by
  simp [imageAt,mulVec,dotProduct,Fintype.sum_sum_type,coeff,balance]

private theorem demand (e : I) (v : V) : imageAt f x (.inr (.inl (e,v))) =
    -(axis (f e) v : ℝ) * x (.inl e) +
    ∑ i, (axis (f i) v : ℝ) *
      (x (.inr (.inl (e,i,true))) - x (.inr (.inl (e,i,false)))) := by
  simp [imageAt,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    coeff,ite_mul,mul_add,sub_eq_add_neg,add_comm]

private theorem limitAt (e i : I) (b : Bool) : imageAt f x (.inr (.inr (e,i,b))) =
    -capAt (fun j ↦ x (.inl j)) e i +
    (x (.inr (.inl (e,i,b))) + x (.inr (.inr (e,i,b)))) := by
  simp [imageAt,mulVec,dotProduct,Fintype.sum_sum_type,coeff,ite_mul,capAt]
  split <;> simp

theorem projection : Projection := by
  intro V I _ _ f
  refine ⟨lift_iff f,?_,?_,Matrix.of (coeff f),small f,?_⟩
  · simp [LiftRows]
    ring
  · simp [LiftCols]
    ring
  intro z a
  constructor
  · rintro ⟨nn,h,capacity,flow⟩
    let x : LiftCols I → ℝ := Sum.elim z (Sum.elim (fun p ↦ a p.1 p.2.1 p.2.2)
      (fun p ↦ capAt z p.1 p.2.1 - a p.1 p.2.1 p.2.2))
    refine ⟨x,?_,?_,fun _ ↦ rfl,fun _ _ _ ↦ rfl⟩
    · rintro (i|⟨e,i,b⟩|⟨e,i,b⟩)
      · exact nn i
      · exact (capacity e i b).1
      · exact sub_nonneg.mpr (capacity e i b).2
    change imageAt f x = 0
    funext j
    rcases j with v|⟨e,v⟩|⟨e,i,b⟩
    · rw [signed]
      exact congrFun h v
    · rw [demand]
      simp [x,flow]
    rw [limitAt]
    simp [x]
  rintro ⟨x,nn,h,hz,ha⟩
  change imageAt f x = 0 at h
  refine ⟨fun i ↦ hz i ▸ nn (.inl i),?_,fun e i b ↦ ?_,fun e v ↦ ?_⟩
  · funext v
    simpa only [signed,hz,Pi.zero_apply] using congrFun h (.inl v)
  · have eq := congrFun h (.inr (.inr (e,i,b)))
    simp only [limitAt,hz,ha,Pi.zero_apply] at eq
    exact ⟨ha e i b ▸ nn (.inr (.inl (e,i,b))),by
      linarith [show 0 ≤ x (.inr (.inr (e,i,b))) from nn _]⟩
  have eq := congrFun h (.inr (.inl (e,v)))
  simp only [demand,hz,ha,Pi.zero_apply] at eq
  linarith

end GroupOptimization.GeneralDeltaIP.AstraWalks
