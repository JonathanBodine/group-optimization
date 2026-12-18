import GroupOptimization.GroupConstrainedIP.Programs.SignedRows

import GroupOptimization.GroupConstrainedIP.AdjoiningColumn
import GroupOptimization.GroupConstrainedIP.RegularityWithUnitRows

/-!
# Proposition 15.4. Optimization after a rank-one change
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

open Polyhedra Certificates
open scoped Classical

/-! ### The enlarged inequality system -/

variable {p n B h k : ℕ}

private structure rankOneChange_aux_Data where
  p : ℕ
  n : ℕ
  L : Labelling.{0} n
  c : Fractions n
  T : Mat ℤ p n
  lo : Vec (Option ℤ) n
  hi : Vec (Option ℤ) n
  l : Vec (Option ℤ) p
  r : Vec (Option ℤ) p

private structure rankOneChange_aux_Input extends base : rankOneChange_aux_Data where
  u : Vec ℤ p
  v : Vec ℤ n

private def rankOneChange_aux_box (I : rankOneChange_aux_Data) :=
  boxInput I.L I.c I.T I.lo I.hi I.l I.r

private def rankOneChange_aux_size (I : rankOneChange_aux_Data) := I.p + I.n + I.L.m

private def rankOneChange_aux_src (I : rankOneChange_aux_Input) :=
  Value.pair (rankOneChange_aux_box I.base)
    (.pair (.integerVector I.u) (.integerVector I.v))

private def rankOneChange_aux_goal (I : rankOneChange_aux_Input) :=
  BoxOptimum I.L I.c (I.T + vecMulVec I.u I.v) I.lo I.hi I.l I.r

private def rankOneChange_aux_tail (I : rankOneChange_aux_Input) :=
  Fin.append (SignedRows.signed I.l I.r (fun i ↦ I.T i)) ![I.v,-I.v]

private abbrev rankOneChange_aux_rows (I : rankOneChange_aux_Input) :=
  I.n + I.n + (I.p + I.p + 2)

private def rankOneChange_aux_F (I : rankOneChange_aux_Input) : Mat ℤ (rankOneChange_aux_rows I) I.n :=
  of (Fin.append (SignedRows.signed I.lo I.hi
    (fun i ↦ (1 : Mat ℤ I.n I.n) i)) (rankOneChange_aux_tail I))

private def rankOneChange_aux_cost : Fractions 1 := ⟨0,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩

/-- The first two blocks encode coordinate and row intervals respectively.
The last two inequalities impose vᵀx = t. Missing endpoints produce zero rows. -/
private def rankOneChange_aux_column (B : ℕ) (I : rankOneChange_aux_Input) :
    Column (rankOneChange_aux_rows I) I.n where
  L := I.L
  F := rankOneChange_aux_F I
  b := Fin.append (SignedRows.rhs I.lo I.hi)
    (Fin.append (SignedRows.rhs I.l I.r) ![0,0])
  c := I.c
  Fₜ := Fin.append 0 (Fin.append (SignedRows.signed I.l I.r I.u) ![-1,1])
  γₜ := 0
  cₜ := rankOneChange_aux_cost
  ℓₜ := none
  uₜ := none
  D := B

private def rankOneChange_aux_trim : Answer (n+1) → Answer n
  | .infeasible => .infeasible
  | .optimal x => .optimal (Localization.drop x)
  | .unbounded x d => .unbounded (Localization.drop x) (Localization.drop d)

private theorem rankOneChange_aux_tests (I : rankOneChange_aux_Input)
    (x : Vec ℤ I.n) (t : ℤ) (dir : Bool) :
    (∀ i, ((rankOneChange_aux_column B I).F *ᵥ x) i +
      t * (rankOneChange_aux_column B I).Fₜ i ≤
        (if dir then 0 else (rankOneChange_aux_column B I).b i)) ↔
    t = I.v ⬝ᵥ x ∧
      (if dir then Recedes I.l I.r else Within I.l I.r) ((I.T + vecMulVec I.u I.v) *ᵥ x) ∧
      (if dir then Recedes I.lo I.hi else Within I.lo I.hi) x := by
  have hz : (0 : Vec ℤ (I.n+I.n)) = SignedRows.signed I.lo I.hi 0 := by
    rw [funext_iff,Fin.forall_fin_add]
    simp only [SignedRows.signed,Fin.append_left,Fin.append_right]
    simp
  change (∀ i, Fin.append (SignedRows.signed I.lo I.hi (fun i ↦ (1 : Mat ℤ I.n I.n) i))
    (rankOneChange_aux_tail I) i ⬝ᵥ x + t * (rankOneChange_aux_column B I).Fₜ i ≤
      (if dir then 0 else (rankOneChange_aux_column B I).b i)) ↔ _
  simp only [rankOneChange_aux_column,rankOneChange_aux_tail,hz]
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left,Fin.append_right]
  conv_lhs => rhs; rw [Fin.forall_fin_add]
  simp only [Fin.append_left,Fin.append_right]
  rw [SignedRows.ends I.lo I.hi (1 : Mat ℤ I.n I.n) 0,
    SignedRows.ends I.l I.r I.T I.u, one_mulVec, smul_zero, add_zero]
  have aux :
      (∀ i : Fin 2, ![I.v,-I.v] i ⬝ᵥ x + t * ![-1,1] i ≤
        (if dir then 0 else (![0,0] : Vec ℤ 2) i)) ↔ t = I.v ⬝ᵥ x := by
    simp [Fin.forall_fin_two]
    omega
  rw [aux, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  constructor
  · rintro ⟨hx,ht,rfl⟩
    exact ⟨rfl,ht,hx⟩
  rintro ⟨rfl,ht,hx⟩
  exact ⟨hx,ht,rfl⟩

private theorem rankOneChange_aux_restore (I : rankOneChange_aux_Input)
    (a : Answer (I.n+1)) (ha : (rankOneChange_aux_column B I).Correct a) :
    rankOneChange_aux_goal I (rankOneChange_aux_trim a) := by
  let F := fun x ↦ (Within I.l I.r ((I.T + vecMulVec I.u I.v) *ᵥ x) ∧
    Within I.lo I.hi x) ∧ evaluate I.L.γ x = I.L.r
  let D := fun x ↦ (Recedes I.l I.r ((I.T + vecMulVec I.u I.v) *ᵥ x) ∧
    Recedes I.lo I.hi x) ∧ evaluate I.L.γ x = 0
  let good := fun (y : Vec ℤ (I.n+1)) ↦ y (Fin.last I.n) = I.v ⬝ᵥ Localization.drop y
  have h' : Outcome (fun y ↦ good y ∧ F (Localization.drop y))
      (fun y ↦ good y ∧ D (Localization.drop y))
      (fun y ↦ evaluate I.c.val (Localization.drop y)) a := by
    unfold Column.Correct at ha
    convert ha using 1
    · funext y
      apply propext
      have he := rankOneChange_aux_tests (B := B) I (Localization.drop y) (y (Fin.last I.n)) false
      simp only [Bool.false_eq_true,↓reduceIte] at he
      dsimp only
      unfold Localization.drop at he
      rw [he]
      simp [rankOneChange_aux_column,F,good,and_assoc]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      exact (show ∀ a b : I.L.G, a = b ↔ a + y (Fin.last I.n) • (0 : I.L.G) = b
        from fun _ _ ↦ by simp) _ _
    · funext y
      apply propext
      have he := rankOneChange_aux_tests (B := B) I (Localization.drop y) (y (Fin.last I.n)) true
      simp only [↓reduceIte] at he
      dsimp only
      unfold Localization.drop at he
      rw [he]
      simp [rankOneChange_aux_column,D,good,and_assoc]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      exact (show ∀ a b : I.L.G, a = b ↔ a + y (Fin.last I.n) • (0 : I.L.G) = b
        from fun _ _ ↦ by simp) _ _
    · funext y
      simp [rankOneChange_aux_column,rankOneChange_aux_cost,Fractions.val]
      rfl
  have lift (x) (hx : F x) : good (Localization.attach x (I.v ⬝ᵥ x)) ∧
      F (Localization.drop (Localization.attach x (I.v ⬝ᵥ x))) := by simp [good,hx]
  cases a with
  | infeasible => exact fun x hx ↦ h' _ (lift x hx)
  | optimal x =>
    refine ⟨h'.1.2,fun y hy ↦ ?_⟩
    simpa only [Localization.first_attach] using h'.2 _ (lift y hy)
  | unbounded x d => exact ⟨h'.1.2,h'.2.1.2,h'.2.2⟩

/-! ### Minor bounds and the two deletion ranks -/

private def rankOneChange_aux_stack (I : rankOneChange_aux_Input) :=
  I.T.fromRows (of fun _ : Fin 1 ↦ I.v)

/-- Retain inactive coordinates as zero rows. A request can change their
right-hand sides, so their inequalities still have to be checked. -/
private def rankOneChange_aux_A (I : rankOneChange_aux_Input) : Mat ℤ (rankOneChange_aux_rows I) I.n :=
  of (Fin.append (0 : Vec (Vec ℤ I.n) (I.n+I.n)) (rankOneChange_aux_tail I))

private theorem rankOneChange_aux_tailCopy (I : rankOneChange_aux_Input) :
    ∀ i, ∃ j, ∃ z : ℤ, z.natAbs ≤ 1 ∧ rankOneChange_aux_tail I i = z • rankOneChange_aux_stack I j := by
  rw [Fin.forall_fin_add]
  simp only [rankOneChange_aux_tail,Fin.append_left,Fin.append_right]
  constructor
  · intro i
    obtain ⟨j,z,h,e⟩ := SignedRows.copies I.l I.r I.T i
    exact ⟨.inl j,z,h,e⟩
  intro i
  fin_cases i
  · exact ⟨.inr 0,1,by decide,by rw [one_smul];rfl⟩
  exact ⟨.inr 0,-1,by decide,by rw [neg_one_smul];rfl⟩

private theorem rankOneChange_aux_copyA (I : rankOneChange_aux_Input) :
    ∀ i, ∃ j, ∃ z : ℤ, z.natAbs ≤ 1 ∧ rankOneChange_aux_A I i = z • rankOneChange_aux_stack I j := by
  change ∀ i, ∃ j, ∃ z : ℤ, z.natAbs ≤ 1 ∧
    Fin.append (0 : Vec (Vec ℤ I.n) (I.n+I.n)) (rankOneChange_aux_tail I) i =
      z • rankOneChange_aux_stack I j
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left,Fin.append_right]
  exact ⟨fun _ ↦ ⟨.inr 0,0,by decide,by simp⟩,rankOneChange_aux_tailCopy I⟩

private theorem rankOneChange_aux_bound (I : rankOneChange_aux_Input)
    (hb : AllMinors (rankOneChange_aux_stack I) B) :
    AllMinors (rankOneChange_aux_F I) B := by
  have h : AllMinors ((rankOneChange_aux_stack I).fromRows (1 : Mat ℤ I.n I.n)) B := by
    apply Deleted.Extra.unit_rows hb
    rintro (i|i)
    · exact .inl ⟨i,rfl⟩
    refine .inr ⟨i,?_⟩
    ext j
    simp [Pi.single_apply, Matrix.one_apply,eq_comm]
  apply SignedRows.copy h
  change ∀ i, ∃ j, ∃ z : ℤ, z.natAbs ≤ 1 ∧
    Fin.append (SignedRows.signed I.lo I.hi (fun i ↦ (1 : Mat ℤ I.n I.n) i))
      (rankOneChange_aux_tail I) i = z • ((rankOneChange_aux_stack I).fromRows (1 : Mat ℤ I.n I.n)) j
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left,Fin.append_right]
  constructor
  · intro i
    obtain ⟨j,z,hz,he⟩ := SignedRows.copies I.lo I.hi (1 : Mat ℤ I.n I.n) i
    exact ⟨.inr j,z,hz,he⟩
  intro i
  obtain ⟨j,z,hz,he⟩ := rankOneChange_aux_tailCopy I i
  exact ⟨.inl j,z,hz,he⟩

private theorem rankOneChange_aux_rank {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    (A : Matrix ι κ ℚ) (U : Matrix α κ ℚ) (v : κ → ℚ)
    (hu : ∀ i, ∃ z : ℚ, (∃ j, U i = z • A j) ∨ U i = z • v) :
    U.rank ≤ A.rank + 1 := by
  rw [← rank_transpose U, ← rank_transpose A, rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  have h : Submodule.span ℚ (Set.range Uᵀ.col) ≤
      Submodule.span ℚ (Set.range Aᵀ.col) ⊔ Submodule.span ℚ {v} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change U i ∈ _
    obtain ⟨z,⟨j,e⟩|e⟩ := hu i
    · rw [e]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
    rw [e]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hs : Module.finrank ℚ (Submodule.span ℚ {v}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℚ) ({v} : Set (κ → ℚ))
  exact (Submodule.finrank_mono h).trans
    ((Submodule.finrank_add_le_finrank_add_finrank ..).trans (Nat.add_le_add_left hs _))

private theorem rankOneChange_aux_regular {ι κ α : Type} {A : Matrix ι κ ℚ}
    {U : Matrix α κ ℚ} (ha : Regular.RegularRows A)
    (hu : ∀ i, ∃ j, ∃ z : ℚˣ, U i = z • A j) : Regular.RegularRows U := by
  choose f z he using hu
  obtain ⟨r,T,ht,hr⟩ := ha
  refine ⟨r,T.submatrix f id,ht.submatrix _ _,fun S ↦ ?_⟩
  have eq : U.row = z • (A.row ∘ f) := funext he
  rw [eq]
  refine (LinearIndependent.units_smul_iff (R := ℚ) (fun i : S ↦ A.row (f i)) (fun i ↦ z i)).trans ?_
  change LinearIndepOn ℚ (A.row ∘ f) S ↔ LinearIndepOn ℚ ((overQ T).row ∘ f) S
  constructor
  · intro h
    exact ((hr _).mp (h.image_of_comp f A.row)).comp_of_image
      (fun i hi j hj e ↦ h.injOn hi hj (congrArg A.row e))
  intro h
  exact ((hr _).mpr (h.image_of_comp f (overQ T).row)).comp_of_image
    (fun i hi j hj e ↦ h.injOn hi hj (congrArg (overQ T).row e))

/-- Delete the added row, its negative, all zero rows and the copies of
the original deleted rows. The retained rows only change by nonzero
rescaling and repetition, which preserve the TU representation. -/
private theorem rankOneChange_aux_delete (I : rankOneChange_aux_Input)
    (hd : Near.RegularDeletion I.T h k) : Near.RegularDeletion (rankOneChange_aux_A I) (h+1) (k+1) := by
  obtain ⟨J,R,hj,hr,ht⟩ := hd
  let A := rankOneChange_aux_A I
  choose f z _ he using rankOneChange_aux_copyA I
  let keep := fun i ↦ z i ≠ 0 ∧ ∃ j ∉ R, f i = Sum.inl j
  let S := Finset.univ.filter fun i ↦ ¬ keep i
  have eq (i j) : (A i j : ℚ) = (z i : ℚ) * (rankOneChange_aux_stack I (f i) j : ℚ) := by
    simp [A,he]
  refine ⟨J,S,?_,?_,?_⟩
  · refine (rankOneChange_aux_rank _ _ (fun j : J ↦ (I.v j : ℚ)) ?_).trans
      (Nat.add_le_add_right hj 1)
    intro i
    refine ⟨z i,?_⟩
    rcases e : f i with j|j
    · exact .inl ⟨j,funext fun t ↦ (eq i t).trans (by rw [e];rfl)⟩
    exact .inr (funext fun t ↦ (eq i t).trans (by rw [e];rfl))
  · refine (rankOneChange_aux_rank _ _ (fun j : ↥(Jᶜ) ↦ (I.v j : ℚ)) ?_).trans
      (Nat.add_le_add_right hr 1)
    intro i
    refine ⟨z i,?_⟩
    by_cases hz : z i = 0
    · refine .inr (funext fun t ↦ (eq i t).trans ?_)
      simp [hz]
    rcases e : f i with j|j
    · have hj : j ∈ R := by
        by_contra hn
        exact (Finset.mem_filter.mp i.property).2 ⟨hz,j,hn,e⟩
      exact .inl ⟨⟨j,hj⟩,funext fun t ↦ (eq i t).trans (by rw [e];rfl)⟩
    exact .inr (funext fun t ↦ (eq i t).trans (by rw [e];rfl))
  · apply rankOneChange_aux_regular ht
    rintro (i|i)
    · exact ⟨.inl i,1,by rw [one_smul];rfl⟩
    have hk : keep i := by
      by_contra hn
      exact Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    obtain ⟨hz,j,hj,e⟩ := hk
    refine ⟨.inr ⟨j,Finset.mem_compl.mpr hj⟩,Units.mk0 (z i : ℚ) (by exact_mod_cast hz),?_⟩
    exact funext fun t ↦ (eq i t).trans (by rw [e];rfl)

/-! ### Turning ordinary requests back into box problems -/

private def rankOneChange_aux_pos (I : rankOneChange_aux_Input) (j : Fin I.n) :
    Fin (rankOneChange_aux_rows I) := (j.castAdd I.n).castAdd _

private def rankOneChange_aux_neg (I : rankOneChange_aux_Input) (j : Fin I.n) :
    Fin (rankOneChange_aux_rows I) := (j.natAdd I.n).castAdd _

private def rankOneChange_aux_upper (I : rankOneChange_aux_Input)
    (b : Vec ℤ (rankOneChange_aux_rows I)) (j : Fin I.n) :=
  if (I.hi j).isSome then some (b (rankOneChange_aux_pos I j)) else none

private def rankOneChange_aux_lower (I : rankOneChange_aux_Input)
    (b : Vec ℤ (rankOneChange_aux_rows I)) (j : Fin I.n) :=
  if (I.lo j).isSome then some (-b (rankOneChange_aux_neg I j)) else none

private def rankOneChange_aux_limit (I : rankOneChange_aux_Input)
    (b : Vec ℤ (rankOneChange_aux_rows I)) (i : Fin (rankOneChange_aux_rows I)) :=
  if i.val < I.n + I.n ∧ rankOneChange_aux_F I i ≠ 0 then none else some (b i)

private theorem rankOneChange_aux_unit (i : Fin n) : (1 : Mat ℤ n n) i ≠ 0 := by
  intro he
  simpa using congrFun he i

private theorem rankOneChange_aux_read (I : rankOneChange_aux_Input) (j : Fin I.n) :
    rankOneChange_aux_F I (rankOneChange_aux_pos I j) =
      (if (I.hi j).isSome then (1 : Mat ℤ I.n I.n) j else 0) ∧
    rankOneChange_aux_F I (rankOneChange_aux_neg I j) =
      (if (I.lo j).isSome then -(1 : Mat ℤ I.n I.n) j else 0) := by
  change Fin.append (SignedRows.signed I.lo I.hi (fun i ↦ (1 : Mat ℤ I.n I.n) i))
    (rankOneChange_aux_tail I) (rankOneChange_aux_pos I j) = _ ∧
    Fin.append (SignedRows.signed I.lo I.hi (fun i ↦ (1 : Mat ℤ I.n I.n) i))
    (rankOneChange_aux_tail I) (rankOneChange_aux_neg I j) = _
  simp only [rankOneChange_aux_pos,rankOneChange_aux_neg,SignedRows.signed,
    Fin.append_left,Fin.append_right,and_self]

private theorem rankOneChange_aux_ineq (I : rankOneChange_aux_Input)
    (b : Vec ℤ (rankOneChange_aux_rows I)) (x : Vec ℤ I.n) (dir : Bool) :
    ((if dir then Recedes else Within) (fun _ ↦ none) (rankOneChange_aux_limit I b)
        (rankOneChange_aux_A I *ᵥ x) ∧
      (if dir then Recedes else Within) (rankOneChange_aux_lower I b)
        (rankOneChange_aux_upper I b) x) ↔
    rankOneChange_aux_F I *ᵥ x ≤ (if dir then 0 else b) := by
  let F := rankOneChange_aux_F I
  let A := rankOneChange_aux_A I
  let s := fun i ↦ (if dir then 0 else b) i
  let R := fun i ↦ ∀ t, rankOneChange_aux_limit I b i = some t →
    (A *ᵥ x) i ≤ if dir then 0 else t
  let U := fun j ↦ ∀ t, rankOneChange_aux_upper I b j = some t →
    x j ≤ if dir then 0 else t
  let L := fun j ↦ ∀ t, rankOneChange_aux_lower I b j = some t →
    (if dir then 0 else t) ≤ x j
  have test (j : Fin I.n) : (1 : Mat ℤ I.n I.n) j ⬝ᵥ x = x j :=
    congrFun (one_mulVec x) _
  have az (j : Fin (I.n+I.n)) : A (j.castAdd _) = 0 :=
    Fin.append_left (0 : Vec (Vec ℤ I.n) (I.n+I.n)) (rankOneChange_aux_tail I) j
  have up (j : Fin I.n) : (F *ᵥ x) (rankOneChange_aux_pos I j) ≤ s (rankOneChange_aux_pos I j) ↔
      R (rankOneChange_aux_pos I j) ∧ U j := by
    have lt : (rankOneChange_aux_pos I j).val < I.n + I.n := (j.castAdd I.n).isLt
    have eq : A (rankOneChange_aux_pos I j) = 0 := az _
    have f := (rankOneChange_aux_read I j).1
    have read (D : Mat ℤ (rankOneChange_aux_rows I) I.n) (i) : (D *ᵥ x) i = D i ⬝ᵥ x := rfl
    cases dir <;> cases e : (I.hi j).isSome <;>
      simp [F,s,R,U,rankOneChange_aux_limit,rankOneChange_aux_upper,lt,read,eq,f,e,
        rankOneChange_aux_unit,test]
  have low (j : Fin I.n) : (F *ᵥ x) (rankOneChange_aux_neg I j) ≤ s (rankOneChange_aux_neg I j) ↔
      R (rankOneChange_aux_neg I j) ∧ L j := by
    have lt : (rankOneChange_aux_neg I j).val < I.n + I.n := (j.natAdd I.n).isLt
    have eq : A (rankOneChange_aux_neg I j) = 0 := az _
    have f := (rankOneChange_aux_read I j).2
    have read (D : Mat ℤ (rankOneChange_aux_rows I) I.n) (i) : (D *ᵥ x) i = D i ⬝ᵥ x := rfl
    cases dir <;> cases e : (I.lo j).isSome <;>
      simp [F,s,R,L,rankOneChange_aux_limit,rankOneChange_aux_lower,lt,read,eq,f,e,
        rankOneChange_aux_unit,test]; omega
  have tail (j : Fin (I.p+I.p+2)) : (F *ᵥ x) (j.natAdd (I.n+I.n)) ≤ s (j.natAdd (I.n+I.n)) ↔
      R (j.natAdd (I.n+I.n)) := by
    have he : F (j.natAdd (I.n+I.n)) = A (j.natAdd (I.n+I.n)) :=
      (Fin.append_right _ (rankOneChange_aux_tail I) j).trans
        (Fin.append_right _ (rankOneChange_aux_tail I) j).symm
    have e : (F *ᵥ x) (j.natAdd (I.n+I.n)) = (A *ᵥ x) (j.natAdd (I.n+I.n)) :=
      congrArg (· ⬝ᵥ x) he
    cases dir <;> simp [s,R,rankOneChange_aux_limit,e]
  have right : (∀ i, (F *ᵥ x) i ≤ s i) ↔ (∀ i, R i) ∧ (∀ j, L j) ∧ ∀ j, U j := by
    unfold rankOneChange_aux_rows
    rw [Fin.forall_fin_add,Fin.forall_fin_add]
    conv_rhs => lhs; rw [Fin.forall_fin_add,Fin.forall_fin_add]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨⟨⟨fun j ↦ ((up j).mp (ha j)).1,fun j ↦ ((low j).mp (hb j)).1⟩,
        fun j ↦ (tail j).mp (hc j)⟩,fun j ↦ ((low j).mp (hb j)).2,fun j ↦ ((up j).mp (ha j)).2⟩
    rintro ⟨⟨⟨ha,hb⟩,hc⟩,hl,hu⟩
    exact ⟨⟨fun j ↦ (up j).mpr ⟨ha j,hu j⟩,fun j ↦ (low j).mpr ⟨hb j,hl j⟩⟩,
      fun j ↦ (tail j).mpr (hc j)⟩
  refine Iff.trans ?_ right.symm
  cases dir <;> simp [Within,Recedes,R,U,L,A]

private theorem rankOneChange_aux_correct (I : rankOneChange_aux_Input) (L : Labelling.{0} I.n)
    (c : Fractions I.n) (b : Vec ℤ (rankOneChange_aux_rows I)) :
    BoxOptimum L c (rankOneChange_aux_A I) (rankOneChange_aux_lower I b)
      (rankOneChange_aux_upper I b) (fun _ ↦ none) (rankOneChange_aux_limit I b) =
      (ordinary L (rankOneChange_aux_F I) b c).problem.Correct := by
  unfold BoxOptimum Inequalities.Correct
  congr 1
  · funext x
    apply propext
    have h := rankOneChange_aux_ineq I b x false
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [h]
    simp [ordinary,StrictIP.Data.problem,Inequalities.plain,Inequalities.Feasible,Within]
    rfl
  funext x
  apply propext
  have h := rankOneChange_aux_ineq I b x true
  simp only [↓reduceIte] at h
  rw [h]
  simp [ordinary,StrictIP.Data.problem,Inequalities.plain,Inequalities.Direction,Recedes]
  rfl

/-! ### Programs for preparing the column and for the ordinary requests -/

section
variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {l r : ∀ i, Vec (Option ℤ) (p i)}
  {u : ∀ i, Vec ℤ (p i)}

private theorem rankOneChange_aux_prepare {I : Ω → rankOneChange_aux_Input}
    (B : ℕ) (hx : SP E (fun i ↦ rankOneChange_aux_src (I i))) :
    SP E (fun i ↦ (rankOneChange_aux_column B (I i)).input) := by
  have lab := hx.fst.fst.fst
  have rows := hx.fst.fst.snd
  have bounds := hx.fst.snd
  have hn := bounds.fst.len
  have one : SP E (fun i ↦ .integerMatrix (1 : Mat ℤ (I i).n (I i).n)) :=
    hn.identityMatrix.congr fun i ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (I i).n (I i).n)
      by ext; simp [overQ,Matrix.one_apply])
  have units := SignedRows.signedMat bounds.fst bounds.snd one hn
  have main := SignedRows.signedMat rows.snd.fst rows.snd.snd.fst rows.fst hn
  have eq : SP E (fun i ↦ .integerMatrix (of ![(I i).v,-(I i).v])) :=
    SignedRows.double (a := fun i ↦ (I i).v) (b := fun i ↦ -(I i).v)
      (fun _ ↦ Value.integerVector) hx.snd.snd (negProgram hx.snd.snd)
  have mat := stackProgram units (stackProgram main eq)
  have rhs := appendProgram (SignedRows.rhsProgram bounds.fst bounds.snd)
    (appendProgram (SignedRows.rhsProgram rows.snd.fst rows.snd.snd.fst)
      (zeroProgram (Run.const E 2)))
  have zero : (0 : Vec ℤ 2) = ![0,0] := by ext j; fin_cases j <;> rfl
  have old : SP E (fun i ↦ (ordinary (I i).L (rankOneChange_aux_F (I i))
      (rankOneChange_aux_column B (I i)).b (I i).c).input) := by
    simp only [zero] at rhs
    exact lab.both (mat.both (rhs.both rows.snd.snd.snd))
  have new : SP E (fun _ ↦ .integerVector (![-1,1] : Vec ℤ 2)) :=
    SignedRows.double (a := fun _ ↦ (-1 : ℤ)) (b := fun _ ↦ (1 : ℤ))
      (fun _ z ↦ .rat z) (Run.literalInt E (-1)) (Run.literalInt E 1)
  have col := appendProgram (zeroProgram (hn.add hn))
    (appendProgram (SignedRows.signedVec rows.snd.fst rows.snd.snd.fst hx.snd.fst) new)
  have price : SP E (fun _ ↦ .fractions rankOneChange_aux_cost) :=
    (zeroProgram (Run.one E)).both ((Run.one E).vector fun D _ _ ↦
      (Run.oneQ D).congr fun _ ↦ by simp [rankOneChange_aux_cost])
  have none := SignedRows.none E
  exact (old.both (col.both (lab.labellingGroup.fst.both
    (price.both (none.both none))))).both (Run.const E B)

end

private structure rankOneChange_aux_Query where
  I : rankOneChange_aux_Input
  hn : 0 < I.n
  L : Labelling.{0} I.n
  b : Vec ℤ (rankOneChange_aux_rows I)
  c : Fractions I.n

private def rankOneChange_aux_request (J : rankOneChange_aux_Query) :=
  ordinary J.L (rankOneChange_aux_F J.I) J.b J.c

private def rankOneChange_aux_convert (J : rankOneChange_aux_Query) :=
  boxInput J.L J.c (rankOneChange_aux_A J.I) (rankOneChange_aux_lower J.I J.b)
    (rankOneChange_aux_upper J.I J.b) (fun _ ↦ none) (rankOneChange_aux_limit J.I J.b)

private theorem rankOneChange_aux_clear (I : rankOneChange_aux_Input)
    (i : Fin (rankOneChange_aux_rows I)) :
    rankOneChange_aux_A I i = if i.val < I.n + I.n then 0 else rankOneChange_aux_F I i := by
  change Fin.append (0 : Vec (Vec ℤ I.n) (I.n+I.n)) (rankOneChange_aux_tail I) i =
    if _ then 0 else Fin.append (SignedRows.signed I.lo I.hi
      (fun i ↦ (1 : Mat ℤ I.n I.n) i)) (rankOneChange_aux_tail I) i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left,Fin.val_castAdd,ite_eq_left i.isLt];rfl
  | right i => rw [Fin.append_right,Fin.append_right,Fin.val_natAdd,ite_eq_right (not_lt.mpr (Nat.le_add_right ..))]

private theorem rankOneChange_aux_interface :
    ∃ q, Seed.Integral.Runs (fun J ↦ (rankOneChange_aux_request J).size)
      (fun J B ↦ (rankOneChange_aux_request J).input.width ≤ B)
      (fun J ↦ (rankOneChange_aux_request J).input) q rankOneChange_aux_convert := by
  let E := make (fun J ↦ (rankOneChange_aux_request J).size)
    (fun J ↦ (rankOneChange_aux_request J).input) (Rows.words.pull rankOneChange_aux_request)
  have arg : Act E (fun J ↦ (rankOneChange_aux_request J).input) := Act.arg E rfl
  apply Act.begin (E := E) (fun _ ↦ rfl) arg arg.snd.snd.snd (fun J ↦ J.hn)
  let n := fun J : rankOneChange_aux_Query ↦ J.I.n
  let p := fun J : rankOneChange_aux_Query ↦ rankOneChange_aux_rows J.I
  have a : SP E (fun J ↦ (rankOneChange_aux_request J).input) := Run.arg _
  have mat : SP E (fun J ↦ .integerMatrix (rankOneChange_aux_F J.I)) := a.snd.fst
  have b : SP E (fun J ↦ .integerVector J.b) := a.snd.snd.fst
  have hn : SP E (fun J ↦ .idx (n J)) := a.snd.snd.snd.fst.len
  have z := hn.zeroHeights
  have A : SP E (fun J ↦ .integerMatrix (rankOneChange_aux_A J.I)) := by
    refine mat.len.vec fun D l i ↦ ?_
    have lt := i.lt ((hn.add hn).pull l)
    refine (lt.ite (z.pull l) ((mat.pull l).get (i := fun i ↦ i.2) i)).congr fun j ↦ ?_
    rw [rankOneChange_aux_clear]
    split <;> rfl
  have limits : SP E (fun J ↦ .ends (rankOneChange_aux_limit J.I J.b)) := by
    refine mat.len.vec fun D l i ↦ ?_
    have isZero := Run.heightsEq (x := fun j : Steps p ↦ rankOneChange_aux_F j.1.I j.2)
      ((mat.pull l).get (i := fun j ↦ j.2) i) (z.pull l)
    have flag := (i.lt ((hn.add hn).pull l)).conj isZero.neg
    refine (flag.ite (SignedRows.none D)
      ((Run.yes D).both ((b.pull l).entry i))).congr fun j ↦ ?_
    unfold rankOneChange_aux_limit
    split <;> rfl
  have lower : SP E (fun J ↦ .ends (rankOneChange_aux_lower J.I J.b)) := by
    refine hn.vec fun D l i ↦ ?_
    let f := fun j : Steps n ↦ rankOneChange_aux_neg j.1.I j.2
    have ix : SP D (fun j ↦ .idx (f j).val) := (hn.pull l).add i
    have isZero := Run.heightsEq (x := fun j ↦ rankOneChange_aux_F j.1.I (f j))
      ((mat.pull l).get (i := f) ix) (z.pull l)
    have active := isZero.neg.iff (B := fun j ↦ (j.1.I.lo j.2).isSome = true) fun j ↦ by
      rw [(rankOneChange_aux_read j.1.I j.2).2]
      split <;> simp_all only [Bool.false_eq_true,neg_eq_zero,rankOneChange_aux_unit,not_false_eq_true,
        not_true_eq_false]
    refine (active.ite ((Run.yes D).both ((b.pull l).entry (j := f) ix).negQ)
      (SignedRows.none D)).congr fun j ↦ ?_
    unfold rankOneChange_aux_lower
    split_ifs <;> simp [Value.endpoint,f]
  have upper : SP E (fun J ↦ .ends (rankOneChange_aux_upper J.I J.b)) := by
    refine hn.vec fun D l i ↦ ?_
    let f := fun j : Steps n ↦ rankOneChange_aux_pos j.1.I j.2
    have isZero := Run.heightsEq (x := fun j ↦ rankOneChange_aux_F j.1.I (f j))
      ((mat.pull l).get (i := f) i) (z.pull l)
    have active := isZero.neg.iff (B := fun j ↦ (j.1.I.hi j.2).isSome = true) fun j ↦ by
      rw [(rankOneChange_aux_read j.1.I j.2).1]
      split <;> simp_all only [Bool.false_eq_true,rankOneChange_aux_unit,not_false_eq_true,not_true_eq_false]
    refine (active.ite ((Run.yes D).both ((b.pull l).entry (j := f) i))
      (SignedRows.none D)).congr fun j ↦ ?_
    unfold rankOneChange_aux_upper
    split <;> rfl
  have empty : SP E (fun J ↦ .ends (fun _ : Fin (p J) ↦ none)) :=
    mat.len.vec fun D _ _ ↦ SignedRows.none D
  exact (a.fst.both (A.both (empty.both (limits.both a.snd.snd.snd)))).both (lower.both upper)

section
variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}

/-- Delete the final entry of both the point and any improving ray. -/
private theorem rankOneChange_aux_project {a : ∀ i, Answer (n i+1)}
    (hn : SP E (fun i ↦ .idx (n i))) (ha : SP E (fun i ↦ .ipAnswer (a i))) :
    SP E (fun i ↦ .ipAnswer (rankOneChange_aux_trim (a i))) := by
  have shape (i) : ∃ (ok ray : Bool) (x d : Vec ℤ (n i+1)),
      a i = if ok then (if ray then .unbounded x d else .optimal x) else .infeasible := by
    cases a i with
    | infeasible => exact ⟨false,false,0,0,rfl⟩
    | optimal x => exact ⟨true,false,x,0,rfl⟩
    | unbounded x d => exact ⟨true,true,x,d,rfl⟩
  choose ok ray x d he using shape
  have enc : SP E (fun i ↦ .pair (.bit (ok i)) (if ok i then
      .pair (.bit (ray i)) (if ray i then .pair (.integerVector (x i)) (.integerVector (d i))
        else .integerVector (x i)) else .bit false)) :=
    ha.congr fun i ↦ by rw [he];cases ok i <;> cases ray i <;> rfl
  refine enc.fst.holds.branchOn ?_ ?_
  · intro D l
    have tag := (enc.snd.pull l).congr fun i ↦ ite_eq_left i.2
    refine tag.fst.holds.branchOn ?_ ?_
    · intro F r
      have data := (tag.snd.pull r).congr fun i ↦ ite_eq_left i.2
      have len := hn.pull (r.trans l)
      have pt : SP F (fun i ↦ .integerVector (Localization.drop (x i.1.1))) := by
        refine len.vector fun _ j hi ↦ ?_
        exact (data.fst.pull j).entry (j := fun i ↦ i.2.castSucc) hi
      have dir : SP F (fun i ↦ .integerVector (Localization.drop (d i.1.1))) := by
        refine len.vector fun _ j hi ↦ ?_
        exact (data.snd.pull j).entry (j := fun i ↦ i.2.castSucc) hi
      exact ((Run.yes F).both ((Run.yes F).both (pt.both dir))).congr fun i ↦ by
        rw [he,ite_eq_left i.1.2,ite_eq_left i.2];rfl
    intro F r
    have data := (tag.snd.pull r).congr fun i ↦ ite_eq_right i.2
    have pt : SP F (fun i ↦ .integerVector (Localization.drop (x i.1.1))) := by
      refine (hn.pull (r.trans l)).vector fun _ j hi ↦ ?_
      exact (data.pull j).entry (j := fun i ↦ i.2.castSucc) hi
    exact ((Run.yes F).both ((Run.no F).both pt)).congr fun i ↦ by
      rw [he,ite_eq_left i.1.2,ite_eq_right i.2];rfl
  intro D l
  exact ((Run.no D).both (Run.no D)).congr fun i ↦ by rw [he,ite_eq_right i.2];rfl

end

private structure rankOneChange_aux_Result where
  I : rankOneChange_aux_Input
  hn : 0 < I.n
  a : Answer (I.n+1)

private def rankOneChange_aux_pairOut (J : rankOneChange_aux_Result) :=
  Value.pair (rankOneChange_aux_src J.I) (.ipAnswer J.a)

private theorem rankOneChange_aux_finish :
    ∃ q, Seed.Integral.Runs (fun J ↦ (rankOneChange_aux_pairOut J).words)
      (fun J B ↦ (rankOneChange_aux_pairOut J).width ≤ B) rankOneChange_aux_pairOut q
      (fun J ↦ .ipAnswer (rankOneChange_aux_trim J.a)) := by
  let E := make (fun J ↦ (rankOneChange_aux_pairOut J).words) rankOneChange_aux_pairOut Small.base
  have arg : Act E rankOneChange_aux_pairOut := Act.arg E rfl
  have a : SP E rankOneChange_aux_pairOut := Run.arg _
  exact Act.begin (E := E) (fun _ ↦ rfl) arg arg.fst.fst.fst.snd.snd.snd.snd (fun J ↦ J.hn)
    (rankOneChange_aux_project a.fst.snd.snd.len a.snd)

/-! ### Polynomial bounds for composition -/

private theorem rankOneChange_aux_before {Ω : Type*} {N : Ω → ℕ} {x y : Ω → Value} {p : ICode}
    (hp : Seed.Integral.Runs N (fun i B ↦ (x i).width ≤ B) x p y) (d e : ℕ) :
    ∃ d' e' : ℕ, ∀ (i : Ω) {q : ICode} {n : ℕ} {correct : Answer n → Prop},
      Solves q d e (N i) (y i) correct → Solves (.comp p q) d' e' (N i) (x i) correct := by
  have hw := hp.out.2
  obtain ⟨t, ht, htime, hbits⟩ := hp
  obtain ⟨d', hd⟩ := Time.bound ((htime.add ((Small.base.add (.const 2)).pow d)).add (.const 1))
  obtain ⟨e', he⟩ := hbits.max (((Small.base.add hw).add (.const 2)).pow e)
  refine ⟨d', e', ?_⟩
  rintro i q n correct ⟨u, out, hu, _, huTime, huBits, ok⟩
  rw [one_mul] at huTime huBits
  have exec := IExec.comp (ht i) hu
  refine ⟨_, _, exec, (Seed.Integral.noCalls exec).1, ?_, ?_, ok⟩
  · rw [one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add_left huTime _) _).trans (hd i)
  rw [one_mul]
  exact (max_le_max le_rfl huBits).trans (he i (x i).width le_rfl)

private theorem rankOneChange_aux_split {Ω : Type*} {N n : Ω → ℕ} {x : Ω → Value} {p : ICode}
    {C : Ω → Prop} [DecidablePred C]
    (hp : Seed.Integral.Runs N (fun i B ↦ (x i).width ≤ B) x p (fun i ↦ .bit (decide (C i))))
    (d e f g : ℕ) :
    ∃ d' e' : ℕ, ∀ (i : Ω) {q r : ICode} {correct : Answer (n i) → Prop},
      (C i → Solves q d e (N i) (x i) correct) →
      (¬ C i → Solves r f g (N i) (x i) correct) →
      Solves (.branch p q r) d' e' (N i) (x i) correct := by
  obtain ⟨a,ha,ht,hw⟩ := hp
  have t : Time N (fun i ↦ N i + 2) := Small.base.add (.const 2)
  have b : Small N (fun i B ↦ (x i).width ≤ B) (fun i ↦ N i + (x i).width + 2) :=
    (Small.base.add (Small.budget fun _ _ h ↦ h)).add (.const 2)
  obtain ⟨d',hd⟩ := Time.bound ((ht.add ((t.pow d).max (t.pow f))).add (.const 1))
  obtain ⟨e',he⟩ := hw.max ((b.pow e).max (b.pow g))
  refine ⟨d',e',?_⟩
  intro i q r correct yes no
  have h := ha i
  dsimp only at h
  by_cases hi : C i
  · rw [decide_eq_true hi] at h
    obtain ⟨s,y,hs,_,st,sw,ok⟩ := yes hi
    rw [one_mul] at st sw
    have run := IExec.branchT (r := r) h hs
    refine ⟨_,_,run,(Seed.Integral.noCalls run).1,?_,?_,ok⟩
    · rw [one_mul]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (st.trans (le_max_left ..)) _) _).trans (hd i)
    rw [one_mul]
    exact (max_le_max le_rfl (sw.trans (le_max_left ..))).trans (he i (x i).width le_rfl)
  rw [decide_eq_false hi] at h
  obtain ⟨s,y,hs,_,st,sw,ok⟩ := no hi
  rw [one_mul] at st sw
  have run := IExec.branchF (q := q) h hs
  refine ⟨_,_,run,(Seed.Integral.noCalls run).1,?_,?_,ok⟩
  · rw [one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (st.trans (le_max_right ..)) _) _).trans (hd i)
  rw [one_mul]
  exact (max_le_max le_rfl (sw.trans (le_max_right ..))).trans (he i (x i).width le_rfl)

/-- Theorem 13.1 on the signed rows with the coordinate prefix removed. -/
private theorem rankOneChange_aux_ordinary (B h k : ℕ) (hB : 1 ≤ B) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ J : rankOneChange_aux_Query, (J.L.G ≃+ G) →
        Near.RegularDeletion J.I.T h k → AllMinors (rankOneChange_aux_stack J.I) B →
        let K := rankOneChange_aux_request J
        Solves q d e K.size K.input K.problem.Correct := by
  obtain ⟨q,hq⟩ := regularityWithUnitRows B (h+1) (k+1) hB
  obtain ⟨p,hp⟩ := rankOneChange_aux_interface
  refine ⟨.comp p q,?_⟩
  intro G _ _
  obtain ⟨d,e,solve⟩ := hq G
  obtain ⟨d',e',cost⟩ := rankOneChange_aux_before hp d e
  refine ⟨d',e',?_⟩
  intro J iso hd hb K
  apply cost J
  have run := solve J.L J.c (rankOneChange_aux_A J.I)
    (rankOneChange_aux_lower J.I J.b) (rankOneChange_aux_upper J.I J.b)
    (fun _ ↦ none) (rankOneChange_aux_limit J.I J.b) iso
    (SignedRows.copy hb (rankOneChange_aux_copyA J.I)) (rankOneChange_aux_delete J.I hd)
  rw [rankOneChange_aux_correct] at run
  exact run

private def rankOneChange_aux_N (I : rankOneChange_aux_Input) := rankOneChange_aux_size I.base

/-- Theorem 15.1 substitutes the ordinary solver. Charge the enlarged row
count and the two extra inequalities to the original dimension sum. -/
private theorem rankOneChange_aux_enlarged (B h k : ℕ) (hB : 1 ≤ B) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : rankOneChange_aux_Input, 0 < I.n → (I.L.G ≃+ G) →
        Near.RegularDeletion I.T h k → AllMinors (rankOneChange_aux_stack I) B →
        let X := rankOneChange_aux_column B I
        Solves q d e (rankOneChange_aux_N I) X.input X.Correct := by
  obtain ⟨q,hq⟩ := rankOneChange_aux_ordinary B h k hB
  obtain ⟨Q,hQ⟩ := Column.extendSolver q
  refine ⟨Q,?_⟩
  intro G _ _
  obtain ⟨f,g,solve⟩ := hq G
  obtain ⟨d,e,run⟩ := hQ G B f g
  let N := rankOneChange_aux_N
  let X := rankOneChange_aux_column B
  let S := fun I ↦ rankOneChange_aux_rows I + I.n + I.L.m
  let w := fun I ↦ (X I).input.width
  let pre := fun I b ↦ w I ≤ b
  have size : Time N S := by
    have base : Time N N := Small.base
    refine (((base.add base).add (.const 2)).add base).mono fun I ↦ ?_
    unfold S N rankOneChange_aux_rows rankOneChange_aux_N rankOneChange_aux_size
    omega
  have width : Small N pre w := Small.budget fun _ _ h ↦ h
  obtain ⟨d',hd⟩ := Time.bound ((size.add (.const 2)).pow d)
  obtain ⟨e',he⟩ := ((size.of_time.add width).add (.const 2)).pow e
  refine ⟨d',e',?_⟩
  intro I hn iso hdI hbI Y
  have bounded : Y.Bounded := ⟨hB,fun l _ ↦ rankOneChange_aux_bound I hbI l⟩
  have cap : Y.D ≤ (rankOneChange_aux_rows I + I.n + 2)^B :=
    (Nat.lt_two_pow_self (n := B)).le.trans (Nat.pow_le_pow_left (by omega) B)
  obtain ⟨t,y,ht,hc,ha,hb,h⟩ := run Y iso bounded cap
    (fun L f b c ↦ solve ⟨I,hn,L,b,c⟩ f hdI hbI)
  exact ⟨t,y,ht,hc,ha.trans (Nat.mul_le_mul_left 1 (hd I)),
    hb.trans (Nat.mul_le_mul_left 1 (he I (w I) le_rfl)),h⟩

private theorem rankOneChange_aux_boxWords :
    Time rankOneChange_aux_size (fun I ↦ (rankOneChange_aux_box I).words) := by
  let rows := fun I : rankOneChange_aux_Data ↦ ordinary I.L I.T 0 I.c
  have base : Time rankOneChange_aux_size (fun I ↦ (rows I).input.words) := Rows.words.pull rows
  have hp : Time rankOneChange_aux_size (fun I ↦ I.p) := Small.base.mono fun I ↦ by
    unfold rankOneChange_aux_size; omega
  have hn : Time rankOneChange_aux_size (fun I ↦ I.n) := Small.base.mono fun I ↦ by
    unfold rankOneChange_aux_size; omega
  have ends {n : ℕ} (v : Vec (Option ℤ) n) : (Value.ends v).words = n * 3 + n + 1 := by
    simp [Value.ends, Value.endpoint, Value.words]
  have P := ((hp.mul (.const 3)).add hp).add (.const 1)
  have Q := ((hn.mul (.const 3)).add hn).add (.const 1)
  refine (((base.add (P.add P)).add (Q.add Q)).add (.const 4)).mono fun I ↦ ?_
  simp only [rankOneChange_aux_box,boxInput,rowInput,rows,ordinary,StrictIP.Data.input,Value.words,ends]
  omega

private theorem rankOneChange_aux_words :
    Time rankOneChange_aux_N (fun I ↦ (rankOneChange_aux_src I).words) := by
  have hp : Time rankOneChange_aux_N (fun I ↦ I.p) := Small.base.mono fun I ↦ by
    unfold rankOneChange_aux_N rankOneChange_aux_size;omega
  have hn : Time rankOneChange_aux_N (fun I ↦ I.n) := Small.base.mono fun I ↦ by
    unfold rankOneChange_aux_N rankOneChange_aux_size;omega
  simp only [rankOneChange_aux_src,Value.words,Value.integerVector,Value.rats_words]
  exact ((rankOneChange_aux_boxWords.pull rankOneChange_aux_Input.base).add
    ((((hp.add hp).add (.const 1)).add ((hn.add hn).add (.const 1))).add (.const 1))).add (.const 1)

private theorem rankOneChange_aux_rebase {Ω Ψ : Type*} {N : Ω → ℕ} {P : Ω → ℕ → Prop}
    {x y : Ψ → Value} {q : ICode} (f : Ω → Ψ)
    (h : Seed.Integral.Runs (fun j ↦ (x j).words) (fun j B ↦ (x j).width ≤ B) x q y)
    (hx : Seed.Integral.Fits N P (fun i ↦ x (f i))) :
    Seed.Integral.Runs N P (fun i ↦ x (f i)) q (fun i ↦ y (f i)) := by
  obtain ⟨t,he,ht,e,hw⟩ := h
  obtain ⟨d,hd⟩ := ht.bound
  exact ⟨fun i ↦ t (f i),fun i ↦ he (f i),
    ((hx.1.add (.const 2)).pow d).mono fun i ↦ hd (f i),
    (((hx.1.of_time.add hx.2).add (.const 2)).pow e).mono fun i ↦ hw (f i) _ le_rfl⟩

private theorem rankOneChange_aux_positive (B h k : ℕ) (hB : 1 ≤ B) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : rankOneChange_aux_Input, 0 < I.n → (I.L.G ≃+ G) →
        Near.RegularDeletion I.T h k → AllMinors (rankOneChange_aux_stack I) B →
        Solves q d e (rankOneChange_aux_N I) (rankOneChange_aux_src I) (rankOneChange_aux_goal I) := by
  let V := {I : rankOneChange_aux_Input // 0 < I.n}
  let E := make (fun i : V ↦ rankOneChange_aux_N i.val)
    (fun i ↦ rankOneChange_aux_src i.val) (rankOneChange_aux_words.pull Subtype.val)
  have arg : Act E (fun i ↦ rankOneChange_aux_src i.val) := Act.arg _ rfl
  have src : SP E (fun i ↦ rankOneChange_aux_src i.val) := Run.arg _
  obtain ⟨start,hs⟩ := Act.begin (E := E) (fun _ ↦ rfl) arg arg.fst.fst.snd.snd.snd.snd
    (fun i ↦ i.property) (rankOneChange_aux_prepare B src)
  obtain ⟨same,hi⟩ := arg
  obtain ⟨last,hl⟩ := rankOneChange_aux_finish
  obtain ⟨q,hq⟩ := rankOneChange_aux_enlarged B h k hB
  refine ⟨.comp (.pair same (.comp start q)) last,?_⟩
  intro G _ _
  obtain ⟨d,e,solve⟩ := hq G
  obtain ⟨d',e',before⟩ := rankOneChange_aux_before hs d e
  let Ω := {i : V // Nonempty (i.val.L.G ≃+ G) ∧ Near.RegularDeletion i.val.T h k ∧
    AllMinors (rankOneChange_aux_stack i.val) B}
  let I := fun u : Ω ↦ u.val.val
  let N := fun u ↦ rankOneChange_aux_N (I u)
  let x := fun u ↦ rankOneChange_aux_src (I u)
  let P := fun u b ↦ (x u).width ≤ b
  have each (u : Ω) : ∃ (a : Answer ((I u).n+1)) (t : Cost),
      IExec (.comp start q) (x u) t (.ipAnswer a) ∧ t.time ≤ (N u+2)^d' ∧
        t.bits ≤ (N u+(x u).width+2)^e' ∧ (rankOneChange_aux_column B (I u)).Correct a := by
    obtain ⟨s,_,he,_,ht,hw,a,rfl,ha⟩ := before u.val
      (solve (I u) u.val.property u.property.1.some u.property.2.1 u.property.2.2)
    rw [one_mul] at ht hw
    exact ⟨a,s,he,ht,hw,ha⟩
  choose a t exec time bits valid using each
  have width : Small N P (fun u ↦ (x u).width) := Small.budget fun _ _ h ↦ h
  have main : Seed.Integral.Runs N P x (.comp start q) (fun u ↦ .ipAnswer (a u)) :=
    ⟨t,exec,((Small.base.add (.const 2)).pow d').mono time,
      (((Small.base.add width).add (.const 2)).pow e').mono bits⟩
  have idRun : Seed.Integral.Runs N P x same x := by
    obtain ⟨s,he,ht,hw⟩ := hi
    exact ⟨fun u ↦ s u.val,fun u ↦ he u.val,ht.pull Subtype.val,hw.pull Subtype.val⟩
  let J := fun u ↦ (⟨I u,u.val.property,a u⟩ : rankOneChange_aux_Result)
  have pair := idRun.pair main
  obtain ⟨s,he,ht,f,hf⟩ := pair.comp (rankOneChange_aux_rebase J hl pair.out)
  obtain ⟨g,hg⟩ := ht.bound
  refine ⟨g,f,?_⟩
  intro A hn iso hd hb
  let u : Ω := ⟨⟨A,hn⟩,⟨iso⟩,hd,hb⟩
  exact ⟨_,_,he u,(Seed.Integral.noCalls (he u)).1,by rw [one_mul];exact hg u,
    by rw [one_mul];exact hf u _ le_rfl,_,rfl,rankOneChange_aux_restore _ _ (valid u)⟩

private theorem rankOneChange_aux_supplied (B h k : ℕ) (hB : 1 ≤ B) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : rankOneChange_aux_Input, (I.L.G ≃+ G) →
        Near.RegularDeletion I.T h k → AllMinors (rankOneChange_aux_stack I) B →
        Solves q d e (rankOneChange_aux_N I) (rankOneChange_aux_src I) (rankOneChange_aux_goal I) := by
  let E := make rankOneChange_aux_N rankOneChange_aux_src rankOneChange_aux_words
  have arg : Act E rankOneChange_aux_src := Act.arg _ rfl
  obtain ⟨test,testRun⟩ := arg.snd.snd.len.empty
  obtain ⟨first,project⟩ := arg.fst
  obtain ⟨q,hq⟩ := regularityWithUnitRows B h k hB
  obtain ⟨r,hr⟩ := rankOneChange_aux_positive B h k hB
  refine ⟨.branch test (.comp first q) r,?_⟩
  intro G _ _
  obtain ⟨d,e,base⟩ := hq G
  obtain ⟨f,g,positive⟩ := hr G
  obtain ⟨d',e',before⟩ := rankOneChange_aux_before project d e
  obtain ⟨a,b,split⟩ := rankOneChange_aux_split (n := fun I ↦ I.n) testRun d' e' f g
  refine ⟨a,b,?_⟩
  intro I iso hd hb
  refine split I (fun hn ↦ ?_) fun hn ↦ positive I (Nat.pos_of_ne_zero hn) iso hd hb
  have he : I.v = 0 := funext fun i ↦ by have := i.isLt;omega
  have hT : AllMinors I.T B := fun l a c ↦ hb l (Sum.inl ∘ a) c
  unfold rankOneChange_aux_goal
  rw [he,vecMulVec_zero,add_zero]
  exact before I (base I.L I.c I.T I.lo I.hi I.l I.r iso hT hd)

/-! ### Recovering integral factors from the two endpoints

A nonzero pivot bounds the content of its row. Test candidate contents
against the full difference matrix before multiplying by the parameter. -/

open GroupOptimization.Affine (Cross part factors)

section
variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
  {M : ℕ} {A : ∀ u, Mat ℤ (p u) (n u)} {i : ∀ u, Fin (p u)}
  {j : ∀ u, Fin (n u)} {d : Ω → ℕ} {x y : Ω → ℤ}

private theorem rankOneChange_aux_eq (hx : SP E (fun i ↦ .rat (x i)))
    (hy : SP E (fun i ↦ .rat (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) :=
  (hx.eqQ hy).iff fun _ ↦ Int.cast_inj

private theorem rankOneChange_aux_table (hx : SP E (fun i ↦ .rat (x i)))
    (hy : SP E (fun i ↦ .rat (y i))) (s : Finset (ℤ × ℤ)) :
    SP E (fun i ↦ .rat ((if (x i,y i) ∈ s then x i / y i else 0 : ℤ) : ℚ)) := by
  induction s using Finset.induction_on with
  | empty => simpa using Run.zeroQ E
  | insert a s _ ih =>
    have h := (rankOneChange_aux_eq hx (Run.literalInt E a.1)).conj
      (rankOneChange_aux_eq hy (Run.literalInt E a.2))
    refine (h.ite (Run.literalInt E (a.1 / a.2)) ih).congr fun i ↦ ?_
    by_cases he : x i = a.1 ∧ y i = a.2
    · simp [he.1,he.2]
    simp [he,Prod.ext_iff]

private theorem rankOneChange_aux_div (hx : SP E (fun i ↦ .rat (x i)))
    (hy : SP E (fun i ↦ .rat (y i))) (hb : ∀ i, |x i| ≤ M) (hc : ∀ i, |y i| ≤ M) :
    SP E (fun i ↦ .rat (x i / y i : ℤ)) := by
  let s := Finset.Icc (-(M : ℤ)) (M : ℤ)
  refine (rankOneChange_aux_table hx hy (s ×ˢ s)).congr fun i ↦ ?_
  have hm : (x i, y i) ∈ s ×ˢ s :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hb _)),
      Finset.mem_Icc.mpr (abs_le.mp (hc _))⟩
  rw [ite_eq_left hm]

private theorem rankOneChange_aux_matrixEq {U : ∀ u, Mat ℤ (p u) (n u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hb : SP E (fun u ↦ .mat (overQ (U u)))) :
    SP E (fun u ↦ .bit (decide (A u = U u))) := by
  have h := ha.len.all (R := fun u i ↦ ∀ j, A u i j = U u i j) ?_
  · exact h.iff fun _ ↦ ⟨fun t ↦ Matrix.ext t,fun t _ _ ↦ by rw [t]⟩
  intro F l hi
  have hx := (ha.pull l).line hi
  have hy := (hb.pull l).line hi
  exact (hx.len.all (R := fun u j ↦ A u.1 u.2 j = U u.1 u.2 j) fun _ f hj ↦
    rankOneChange_aux_eq ((hx.pull f).entry hj) ((hy.pull f).entry hj)).congr fun _ ↦ by congr 2

private theorem rankOneChange_aux_multiple {v : ∀ i, Vec ℤ (n i)}
    (ht : SP E (fun i ↦ .rat (x i))) (hv : SP E (fun i ↦ .heights (v i))) :
    SP E (fun i ↦ .heights (x i • v i)) := by
  refine hv.len.vector fun _ l hj ↦ ?_
  exact ((ht.pull l).mulQ ((hv.pull l).entry hj)).congr fun _ ↦ by simp

private theorem rankOneChange_aux_outer {a : ∀ i, Vec ℤ (p i)} {b : ∀ i, Vec ℤ (n i)}
    (ha : SP E (fun i ↦ .heights (a i))) (hb : SP E (fun i ↦ .heights (b i))) :
    SP E (fun i ↦ .mat (overQ (vecMulVec (a i) (b i)))) := by
  refine ha.len.vec fun _ l hi ↦ ?_
  exact rankOneChange_aux_multiple ((ha.pull l).entry hi) (hb.pull l)

private theorem rankOneChange_aux_trial (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val))
    (hd : SP E (fun u ↦ .idx (d u)))
    (hb : ∀ u r c, |A u r c| ≤ M) (hle : ∀ u, d u ≤ M) :
    SP E (fun u ↦ .heights (factors (A u) (i u) (j u) (d u))) ∧
    SP E (fun u ↦ .heights (part (A u) (i u) (d u))) := by
  have hr := ha.line hi
  have hd' : SP E (fun u ↦ .rat ((d u : ℤ) : ℚ)) := hd.castQ.congr fun _ ↦ by simp
  have hv : SP E (fun u ↦ .heights (part (A u) (i u) (d u))) := by
    refine hr.len.vector fun _ l hc ↦ ?_
    exact rankOneChange_aux_div ((hr.pull l).entry hc) (hd'.pull l)
      (fun u ↦ hb _ _ _) (fun u ↦ by simp [hle])
  refine ⟨?_,hv⟩
  have hw := hv.entry hj
  refine ha.len.vector fun _ l hx ↦ ?_
  exact rankOneChange_aux_div (((ha.pull l).line hx).entry (hj.pull l)) (hw.pull l)
    (fun u ↦ hb _ _ _) (fun u ↦ (Int.abs_ediv_le_abs _ _).trans (hb _ _ _))

private theorem rankOneChange_aux_factors (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hn : SP E (fun u ↦ .idx (n u)))
    (hb : ∀ u r c, |A u r c| ≤ M) (hr : ∀ u, Cross (A u)) (hz : ∀ u, A u ≠ 0) :
    ∃ (a : ∀ u, Vec ℤ (p u)) (b : ∀ u, Vec ℤ (n u)),
      SP E (fun u ↦ .heights (a u)) ∧ SP E (fun u ↦ .heights (b u)) ∧
      ∀ u, A u = vecMulVec (a u) (b u) := by
  have hex (u) : ∃ i j, A u i j ≠ 0 := by
    by_contra! ho
    exact hz u (Matrix.ext ho)
  let i := fun u ↦ pick (hex u)
  let j := fun u ↦ pick (pick_spec (hex u))
  have hi : SP E (fun u ↦ .idx (i u).val) := by
    refine ha.len.selectIndex (R := fun u i ↦ ∃ j, A u i j ≠ 0) hex fun _ l hi ↦ ?_
    refine ((hn.pull l).any (R := fun v j ↦ A v.1 v.2 j ≠ 0) ?_).congr fun _ ↦ by congr 2
    intro D f hj
    exact (rankOneChange_aux_eq (((ha.pull l).line hi).pull f |>.entry hj) (Run.literalInt D 0)).neg
  have hj : SP E (fun u ↦ .idx (j u).val) := by
    refine hn.selectIndex (R := fun u j ↦ A u (i u) j ≠ 0)
      (fun u ↦ pick_spec (hex u)) fun D l hj ↦ ?_
    exact (rankOneChange_aux_eq (((ha.line hi).pull l).entry hj) (Run.literalInt D 0)).neg
  let R := fun u (d : Fin (M+1)) ↦ A u =
    vecMulVec (factors (A u) (i u) (j u) d.val) (part (A u) (i u) d.val)
  have h (u) : ∃ d, R u d := by
    have hij : A u (i u) (j u) ≠ 0 := pick_spec (pick_spec (hex u))
    obtain ⟨d,_,hd,_,he⟩ := (hr u).recover hij
    have hb' := hb u (i u) (j u)
    rw [← Int.natCast_natAbs] at hb'
    exact ⟨⟨d,by omega⟩,he⟩
  have hd := (Run.const E (M+1)).selectIndex (R := R) h ?_
  · obtain ⟨hf,hp⟩ := rankOneChange_aux_trial ha hi hj hd hb (fun _ ↦ Nat.le_of_lt_succ (Fin.isLt _))
    exact ⟨_,_,hf,hp,fun u ↦ pick_spec (h u)⟩
  intro F l hd
  obtain ⟨hf,hp⟩ := rankOneChange_aux_trial (ha.pull l) (hi.pull l) (hj.pull l) hd
    (fun _ ↦ hb _) (fun _ ↦ Nat.le_of_lt_succ (Fin.isLt _))
  exact (rankOneChange_aux_matrixEq (ha.pull l) (rankOneChange_aux_outer hf hp)).congr
    fun _ ↦ by congr 2

end

private theorem rankOneChange_aux_extra {T U : Mat ℤ p n} {Δ C : ℕ}
    (hΔ : 1 ≤ Δ) (hC : 1 ≤ C) (ht : AllMinors T Δ) (hu : AllMinors U C)
    (hne : T ≠ U) {x : Vec ℤ p} {v : Vec ℤ n} (he : T - U = vecMulVec x v) :
    AllMinors (T.fromRows (of fun _ : Fin 1 ↦ v)) (2*Δ*C) := by
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,zero_vecMulVec] at he
    exact hne (sub_eq_zero.mp he)
  obtain ⟨linear,bound⟩ := minorsAfterAdjoiningRow T x v 1 Δ C hx (by norm_num) hΔ hC
  apply bound
  intro k I J
  obtain ⟨σ,ξ,h⟩ := linear k I J
  refine ⟨σ,ξ,h,?_,?_⟩
  · have h0 := h 0
    simp only [zero_smul,add_zero,zero_mul] at h0
    rw [← h0]
    exact ht _ _ _
  have h1 := h (-1)
  simp only [neg_one_smul,← he,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul] at h1
  rw [one_mul,← h1]
  exact hu _ _ _

private structure rankOneChange_aux_Pencil (Δ C : ℕ) where
  I : rankOneChange_aux_Data
  U : Mat ℤ I.p I.n
  a : ℤ
  ht : AllMinors I.T Δ
  hu : AllMinors U C
  hr : (overQ (I.T - U)).rank ≤ 1

section
variable {Δ C : ℕ}

private def rankOneChange_aux_endpoints (J : rankOneChange_aux_Pencil Δ C) :=
  Value.pair (rankOneChange_aux_box J.I) (.pair (.integerMatrix J.U) (.rat J.a))

private def rankOneChange_aux_dim (J : rankOneChange_aux_Pencil Δ C) := rankOneChange_aux_size J.I

private theorem rankOneChange_aux_endpointWords :
    Time (@rankOneChange_aux_dim Δ C) (fun J ↦ (rankOneChange_aux_endpoints J).words) := by
  let N := @rankOneChange_aux_dim Δ C
  have hp : Time N (fun J ↦ J.I.p) := Small.base.mono fun J ↦ by
    unfold N rankOneChange_aux_dim rankOneChange_aux_size;omega
  have hn : Time N (fun J ↦ J.I.n) := Small.base.mono fun J ↦ by
    unfold N rankOneChange_aux_dim rankOneChange_aux_size;omega
  have mat := ((hp.mul ((hn.add hn).add (.const 1))).add hp).add (.const 1)
  have base := rankOneChange_aux_boxWords.pull (@rankOneChange_aux_Pencil.I Δ C)
  refine ((base.add ((mat.add (.const 1)).add (.const 1))).add (.const 1)).mono fun J ↦ ?_
  have eq : (Value.integerMatrix J.U).words = J.I.p * (J.I.n + J.I.n + 1) + J.I.p + 1 :=
    Value.mat_words (overQ J.U)
  simp only [rankOneChange_aux_endpoints, Value.words, eq, le_refl]

/-- Comparing endpoints only uses entries already in the input. This also
handles empty matrices, for which a cost denominator may not be available. -/
private theorem rankOneChange_aux_test :
    ∃ q, Seed.Integral.Runs (@rankOneChange_aux_dim Δ C)
      (fun J B ↦ (rankOneChange_aux_endpoints J).width ≤ B) rankOneChange_aux_endpoints q
      (fun J ↦ .bit (decide (J.I.T = J.U))) := by
  let E := make _ _ (@rankOneChange_aux_endpointWords Δ C)
  have arg : Act E rankOneChange_aux_endpoints := Act.arg _ rfl
  have a : Seed.SP E rankOneChange_aux_endpoints := Seed.Run.arg _
  have ht := a.fst.fst.snd.fst
  have hu := a.snd.fst
  have same : Seed.SP E (fun J ↦ .bit (decide (J.I.T = J.U))) := by
    have all := ht.len.all (R := fun J i ↦ ∀ j, J.I.T i j = J.U i j) ?_
    · exact all.iff fun _ ↦ ⟨fun t ↦ Matrix.ext t,fun t _ _ ↦ by rw [t]⟩
    intro D l i
    have x := (ht.pull l).get (i := fun j ↦ j.2) i
    have y := (hu.pull l).get (i := fun j ↦ j.2) i
    refine (x.len.all (R := fun v j ↦ v.1.I.T v.2 j = v.1.U v.2 j) ?_).congr fun _ ↦ by congr 2
    intro F r j
    exact (((x.pull r).get (i := fun v ↦ v.2) j).eqQ
      ((y.pull r).get (i := fun v ↦ v.2) j)).iff fun _ ↦ Int.cast_inj
  obtain ⟨_,table⟩ := arg.fst.fst.fst.fst
  obtain ⟨_,idRun⟩ := arg
  have padded := idRun.pair (table.pair idRun)
  have start := padded.comp (Seed.Integral.start (fun J ↦ (J.I.L.e.symm 0).pos) padded.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) same
  exact ⟨_,((start.comp start.out.first).pair idRun).comp run⟩

private theorem rankOneChange_aux_entryBound {A : Mat ℤ p n} (h : AllMinors A Δ)
    (i : Fin p) (j : Fin n) : |A i j| ≤ (Δ : ℤ) := by
  have hl := h 1 (fun _ ↦ i) (fun _ ↦ j)
  rw [det_fin_one] at hl
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hl

private abbrev rankOneChange_aux_Different (Δ C : ℕ) :=
  {J : rankOneChange_aux_Pencil Δ C // J.I.T ≠ J.U}

private theorem rankOneChange_aux_factorProgram (Δ C : ℕ) :
    ∃ (u : ∀ J : rankOneChange_aux_Different Δ C, Vec ℤ J.val.I.p)
      (v : ∀ J : rankOneChange_aux_Different Δ C, Vec ℤ J.val.I.n) (q : ICode),
      Seed.Integral.Runs (fun J ↦ rankOneChange_aux_dim J.val)
        (fun J B ↦ (rankOneChange_aux_endpoints J.val).width ≤ B)
        (fun J ↦ rankOneChange_aux_endpoints J.val) q
        (fun J ↦ rankOneChange_aux_src ⟨J.val.I,J.val.a • u J,v J⟩) ∧
      ∀ J, J.val.I.T - J.val.U = vecMulVec (u J) (v J) := by
  let V := rankOneChange_aux_Different Δ C
  let E := make (fun J : V ↦ rankOneChange_aux_dim J.val)
    (fun J ↦ rankOneChange_aux_endpoints J.val) (rankOneChange_aux_endpointWords.pull Subtype.val)
  have arg : Act E (fun J ↦ rankOneChange_aux_endpoints J.val) := Act.arg _ rfl
  have a : SP E (fun J ↦ rankOneChange_aux_endpoints J.val) := Run.arg _
  have T := a.fst.fst.snd.fst
  have U := a.snd.fst
  let D := fun J : V ↦ J.val.I.T - J.val.U
  have diff : SP E (fun J ↦ .mat (overQ (D J))) := by
    refine T.len.vec fun F l i ↦ ?_
    have x := (T.pull l).get (i := fun j ↦ j.2) i
    have y := (U.pull l).get (i := fun j ↦ j.2) i
    refine x.len.vector fun G r j ↦ ?_
    exact (((x.pull r).entry j).subQ ((y.pull r).entry j)).congr fun _ ↦ by
      simp [overQ,D]
  have entries (J : V) (i j) : |D J i j| ≤ ((Δ+C : ℕ) : ℤ) := by
    rw [Nat.cast_add]
    exact (abs_sub ..).trans (add_le_add (rankOneChange_aux_entryBound J.val.ht i j)
      (rankOneChange_aux_entryBound J.val.hu i j))
  obtain ⟨u,v,hu,hv,he⟩ := rankOneChange_aux_factors diff a.fst.snd.fst.len entries
    (fun J ↦ GroupOptimization.Affine.Cross.of_rank J.val.hr) (fun J ↦ sub_ne_zero.mpr J.property)
  have hn (J : V) : 0 < J.val.I.n := by
    by_contra! hn
    exact J.property (Matrix.ext fun i j ↦ by have := j.isLt;omega)
  have out := a.fst.both ((rankOneChange_aux_multiple a.snd.snd hu).both hv)
  obtain ⟨q,run⟩ := Act.begin (E := E) (fun _ ↦ rfl) arg arg.fst.fst.snd.snd.snd.snd hn out
  exact ⟨u,v,q,run,he⟩

end

/-- Proposition 15.4 (Optimization after a rank-one change).
Under the hypotheses of Theorem 13.1, optimize for T + uvᵀ in deterministic strongly
polynomial time given integral u, v and a fixed bound on minors after adjoining vᵀ.
This also holds for T + a(T − T′) given any integer a and an integral T′ with bounded
minors and rank(T − T′) ≤ 1. -/
theorem rankOneChange
    (Δ h k B C : ℕ) (hΔ : 1 ≤ Δ) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (T : Matrix (Fin p) (Fin n) ℤ) (u : Fin p → ℤ) (v : Fin n → ℤ)
        (lo hi : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → Near.RegularDeletion T h k → AllMinors T Δ →
        -- The singleton row index appends vᵀ below T.
        AllMinors (T.fromRows (Matrix.of fun _ : Fin 1 ↦ v)) B →
        Solves q d e (p + n + L.m)
          (.pair (boxInput L c T lo hi l' u') (.pair (.integerVector u) (.integerVector v)))
          (BoxOptimum L c (T + vecMulVec u v) lo hi l' u')) ∧
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (T T' : Matrix (Fin p) (Fin n) ℤ) (a : ℤ)
        (lo hi : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → Near.RegularDeletion T h k → AllMinors T Δ → AllMinors T' C →
        (overQ (T - T')).rank ≤ 1 →
        Solves q d e (p + n + L.m)
          (.pair (boxInput L c T lo hi l' u') (.pair (Value.integerMatrix T') (.rat a)))
          (BoxOptimum L c (T + a • (T - T')) lo hi l' u')) := by
  constructor
  · obtain ⟨q,hq⟩ := rankOneChange_aux_supplied B h k hB
    refine ⟨q,?_⟩
    intro G _ _
    obtain ⟨d,e,solve⟩ := hq G
    refine ⟨d,e,?_⟩
    intro p n L c T u v lo hi l' u' iso hd _ hb
    exact solve ⟨⟨p,n,L,c,T,lo,hi,l',u'⟩,u,v⟩ iso hd hb
  obtain ⟨q,hq⟩ := regularityWithUnitRows Δ h k hΔ
  obtain ⟨r,hr⟩ := rankOneChange_aux_supplied (2*Δ*C) h k
    (Nat.mul_pos (Nat.mul_pos (by decide) hΔ) hC)
  obtain ⟨test,htest⟩ := rankOneChange_aux_test (Δ := Δ) (C := C)
  let E := make _ _ (@rankOneChange_aux_endpointWords Δ C)
  have arg : Act E rankOneChange_aux_endpoints := Act.arg _ rfl
  obtain ⟨first,hfirst⟩ := arg.fst
  obtain ⟨u,v,factor,hfactor,eq⟩ := rankOneChange_aux_factorProgram Δ C
  refine ⟨.branch test (.comp first q) (.comp factor r),?_⟩
  intro G _ _
  obtain ⟨d,e,base⟩ := hq G
  obtain ⟨f,g,supplied⟩ := hr G
  obtain ⟨d',e',left⟩ := rankOneChange_aux_before hfirst d e
  obtain ⟨f',g',right⟩ := rankOneChange_aux_before hfactor f g
  obtain ⟨a,b,split⟩ := rankOneChange_aux_split (n := fun J ↦ J.I.n) htest d' e' f' g'
  refine ⟨a,b,?_⟩
  intro p n L c T U z lo hi l' u' iso hd ht hu hD
  let J : rankOneChange_aux_Pencil Δ C := ⟨⟨p,n,L,c,T,lo,hi,l',u'⟩,U,z,ht,hu,hD⟩
  refine split J (fun he ↦ ?_) (fun he ↦ ?_)
  · change T = U at he
    rw [← he,sub_self,smul_zero,add_zero]
    exact left J (base L c T lo hi l' u' iso ht hd)
  let i : rankOneChange_aux_Different Δ C := ⟨J,he⟩
  have hEq : T - U = vecMulVec (u i) (v i) := eq i
  have hb := rankOneChange_aux_extra hΔ hC ht hu he hEq
  have run := supplied ⟨J.I,z • u i,v i⟩ iso hd hb
  rw [hEq,← smul_vecMulVec]
  exact right i run

end GroupConstrainedIP
end GroupOptimization
