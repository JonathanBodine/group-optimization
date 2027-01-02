import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.ImprovementStepHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow

section

open Shared Shared.Flow.Cone.Tariff Shared.Stable
open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program
local notation "InM" => improvementStep_aux_Input

private def improvementStep_aux_accept (i : InM) := StepReply i.H i.b i.c i.y

section

private theorem improvementStep_aux_tagged {I : Type*} {E : Env I} {x y : I → Value} {k : ℕ}
    (h : E.src = fun i ↦ .pair (.pair (.idx k) (x i)) (y i)) :
    Seed.Integral.Runs E.N E.pre E.src improvementStep_aux_tag (fun _ ↦ .bit (decide (k = 0))) := by
  have fit : Seed.Integral.Fits E.N E.pre E.src := ⟨E.words,E.width⟩
  rw [h] at fit ⊢
  have p := fit.first.comp fit.first.out.first
  have z : Seed.Integral.Runs _ _ _ _ (fun _ ↦ .idx 0) :=
    (p.pair p).comp ((p.pair p).out.prim .sub .sub
      (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval]))
  exact (p.pair z).comp ((p.pair z).out.prim .eq .eq (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem improvementStep_aux_compile {I J : Type*} {N W : I → ℕ} {M B : J → ℕ}
    {x out : I → Value} {v z next : J → Value}
    (init : Seed.Integral.Fits N (fun i b ↦ W i ≤ b) (fun i ↦ start (x i)))
    (step : Seed.Integral.Fits M (fun j b ↦ B j ≤ b) (fun j ↦ .pair (improvementStep_aux_saved (v j)) (z j)))
    (first : ∀ {E : Env I}, SP E x → SP E out)
    (resume : ∀ {E : Env J}, SP E v → SP E z → SP E next) :
    ∃ q d e, 1 ≤ e ∧ (∀ i, improvementStep_aux_bench q (N i) (W i) d e (start (x i)) (out i)) ∧
      ∀ j, improvementStep_aux_bench q (M j) (B j) d e (.pair (improvementStep_aux_saved (v j)) (z j)) (next j) := by
  let D : Env I := ⟨fun _ ↦ silent,N,fun i ↦ start (x i),fun i b ↦ W i ≤ b,init.1,init.2⟩
  let F : Env J := ⟨fun _ ↦ silent,M,fun j ↦ .pair (improvementStep_aux_saved (v j)) (z j),fun j b ↦ B j ≤ b,
    step.1,step.2⟩
  have p : Act D (fun i ↦ start (x i)) := Act.arg _ rfl
  have a : Act F (fun j ↦ .pair (improvementStep_aux_saved (v j)) (z j)) := Act.arg _ rfl
  obtain ⟨l,s,hs,hst,hsb⟩ := mapAct p.fst p.snd fun _ h ↦ first h
  obtain ⟨r,t,ht,htt,htb⟩ := mapAct a.fst.snd.fst (a.fst.snd.snd.pair a.snd)
    fun _ h ↦ resume h.fst h.snd
  obtain ⟨s',hs',hst',hsb'⟩ := improvementStep_aux_tagged (E := D) (k := 1)
    (x := fun _ ↦ .rat 1) (y := x) rfl
  obtain ⟨t',ht',htt',htb'⟩ := improvementStep_aux_tagged (E := F) (k := 0)
    (x := fun j ↦ start (v j)) (y := z) rfl
  obtain ⟨d,hd⟩ := Time.bound ((hst'.add hst).add (.const 1))
  obtain ⟨d',hd'⟩ := Time.bound ((htt'.add htt).add (.const 1))
  obtain ⟨e,he⟩ := hsb'.max hsb
  obtain ⟨e',he'⟩ := htb'.max htb
  refine ⟨.branch improvementStep_aux_tag r l,max d d',max e e'+1,Nat.succ_pos _,fun i ↦
    ⟨_,.branchF (hs' i) (hs i),(hd i).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),
      (he i (W i) le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩,
    fun j ↦ ⟨_,.branchT (ht' j) (ht j),
      (hd' j).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)),
      (he' j (B j) le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩⟩

end

/-! ### The unit section of the change cone

Transpose the compact flow system. Delete the two rate slacks by fixing them to
zero. A single additional row can fix any further set of columns to zero, since
all columns are nonnegative. -/

private abbrev improvementStep_aux_cols (i : InM) := (rN i.m).n

private abbrev improvementStep_aux_rows (i : InM) := (cN i.n i.m).n

private abbrev improvementStep_aux_vec (i : InM) := Fin i.m → ℚ

private abbrev improvementStep_aux_mask (i : InM) := Finset (Fin (improvementStep_aux_cols i))

private abbrev improvementStep_aux_pr (i : InM) := Fin (improvementStep_aux_cols i) → ℚ

private abbrev improvementStep_aux_du (i : InM) := Fin (improvementStep_aux_rows i+1) → ℚ

private def improvementStep_aux_emb (i : InM) : Fin i.m ↪ Fin (improvementStep_aux_cols i) :=
  ⟨fun j ↦ (rN i.m).e.symm (.inr (.inl j)),fun _ _ h ↦
    Sum.inl.inj (Sum.inr.inj ((rN i.m).e.symm.injective h))⟩

private def improvementStep_aux_base (i : InM) : improvementStep_aux_mask i := univ.filter fun j ↦ j.val < 2

private def improvementStep_aux_slice (i : InM) : Set (improvementStep_aux_vec i) :=
  {z | (fun e ↦ (z e : ℝ)) ∈ K i.H i.y ∧ ∑ e, z e = 1}

private def improvementStep_aux_cost (i : InM) (z : improvementStep_aux_vec i) := (fun j ↦ (improvementStep_aux_w i j : ℚ)) ⬝ᵥ z

private def improvementStep_aux_supp {i : InM} (z : improvementStep_aux_vec i) := univ.filter fun j ↦ z j ≠ 0

private def improvementStep_aux_M (i : InM) := model (improvementStep_aux_graph i) (improvementStep_aux_w i) true

private def improvementStep_aux_A (i : InM) (F : improvementStep_aux_mask i) : Matrix (Fin (improvementStep_aux_rows i+1)) (Fin (improvementStep_aux_cols i)) ℤ :=
  Matrix.of (Fin.cons (indicator F) ((improvementStep_aux_M i).A.submatrix (rN i.m).e (cN i.n i.m).e)ᵀ)

private def improvementStep_aux_B (i : InM) : Fin (improvementStep_aux_rows i+1) → ℤ :=
  Fin.cons 0 (fun r ↦ (improvementStep_aux_M i).c ((cN i.n i.m).e r))

private def improvementStep_aux_C (i : InM) (initial : Bool) (j : Fin (improvementStep_aux_cols i)) : ℤ :=
  if initial then -(improvementStep_aux_M i).b ((rN i.m).e j) else 0

private def improvementStep_aux_req (i : InM) (F : improvementStep_aux_mask i) (init : Bool) : Value :=
  .pair (.integerMatrix (improvementStep_aux_A i F)) (.pair (.integerVector (improvementStep_aux_B i)) (.integerVector (improvementStep_aux_C i init)))

private def improvementStep_aux_feas (i : InM) (F : improvementStep_aux_mask i) : Set (improvementStep_aux_pr i) :=
  {x | 0 ≤ x ∧ overQ (improvementStep_aux_A i F) *ᵥ x = fun j ↦ (improvementStep_aux_B i j : ℚ)}

private def improvementStep_aux_proj (i : InM) (F : improvementStep_aux_mask i) : Set (improvementStep_aux_vec i) :=
  (fun x ↦ x ∘ improvementStep_aux_emb i) '' improvementStep_aux_feas i F

private def improvementStep_aux_raw (i : InM) (x : improvementStep_aux_pr i) := x ∘ (rN i.m).e.symm

private theorem improvementStep_aux_zeros {k : ℕ} (d x : Fin k → ℚ) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    d ⬝ᵥ x = 0 ↔ ∀ j, 0 < d j → x j = 0 := by
  constructor
  · intro h j hj
    have l : d j * x j ≤ d ⬝ᵥ x :=
      single_le_sum (f := fun k ↦ d k * x k) (fun k _ ↦ mul_nonneg (hd k) (hx k)) (mem_univ _)
    exact le_antisymm (nonpos_of_mul_nonpos_right (l.trans_eq h) hj) (hx j)
  intro h
  refine sum_eq_zero fun j _ ↦ ?_
  rcases (show 0 ≤ d j from hd j).eq_or_lt with z|p
  · rw [← z,zero_mul]
  rw [h j p,mul_zero]

private theorem improvementStep_aux_eqs (i : InM) (F : improvementStep_aux_mask i) (x : improvementStep_aux_pr i) :
    x ∈ improvementStep_aux_feas i F ↔ 0 ≤ x ∧ (∀ j ∈ F, x j = 0) ∧
      ∀ t, (∑ s, ((improvementStep_aux_M i).A s t : ℚ) * improvementStep_aux_raw i x s) = (improvementStep_aux_M i).c t := by
  refine and_congr_right fun hx ↦ ?_
  have mask : (overQ (improvementStep_aux_A i F) *ᵥ x) 0 = (improvementStep_aux_B i 0 : ℚ) ↔ ∀ j ∈ F, x j = 0 := by
    let d := fun j ↦ (indicator F j : ℚ)
    have hd : 0 ≤ d := by intro j; simp [d,indicator]; split <;> simp
    change d ⬝ᵥ x = (↑(0:ℤ) : ℚ) ↔ _
    rw [Int.cast_zero,improvementStep_aux_zeros d x hd hx]
    simp [d,indicator]
    apply forall_congr'
    intro j
    by_cases hj : j ∈ F <;> simp [hj]
  have row (r : Fin (improvementStep_aux_rows i)) : (overQ (improvementStep_aux_A i F) *ᵥ x) r.succ =
      ∑ s, ((improvementStep_aux_M i).A s ((cN i.n i.m).e r) : ℚ) * improvementStep_aux_raw i x s := by
    rw [← Equiv.sum_comp (rN i.m).e]
    simp [mulVec,dotProduct,overQ,improvementStep_aux_A,improvementStep_aux_raw]
    refine sum_congr rfl fun j _ ↦ ?_
    erw [Fin.cons_succ]
    rfl
  constructor
  · intro h
    refine ⟨mask.mp (congrFun h 0),fun t ↦ ?_⟩
    obtain ⟨r,rfl⟩ := (cN i.n i.m).e.surjective t
    rw [← row,h]
    simp [improvementStep_aux_B]
  rintro ⟨hf,he⟩
  funext r
  cases r using Fin.cases with
  | zero => exact mask.mpr hf
  | succ r => simp only [row,he,improvementStep_aux_B,Fin.cons_succ]

private theorem improvementStep_aux_objective (i : InM) (a : Bool) (x : improvementStep_aux_pr i) :
    (fun j ↦ (improvementStep_aux_C i a j : ℚ)) ⬝ᵥ x = -(if a then improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i) else 0) := by
  cases a
  · simp [improvementStep_aux_C,dotProduct]
  rw [dotProduct,← Equiv.sum_comp (rN i.m).e.symm]
  simp [improvementStep_aux_C,improvementStep_aux_M,model,Fintype.sum_sum_type,improvementStep_aux_cost,dotProduct,improvementStep_aux_emb,← sum_neg_distrib]
  rfl

private theorem improvementStep_aux_fromLP (i : InM) {x : improvementStep_aux_pr i} (hx : x ∈ improvementStep_aux_feas i (improvementStep_aux_base i)) :
    x ∘ improvementStep_aux_emb i ∈ improvementStep_aux_slice i := by
  obtain ⟨nn,z,eq⟩ := (improvementStep_aux_eqs i _ x).mp hx
  let y := improvementStep_aux_raw i x
  have pos : 0 ≤ y := fun _ ↦ nn _
  have a (b : Bool) : y (.inl b) = 0 := z _ (mem_filter.mpr ⟨mem_univ _,(Numbering.binary.e.symm b).isLt⟩)
  have mass := eq (.inl 0)
  change (∑ s, ((improvementStep_aux_M i).A s _ : ℚ) * y s) = _ at mass
  simp [improvementStep_aux_M,model,Fintype.sum_sum_type,entry,a] at mass
  refine ⟨?_,mass⟩
  let D := ∏ t, (y t).den
  have hd : 0 < D := prod_pos fun _ _ ↦ Rat.den_pos _
  choose u hu using fun t ↦ show (y t).den ∣ D from dvd_prod_of_mem _ (mem_univ t)
  let Y := fun t ↦ (u t : ℤ) * (y t).num
  have hy (t) : (Y t : ℚ) = D * y t := by
    unfold Y
    rw [hu t]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  let Z : FiniteLP.Witness _ (Col (Fin i.n) (Fin i.m)) := ⟨1,D,0,Y⟩
  have cert : (model (improvementStep_aux_graph i) 0 true).Cert Z := by
    have h0 : (model (improvementStep_aux_graph i) 0 true).b = 0 := by
      funext s; rcases s with _|_|_ <;> rfl
    refine ⟨Nat.one_pos,hd,?_,?_,?_,?_⟩
    · simp [Z,h0]
    · intro s
      change 0 ≤ Y s
      apply (Int.cast_le (R := ℚ)).mp
      rw [hy,Int.cast_zero]
      exact mul_nonneg (by positivity) (pos s)
    · funext t
      change (∑ s, (improvementStep_aux_M i).A s t * Y s) = (D : ℤ) * (improvementStep_aux_M i).c t
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp_rw [hy,mul_left_comm (↑((improvementStep_aux_M i).A _ t) : ℚ) (D : ℚ)]
      rw [← mul_sum,← eq]
    · simp [Z,h0]
  have valid := usage_ok cert
  have k : 0 < (D : ℝ) := by exact_mod_cast hd
  have val (j : Fin i.m) : ((usage Z.y j : ℤ) : ℝ) = D * (x (improvementStep_aux_emb i j) : ℝ) := by
    exact_mod_cast hy (.inr (.inl j))
  have bal := valid.flow
  rw [improvementStep_aux_graph,coneOfChanges_aux_flux] at bal
  refine ⟨fun j ↦ by simpa using (Rat.cast_nonneg (K := ℝ)).mpr (nn (improvementStep_aux_emb i j)),?_,?_⟩
  · funext v
    have h := congrArg (Int.cast (R := ℝ)) (congrFun bal v)
    simp only [mulVec,dotProduct,Int.cast_sum,Int.cast_mul,val,Pi.zero_apply,Int.cast_zero,
      mul_left_comm (↑(changedIncidence i.H i.y v _) : ℝ) (D : ℝ),← mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left k.ne'
  intro X e he
  have h := valid.cut X e (mem_filter.mp he).2
  rw [improvementStep_aux_graph,coneOfChanges_aux_load] at h
  have p := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_sum,val,← mul_sum,mul_left_comm (2:ℝ) (D:ℝ)] at p
  exact sub_nonneg.mpr ((mul_le_mul_iff_right₀ k).mp p)

private theorem improvementStep_aux_axisFlow (i : InM) {z : Fin i.m → ℝ} (h : z ∈ K i.H i.y) (e : Fin i.m) :
    ∃ t : Fin i.m → ℝ, (∀ j, |t j| ≤ z j) ∧ t e = -z e ∧
      ∀ v, (∑ j, (axis (improvementStep_aux_graph i j) v : ℝ) * t j) = 0 := by
  let H : SignedGraph (Fin i.n) (Fin i.m) :=
    ⟨fun j ↦ low (improvementStep_aux_graph i j),fun j ↦ high (improvementStep_aux_graph i j),1,1⟩
  have same (X) : cut H X = cut i.H X := by
    ext j
    simp only [SignedFlows.cut,mem_filter,mem_univ,true_and]
    exact (cross_axis X (improvementStep_aux_graph i j)).symm
  obtain ⟨t,bd,d,eq⟩ := ternaryExtendedFormulation_aux_flow H z h.1 e
    (fun X he ↦ by rw [same] at he ⊢; exact sub_nonneg.mp (h.2.2 X e he))
  refine ⟨t,bd,d,fun v ↦ ?_⟩
  have hv := congrFun eq v
  change (∑ j, t j • ternaryExtendedFormulation_aux_dir H j) v = 0 at hv
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
  rw [← hv]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  simp [axis,u,ternaryExtendedFormulation_aux_dir,H,eq_comm]

private def improvementStep_aux_parts {m : ℕ} (z : Fin m → ℝ) (t : Fin m → Fin m → ℝ) :
    Cone.Tariff.Row (Fin m) → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim z fun (e,j,b) ↦
    if e = j then (if b then z j else 0)
    else if b then (z j + t e j)/2 else (z j - t e j)/2)

set_option maxHeartbeats 700000 in
private theorem improvementStep_aux_realLift (i : InM) {z : improvementStep_aux_vec i} (h : z ∈ improvementStep_aux_slice i) :
    ∃ y : Cone.Tariff.Row (Fin i.m) → ℝ, 0 ≤ y ∧ (∀ b, y (.inl b) = 0) ∧
      (∀ j, y (.inr (.inl j)) = z j) ∧
      ∀ r, (∑ s, ((improvementStep_aux_M i).A s r : ℝ) * y s) = (improvementStep_aux_M i).c r := by
  let w := fun j ↦ (z j : ℝ)
  have hw : w ∈ K i.H i.y := h.1
  choose t ht diag div using improvementStep_aux_axisFlow i hw
  let y := improvementStep_aux_parts w t
  refine ⟨y,?_,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  · rintro (b|j|⟨e,j,b⟩)
    · exact le_rfl
    · exact hw.1 _
    have l := abs_le.mp (ht e j)
    have q : 0 ≤ w j := hw.1 _
    simp only [y,improvementStep_aux_parts,Sum.elim_inr,Pi.zero_apply]
    split_ifs <;> linarith
  have main (j v) : Values (improvementStep_aux_graph i) j v = changedIncidence i.H i.y v j := by
    have hv := congrFun (coneOfChanges_aux_flux i.H i.loopless i.y (Pi.single j 1)) v
    simpa [Cone.flux,Finset.sum_apply,Pi.single_apply,mulVec,dotProduct,ite_smul,ite_apply,improvementStep_aux_graph] using hv
  rintro (k|v|⟨e,v⟩|⟨e,j⟩)
  · have mass : ∑ j, w j = 1 := by unfold w; exact_mod_cast h.2
    simpa [improvementStep_aux_M,model,entry,Fintype.sum_sum_type,y,improvementStep_aux_parts] using mass
  · have bal := congrFun hw.2.1 v
    simpa [improvementStep_aux_M,model,entry,Fintype.sum_sum_type,y,improvementStep_aux_parts,main,mulVec,dotProduct] using bal
  · simp only [improvementStep_aux_M,model,Matrix.of_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,entry,Sum.elim_inr,Sum.elim_inl,Int.cast_zero,zero_mul,
      sum_const_zero,zero_add]
    rw [Finset.sum_comm]
    rw [← div e v]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_eq_single e]
    · by_cases h : e = j
      · subst j
        simp [y,improvementStep_aux_parts,u,Cone.Tariff.slope,diag]
      simp [y,improvementStep_aux_parts,u,Cone.Tariff.slope,sgn,h]
      ring
    · intro k _ ne
      simp [u,ne]
    simp
  · simp only [improvementStep_aux_M,model,Matrix.of_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,entry,Sum.elim_inr,Int.cast_zero,zero_mul,
      sum_const_zero,zero_add]
    simp [u,ite_mul,y,improvementStep_aux_parts,Cone.Tariff.factor,Prod.mk.injEq,ite_and]
    rw [sum_eq_single e]
    · rw [sum_eq_single j]
      · simp only [ite_true]
        by_cases he : e = j <;> simp [he]
        ring
      · intro a _ ha; simp [ha]
      simp
    · intro a _ ha; simp [ha]
    simp

private theorem improvementStep_aux_rationalLift (i : InM) {z : improvementStep_aux_vec i} (h : z ∈ improvementStep_aux_slice i) :
    z ∈ improvementStep_aux_proj i (improvementStep_aux_base i) := by
  obtain ⟨y,nn,sl,pr,eq⟩ := improvementStep_aux_realLift i h
  obtain ⟨T,hT⟩ := coneOfChanges_aux_approx
  have hn : ∀ᶠ k in atTop, ∀ s, 0 ≤ T k (y s) := by
    refine eventually_all.mpr fun s ↦ ?_
    rcases (show 0 ≤ y s from nn s).eq_or_lt with l|l
    · simp [← l]
    simpa using (hT _).eventually_const_le l
  have h1 : ∀ᶠ k in atTop, 0 < T k 1 := by
    simpa using (hT 1).eventually_const_lt zero_lt_one
  obtain ⟨k,nk,pk⟩ := (hn.and h1).exists
  have fix (q : ℚ) : T k q = q * T k 1 := by simpa [Rat.smul_def] using (T k).map_smul q (1:ℝ)
  have mul (a : ℤ) (x : ℝ) : T k (a * x) = a * T k x := by simpa using map_zsmul (T k) a x
  let x := fun j ↦ T k (y ((rN i.m).e j)) / T k 1
  refine ⟨x,(improvementStep_aux_eqs i _ _).mpr ⟨fun j ↦ div_nonneg (nk _) pk.le,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨s,rfl⟩ := (rN i.m).e.symm.surjective j
    have b := (mem_filter.mp hj).2
    rcases s with b'|s
    · simp [x,sl]
    change 2 + _ < 2 at b
    omega
  · intro r
    have e := congrArg (T k) (eq r)
    rw [map_sum] at e
    simp_rw [mul] at e
    simp only [improvementStep_aux_raw,Function.comp_apply,x,Equiv.apply_symm_apply,← mul_div_assoc,
      ← sum_div,e]
    rw [← Rat.cast_intCast (α := ℝ),fix,mul_div_cancel_right₀ _ pk.ne']
  funext j
  change T k (y ((rN i.m).e ((rN i.m).e.symm (.inr (.inl j))))) / T k 1 = z j
  rw [Equiv.apply_symm_apply,pr,fix,mul_div_cancel_right₀ _ pk.ne']

private theorem improvementStep_aux_projection (i : InM) : improvementStep_aux_proj i (improvementStep_aux_base i) = improvementStep_aux_slice i := by
  refine Set.Subset.antisymm ?_ (fun _ ↦ improvementStep_aux_rationalLift i)
  rintro _ ⟨x,hx,rfl⟩
  exact improvementStep_aux_fromLP i hx

private theorem improvementStep_aux_restrict (i : InM) (F D : improvementStep_aux_mask i) (x : improvementStep_aux_pr i) :
    x ∈ improvementStep_aux_feas i (F ∪ D) ↔ x ∈ improvementStep_aux_feas i F ∧ ∀ j ∈ D, x j = 0 := by
  simp only [improvementStep_aux_eqs,Finset.forall_mem_union]
  tauto

private theorem improvementStep_aux_pin (i : InM) (F : improvementStep_aux_mask i) (j : Fin i.m) :
    improvementStep_aux_proj i (insert (improvementStep_aux_emb i j) F) = {z ∈ improvementStep_aux_proj i F | z j = 0} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,hf,e⟩ := (improvementStep_aux_eqs i _ _).mp hx
    exact ⟨⟨x,(improvementStep_aux_eqs i _ _).mpr ⟨h,fun _ b ↦ hf _ (mem_insert_of_mem b),e⟩,rfl⟩,hf _ (mem_insert_self ..)⟩
  rintro ⟨⟨x,hx,rfl⟩,hz⟩
  obtain ⟨h,hf,e⟩ := (improvementStep_aux_eqs i _ _).mp hx
  refine ⟨x,(improvementStep_aux_eqs i _ _).mpr ⟨h,?_,e⟩,rfl⟩
  intro k hk
  rcases mem_insert.mp hk with rfl|hk
  · exact hz
  exact hf _ hk

private def improvementStep_aux_price (i : InM) (a : Bool) := fun j ↦ (improvementStep_aux_C i a j : ℚ)

private def improvementStep_aux_rhs (i : InM) := fun r ↦ (improvementStep_aux_B i r : ℚ)

private def improvementStep_aux_dual (i : InM) (F : improvementStep_aux_mask i) (p : improvementStep_aux_du i) := (overQ (improvementStep_aux_A i F))ᵀ *ᵥ p

private def improvementStep_aux_best (i : InM) (F : improvementStep_aux_mask i) (a : Bool) (x : improvementStep_aux_pr i) (p : improvementStep_aux_du i) :=
  x ∈ improvementStep_aux_feas i F ∧ improvementStep_aux_price i a ≤ improvementStep_aux_dual i F p ∧ improvementStep_aux_price i a ⬝ᵥ x = improvementStep_aux_rhs i ⬝ᵥ p

private theorem improvementStep_aux_tern (i : InM) (F : improvementStep_aux_mask i) (r j) :
    improvementStep_aux_A i F r j ∈ ({0,1,-1} : Set ℤ) := by
  cases r using Fin.cases with
  | zero => change indicator F j ∈ _; by_cases h : j ∈ F <;> simp [indicator,h]
  | succ r =>
    unfold improvementStep_aux_A
    erw [Matrix.of_apply,Fin.cons_succ]
    have h := Nat.size_le.mp (improvementStep_aux_ternary (improvementStep_aux_graph i) (improvementStep_aux_w i)
      ((rN i.m).e j) ((cN i.n i.m).e r))
    change (improvementStep_aux_M i).A _ _ ∈ _
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    unfold improvementStep_aux_M
    omega

private theorem improvementStep_aux_single (B : Matrix (Fin n) (Fin m) ℤ) (r : Fin n) (d : ℚ) (j : Fin m) :
    ((overQ B)ᵀ *ᵥ Pi.single r d) j = (B r j : ℚ) * d := by
  simp [mulVec,dotProduct,Pi.single_apply,mul_ite,overQ]

private theorem improvementStep_aux_rate (i : InM) (a : Bool) (s : Cone.Tariff.Row (Fin i.m)) (d : ℚ)
    (h : ((if a then -(improvementStep_aux_M i).b s else 0 : ℤ) : ℚ) ≤ d) :
    ((if a then -(improvementStep_aux_M i).b s else 0 : ℤ) : ℚ) ≤ ((improvementStep_aux_M i).A s (.inl 0) : ℚ) * d := by
  rcases s with b|u|⟨u,v,b⟩
  · simpa [improvementStep_aux_M,model,entry,cap] using h
  · simpa [improvementStep_aux_M,model,entry] using h
  simp [improvementStep_aux_M,model,entry]

private theorem improvementStep_aux_at (i : InM) (F : improvementStep_aux_mask i) (r : Fin (improvementStep_aux_rows i)) (j) :
    improvementStep_aux_A i F r.succ j = (improvementStep_aux_M i).A ((rN i.m).e j) ((cN i.n i.m).e r) := by
  unfold improvementStep_aux_A
  erw [Matrix.of_apply,Fin.cons_succ]
  rfl

private theorem improvementStep_aux_dualBound (i : InM) (F : improvementStep_aux_mask i) (a : Bool) :
    ∃ p, improvementStep_aux_price i a ≤ improvementStep_aux_dual i F p := by
  let d := ∑ j, |improvementStep_aux_price i a j|
  have nn : 0 ≤ d := sum_nonneg fun _ _ ↦ abs_nonneg _
  let t := (cN i.n i.m).e.symm (.inl 0)
  refine ⟨Pi.single t.succ d,fun j ↦ ?_⟩
  have le := (le_abs_self (improvementStep_aux_price i a j)).trans
    (single_le_sum (f := fun j ↦ |improvementStep_aux_price i a j|) (fun j _ ↦ abs_nonneg _) (mem_univ j))
  rw [improvementStep_aux_dual,improvementStep_aux_single,improvementStep_aux_at,show (cN i.n i.m).e t = .inl 0 from Equiv.apply_symm_apply ..]
  exact improvementStep_aux_rate i a ((rN i.m).e j) d le

private theorem improvementStep_aux_weak (i : InM) {F : improvementStep_aux_mask i} {a : Bool} {x : improvementStep_aux_pr i} {p : improvementStep_aux_du i}
    (hx : x ∈ improvementStep_aux_feas i F) (hp : improvementStep_aux_price i a ≤ improvementStep_aux_dual i F p) :
    improvementStep_aux_price i a ⬝ᵥ x ≤ improvementStep_aux_rhs i ⬝ᵥ p := by
  refine (dotProduct_le_dotProduct_of_nonneg_right hp hx.1).trans_eq ?_
  rw [improvementStep_aux_dual,mulVec_transpose,← dotProduct_mulVec,hx.2,dotProduct_comm]
  rfl

private def improvementStep_aux_stepDual (i : InM) (F : improvementStep_aux_mask i) :=
  -(improvementStep_aux_A i F)ᵀ

private theorem improvementStep_aux_stepDualSmall (i : InM) (F : improvementStep_aux_mask i) (j r) :
    ((improvementStep_aux_stepDual i F) j r).natAbs.size ≤ 1 := by
  change (-improvementStep_aux_A i F r j).natAbs.size ≤ 1
  rcases improvementStep_aux_tern i F r j with e|e|e <;>
    rw [show improvementStep_aux_A i F r j = _ from e] <;> decide

/-- The inequality dual is feasible even if the pin test fails. Its unbounded
branch certifies infeasibility of the equality system. Otherwise interchange
the two solutions and discard the vertex certificate. -/
private theorem improvementStep_aux_stepDualStatus (i : InM) (F : improvementStep_aux_mask i) (a : Bool)
    {out : Value} (ans : LPReply (improvementStep_aux_stepDual i F) (Gain.PriceLP.rhs (-improvementStep_aux_C i a)).val
      (Gain.PriceLP.rhs (-improvementStep_aux_B i)).val out) :
    ∃ (tag : Bool) (payload : Value),
      out = .pair (.pair (.bit true) (.bit tag)) payload ∧
      (tag = true → ∃ (p : IP.Fractions (improvementStep_aux_rows i + 1))
        (x : IP.Fractions (improvementStep_aux_cols i)),
        payload = .pair (.fractions p) (.fractions x) ∧
          improvementStep_aux_best i F a x.val p.val) ∧
      (tag ≠ true → ¬ ∃ x, x ∈ improvementStep_aux_feas i F) := by
  let A := improvementStep_aux_A i F
  let U := improvementStep_aux_stepDual i F
  have mat : overQ U = -(overQ A)ᵀ := by ext; simp [U,improvementStep_aux_stepDual,A,overQ]
  have b : (Gain.PriceLP.rhs (-improvementStep_aux_C i a)).val = -improvementStep_aux_price i a := by
    rw [Gain.PriceLP.rhs_val]
    funext j; simp [Polyhedra.intVec,improvementStep_aux_price]
  have c : (Gain.PriceLP.rhs (-improvementStep_aux_B i)).val = -improvementStep_aux_rhs i := by
    rw [Gain.PriceLP.rhs_val]
    funext r; simp [Polyhedra.intVec,improvementStep_aux_rhs]
  rw [b,c] at ans
  rcases ans with ⟨_,_,hf⟩|⟨_,d,ho,_,hd,hpos⟩|⟨p,y,ho,hp,hy,he,eq,_⟩
  · obtain ⟨p,hp⟩ := improvementStep_aux_dualBound i F a
    apply (noPoint hf ⟨p,?_⟩).elim
    rw [mat,neg_mulVec,neg_le_neg_iff]
    exact hp
  · refine ⟨false,_,ho,by simp,?_⟩
    rintro _ ⟨x,hx⟩
    rw [mat,neg_mulVec,neg_nonpos] at hd
    have l := dotProduct_le_dotProduct_of_nonneg_right hd hx.1
    rw [zero_dotProduct] at l
    rw [mulVec_transpose,← dotProduct_mulVec,show overQ A *ᵥ x = improvementStep_aux_rhs i from hx.2,
      dotProduct_comm] at l
    rw [neg_dotProduct] at hpos
    exact (hpos.not_ge (neg_nonpos.mpr l)).elim
  rw [mat,neg_mulVec,neg_le_neg_iff] at hp
  rw [mat,transpose_neg,transpose_transpose,neg_mulVec,neg_inj] at he
  rw [neg_dotProduct,neg_dotProduct,neg_inj] at eq
  exact ⟨true,_,ho,fun _ ↦ ⟨p,y,rfl,⟨hy,he⟩,hp,eq.symm⟩,by simp⟩

/-- Apply Lemma 2.1 of Paper II to the inequality dual. -/
private theorem improvementStep_aux_pair (i : InM) (F : improvementStep_aux_mask i) (a : Bool) (x : improvementStep_aux_pr i) (hx : x ∈ improvementStep_aux_feas i F) :
    ∃ y p, improvementStep_aux_best i F a y p := by
  obtain ⟨_,_,_,run⟩ := linearProgramming
  obtain ⟨_,_,_,_,_,_,ans⟩ := run _ _ 1 (improvementStep_aux_stepDual i F) (Gain.PriceLP.rhs (-improvementStep_aux_C i a))
    (Gain.PriceLP.rhs (-improvementStep_aux_B i)) (improvementStep_aux_stepDualSmall i F)
  obtain ⟨tag,_,_,yes,no⟩ := improvementStep_aux_stepDualStatus i F a ans
  obtain ⟨p,y,_,h⟩ := yes (Classical.byContradiction fun h ↦ no h ⟨x,hx⟩)
  exact ⟨y.val,p.val,h⟩

private def improvementStep_aux_reduce (i : InM) (p : improvementStep_aux_du i) : improvementStep_aux_mask i :=
  univ.filter fun j ↦ improvementStep_aux_price i true j < improvementStep_aux_dual i (improvementStep_aux_base i) p j

private theorem improvementStep_aux_face (i : InM) {x : improvementStep_aux_pr i} {p : improvementStep_aux_du i}
    (h : improvementStep_aux_best i (improvementStep_aux_base i) true x p) :
    let v := improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i)
    (∀ z ∈ improvementStep_aux_slice i, v ≤ improvementStep_aux_cost i z) ∧
    improvementStep_aux_proj i (improvementStep_aux_base i ∪ improvementStep_aux_reduce i p) = {z ∈ improvementStep_aux_slice i | improvementStep_aux_cost i z = v} := by
  have val := h.2.2
  unfold improvementStep_aux_price at val
  rw [improvementStep_aux_objective,ite_eq_left rfl] at val
  constructor
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := improvementStep_aux_rationalLift i hz
    have t := improvementStep_aux_weak i hy h.2.1
    unfold improvementStep_aux_price at t
    rw [improvementStep_aux_objective,ite_eq_left rfl,← val,neg_le_neg_iff] at t
    exact t
  have iff (y : improvementStep_aux_pr i) (hy : y ∈ improvementStep_aux_feas i (improvementStep_aux_base i)) :
      (∀ j ∈ improvementStep_aux_reduce i p, y j = 0) ↔ improvementStep_aux_cost i (y ∘ improvementStep_aux_emb i) = improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i) := by
    have eq := improvementStep_aux_zeros _ y (sub_nonneg.mpr h.2.1) hy.1
    rw [sub_dotProduct,improvementStep_aux_dual,mulVec_transpose,← dotProduct_mulVec,
      show overQ (improvementStep_aux_A i (improvementStep_aux_base i)) *ᵥ y = improvementStep_aux_rhs i from hy.2,dotProduct_comm p,← val] at eq
    unfold improvementStep_aux_price at eq
    rw [improvementStep_aux_objective,ite_eq_left rfl] at eq
    simp only [sub_eq_zero,neg_inj,Pi.sub_apply,sub_pos] at eq
    simpa only [improvementStep_aux_reduce,mem_filter,mem_univ,true_and,improvementStep_aux_dual,improvementStep_aux_price,eq_comm,mulVec_transpose] using eq.symm
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,b⟩ := (improvementStep_aux_restrict ..).mp hy
    exact ⟨improvementStep_aux_fromLP i a,(iff y a).mp b⟩
  rintro ⟨hz,e⟩
  obtain ⟨y,hy,rfl⟩ := improvementStep_aux_rationalLift i hz
  exact ⟨y,(improvementStep_aux_restrict ..).mpr ⟨hy,(iff y hy).mpr e⟩,rfl⟩

private theorem improvementStep_aux_width (i : InM) (F : improvementStep_aux_mask i) (a : Bool) :
    (improvementStep_aux_req i F a).width ≤ (improvementStep_aux_src i).width := by
  have one : 3 ≤ (improvementStep_aux_src i).width :=
    le_trans (show 3 ≤ (Value.rat 1).width by decide) ((le_max_right ..).trans (le_max_left ..))
  have small {v : ℤ} (hv : v ∈ ({0,1,-1} : Set ℤ)) : (Value.rat v).width ≤ (improvementStep_aux_src i).width := by
    refine le_trans ?_ one
    rcases hv with e|e|e <;> rw [show v = _ from e] <;> decide
  refine max_le (Finset.sup_le fun r _ ↦ Finset.sup_le fun j _ ↦ small (improvementStep_aux_tern i F r j))
    (max_le (Finset.sup_le fun r _ ↦ small ?_) (Finset.sup_le fun j _ ↦ ?_))
  · cases r using Fin.cases with
    | zero => change (0 : ℤ) ∈ _; simp
    | succ r =>
      simp only [improvementStep_aux_B,Fin.cons_succ,improvementStep_aux_M,model]
      rcases (cN i.n i.m).e r with _|_|_|_ <;> simp
  · have hc (j : Fin i.m) : (Value.rat (i.c j)).width ≤ (improvementStep_aux_src i).width := by
      refine le_trans ?_ (le_max_right ..)
      refine le_trans ?_ (le_max_right ..)
      refine le_trans ?_ (le_max_right ..)
      refine le_trans ?_ (le_max_left ..)
      exact Finset.le_sup (f := fun j ↦ (Value.rat (i.c j)).width) (mem_univ j)
    change (Value.rat (improvementStep_aux_C i a j)).width ≤ _
    cases a
    · exact small (by simp [improvementStep_aux_C])
    unfold improvementStep_aux_C improvementStep_aux_M model
    rcases (rN i.m).e j with b|u|v
    · exact small (by simp)
    · by_cases h : i.y u = 1 <;>
        simpa [improvementStep_aux_w,changedCost,h,Value.width,RationalTape.ratSize] using hc u
    exact small (by simp)

private def improvementStep_aux_solveLP (i : InM) (e : ℕ) :=
  linearProgram ((improvementStep_aux_size i + (improvementStep_aux_src i).width + 2)^e)

private theorem improvementStep_aux_live (i : InM) (F : improvementStep_aux_mask i) (a : Bool) {e : ℕ} (he : 1 ≤ e) :
    ∃ t z, improvementStep_aux_solveLP i e (improvementStep_aux_req i F a) t z := by
  have b := (improvementStep_aux_width i F a).trans (le_trans
    (by omega : (improvementStep_aux_src i).width ≤ improvementStep_aux_size i + (improvementStep_aux_src i).width + 2) (Nat.le_self_pow (by omega : e ≠ 0) _))
  by_cases h : ∃ x, x ∈ improvementStep_aux_feas i F
  · obtain ⟨x,hx⟩ := h
    obtain ⟨y,p,hy⟩ := improvementStep_aux_pair i F a x hx
    exact ⟨_,_,b,rfl,_,_,improvementStep_aux_A i F,improvementStep_aux_B i,improvementStep_aux_C i a,improvementStep_aux_tern i F,rfl,.inr (.inr ⟨y,p,rfl,hy⟩)⟩
  exact ⟨_,_,b,rfl,_,_,improvementStep_aux_A i F,improvementStep_aux_B i,improvementStep_aux_C i a,improvementStep_aux_tern i F,rfl,.inl ⟨rfl,h⟩⟩

private theorem improvementStep_aux_vecInj {u v : Fin n → ℤ}
    (h : Value.integerVector u = .integerVector v) : u = v :=
  funext fun j ↦ Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun (eq_of_heq (Value.vec.inj h).2) j))

private def improvementStep_aux_no := Value.pair (.bit false) (.bit false)

private def improvementStep_aux_yes (i : InM) (x : improvementStep_aux_pr i) (p : improvementStep_aux_du i) :=
  Value.pair (.bit true) (.pair (.rats x) (.rats p))

private theorem improvementStep_aux_unpack (i : InM) (F : improvementStep_aux_mask i) (a : Bool) {e t z}
    (h : improvementStep_aux_solveLP i e (improvementStep_aux_req i F a) t z) :
    t = .answer (improvementStep_aux_req i F a) z ∧
      ((z = improvementStep_aux_no ∧ ¬ ∃ x, x ∈ improvementStep_aux_feas i F) ∨
        ∃ x p, z = improvementStep_aux_yes i x p ∧ improvementStep_aux_best i F a x p) := by
  obtain ⟨_,ht,r,k,A,b,c,_,eq,ans⟩ := h
  obtain ⟨ha,hbc⟩ := Value.pair.inj eq
  obtain ⟨hb,hc⟩ := Value.pair.inj hbc
  obtain rfl := (Value.vec.inj hb).1
  obtain rfl := (Value.vec.inj hc).1
  have : improvementStep_aux_A i F = A := funext fun j ↦ improvementStep_aux_vecInj (congrFun (eq_of_heq (Value.vec.inj ha).2) j)
  subst A
  obtain rfl := improvementStep_aux_vecInj hb
  obtain rfl := improvementStep_aux_vecInj hc
  refine ⟨ht,?_⟩
  rcases ans with h|⟨_,unb⟩|h
  · exact .inl h
  · obtain ⟨p,hp⟩ := improvementStep_aux_dualBound i F a
    obtain ⟨x,hx,lt⟩ := unb (improvementStep_aux_rhs i ⬝ᵥ p)
    exact (lt.not_ge (improvementStep_aux_weak i hx hp)).elim
  exact .inr h

/-! ### Passing from an optimal support to a binary change -/

private def improvementStep_aux_unit (i : InM) (u : Fin i.m → ℤ) : improvementStep_aux_vec i :=
  fun j ↦ (u j : ℚ) / (gain u : ℚ)

private theorem improvementStep_aux_normalize (i : InM) {u} (h : Change i.H i.y u) (hu : u ≠ 0) :
    0 < (gain u : ℚ) ∧ improvementStep_aux_unit i u ∈ improvementStep_aux_slice i ∧
    improvementStep_aux_cost i (improvementStep_aux_unit i u) = ((improvementStep_aux_w i ⬝ᵥ u : ℤ) : ℚ) / (gain u : ℚ) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  have pos := mass_pos h.1 ((h.1 j).resolve_left hj)
  have k : 0 < (gain u : ℚ) := by exact_mod_cast pos
  refine ⟨k,⟨?_,?_⟩,?_⟩
  · obtain ⟨_,a,ha⟩ := (improvementStep_aux_lift i.H i.loopless i.b i.y i.valid u).mp h
    obtain ⟨_,ext⟩ := ternaryExtendedFormulation
    have mem : (fun j ↦ (u j : ℝ)) ∈ K i.H i.y := by
      rw [← (ext i.H i.loopless i.b i.y i.valid).1]
      exact ⟨(_,a),ha,rfl⟩
    have p : 0 < (gain u : ℝ) := by exact_mod_cast pos
    rw [coneOfChanges i.H i.loopless i.b i.y i.valid] at mem ⊢
    have h := PointedCone.smul_mem _ (inv_pos.mpr p).le mem
    simpa [improvementStep_aux_unit,div_eq_inv_mul,Pi.smul_def] using h
  · simp only [improvementStep_aux_unit,← Finset.sum_div]
    rw [← Int.cast_sum]
    exact div_self k.ne'
  simp [improvementStep_aux_cost,improvementStep_aux_unit,dotProduct,← mul_div_assoc,← Finset.sum_div]

private theorem improvementStep_aux_optimal (i : InM) (h : ∀ z ∈ improvementStep_aux_slice i, 0 ≤ improvementStep_aux_cost i z) :
    improvementStep_aux_accept i (.bit true) := by
  refine .inl ⟨rfl,i.valid,fun u hu ↦ ?_⟩
  let x := Cone.Moves.toggle i.y u
  have back : Cone.Moves.toggle i.y x = u := Cone.Moves.toggle_twice _ _
  have hx : Change i.H i.y x := by
    refine ⟨Cone.Moves.toggle_bits _ _ hu.1,?_⟩
    have e := numberOfImprovements_aux_flip i.H i.y x i.valid.1
    rw [back,hu.2,i.valid.2] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have eq := numberOfImprovements_aux_cost i.c i.y x i.valid.1
  rw [back] at eq
  rw [eq]
  apply le_add_of_nonneg_right
  by_cases zero : x = 0
  · simp [zero]
  obtain ⟨k,mem,c⟩ := improvementStep_aux_normalize i hx zero
  have t := h _ mem
  rw [c] at t
  exact_mod_cast ((zero_mul _).symm.trans_le ((le_div_iff₀ k).mp t) : (0 : ℚ) ≤ (improvementStep_aux_w i ⬝ᵥ x : ℤ))

private theorem improvementStep_aux_atom (i : InM) (v : ℚ) (lo : ∀ z ∈ improvementStep_aux_slice i, v ≤ improvementStep_aux_cost i z)
    (z : improvementStep_aux_vec i) (mem : z ∈ improvementStep_aux_slice i) (eq : improvementStep_aux_cost i z = v) :
    ∃ u, Change i.H i.y u ∧ u ≠ 0 ∧ improvementStep_aux_cost i (improvementStep_aux_unit i u) = v ∧
      ∀ j, z j = 0 → u j = 0 := by
  let d := fun j ↦ (improvementStep_aux_w i j : ℝ) - v
  have gen (u : Fin i.m → ℤ) (hu : Change i.H i.y u) (ne : u ≠ 0) :
      0 ≤ d ⬝ᵥ (fun j ↦ (u j : ℝ)) ∧
      (d ⬝ᵥ (fun j ↦ (u j : ℝ)) = 0 → improvementStep_aux_cost i (improvementStep_aux_unit i u) = v) := by
    obtain ⟨p,m,c⟩ := improvementStep_aux_normalize i hu ne
    have b := lo _ m
    rw [c,le_div_iff₀ p] at b
    have id : d ⬝ᵥ (fun j ↦ (u j : ℝ)) =
        ((((improvementStep_aux_w i ⬝ᵥ u : ℤ) : ℚ) - v * gain u : ℚ) : ℝ) := by
      simp [d,dotProduct,sub_mul,sum_sub_distrib,gain,mul_sum]
    rw [id,c,div_eq_iff p.ne',Rat.cast_nonneg,Rat.cast_eq_zero,sub_eq_zero]
    exact ⟨sub_nonneg.mpr b,fun t ↦ t⟩
  have whole (x : Fin i.m → ℝ) (hx : x ∈ K i.H i.y) :
      0 ≤ x ∧ 0 ≤ d ⬝ᵥ x ∧ (d ⬝ᵥ x = 0 → x ≠ 0 →
        ∃ u, Change i.H i.y u ∧ u ≠ 0 ∧ improvementStep_aux_cost i (improvementStep_aux_unit i u) = v ∧
          ∀ j, x j = 0 → u j = 0) := by
    rw [coneOfChanges i.H i.loopless i.b i.y i.valid] at hx
    change x ∈ PointedCone.hull ℝ {x : Fin i.m → ℝ |
      ∃ u, Change i.H i.y u ∧ x = fun j ↦ (u j : ℝ)} at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨u,hu,rfl⟩ := h
      by_cases ne : u = 0
      · simp [ne,Pi.zero_def,dotProduct]
      have h := gen u hu ne
      exact ⟨(coneOfChanges_aux_valid i.H i.loopless _ _ hu).1,h.1,
        fun e _ ↦ ⟨u,hu,ne,h.2 e,fun _ b ↦ Int.cast_eq_zero.mp b⟩⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [dotProduct_add]
      refine ⟨add_nonneg a.1 b.1,add_nonneg a.2.1 b.2.1,fun e ne ↦ ?_⟩
      by_cases h : x = 0
      · subst x
        rw [dotProduct_zero,zero_add] at e
        rw [zero_add] at ne ⊢
        exact b.2.2 e ne
      obtain ⟨u,c,p,t,w⟩ := a.2.2 (by linarith [a.2.1,b.2.1]) h
      refine ⟨u,c,p,t,fun j eq ↦ w j ?_⟩
      exact le_antisymm ((le_add_of_nonneg_right (b.1 j)).trans_eq eq) (a.1 j)
    | smul a x _ b =>
      change 0 ≤ a.val • x ∧ 0 ≤ d ⬝ᵥ (a.val • x) ∧
        (d ⬝ᵥ (a.val • x) = 0 → a.val • x ≠ 0 → _)
      rw [dotProduct_smul,smul_eq_mul]
      refine ⟨smul_nonneg a.property b.1,mul_nonneg a.property b.2.1,fun e ne ↦ ?_⟩
      have p : a.val ≠ 0 := fun h ↦ ne (by rw [h,zero_smul])
      obtain ⟨u,c,n,t,w⟩ := b.2.2 ((mul_eq_zero.mp e).resolve_left p)
        (fun h ↦ ne (by rw [h,smul_zero]))
      exact ⟨u,c,n,t,fun j h ↦ w _ ((mul_eq_zero.mp h).resolve_left p)⟩
  have b : d ⬝ᵥ (fun j ↦ (z j : ℝ)) = 0 := by
    simp only [d,dotProduct,sub_mul,sum_sub_distrib,← mul_sum,← Rat.cast_sum,mem.2]
    have t := congrArg (fun q : ℚ ↦ (q : ℝ)) eq
    simp [improvementStep_aux_cost,dotProduct] at t
    simp [t]
  have n : (fun j ↦ (z j : ℝ)) ≠ 0 := by
    intro h
    have zero (j) : z j = 0 := Rat.cast_eq_zero.mp (congrFun h j)
    simpa [zero] using mem.2
  obtain ⟨u,h,c,w,s⟩ := (whole _ mem.1).2.2 b n
  exact ⟨u,h,c,w,fun j h ↦ s j (by simp [h])⟩

private def improvementStep_aux_targets (i : InM) (v : ℚ) (P : Finset (Fin i.m)) :=
  {z ∈ improvementStep_aux_slice i | improvementStep_aux_cost i z = v ∧ ∀ j ∈ P, z j = 0}

private structure improvementStep_aux_inv (i : InM) (v : ℚ) (k : ℕ) (P S : Finset (Fin i.m))
    (F : improvementStep_aux_mask i) : Prop where
  neg : v < 0
  least : ∀ z ∈ improvementStep_aux_slice i, v ≤ improvementStep_aux_cost i z
  projection : improvementStep_aux_proj i F = improvementStep_aux_targets i v P
  latest : ∃ z ∈ improvementStep_aux_targets i v P, S = improvementStep_aux_supp (i := i) z
  required : ∀ z ∈ improvementStep_aux_targets i v P, ∀ j : Fin i.m, j.val < k → z j = 0 → j ∈ P

private theorem improvementStep_aux_result (i : InM) {v P S F} (h : improvementStep_aux_inv i v i.m P S F) :
    improvementStep_aux_accept i (.pair (.bit false) (.mask S)) := by
  obtain ⟨z,⟨mem,eq,pins⟩,rfl⟩ := h.latest
  obtain ⟨u,c,n,t,s⟩ := improvementStep_aux_atom i v h.least z mem eq
  obtain ⟨p,m,e⟩ := improvementStep_aux_normalize i c n
  have tar : improvementStep_aux_unit i u ∈ improvementStep_aux_targets i v P :=
    ⟨m,t,fun j hj ↦ by simp [improvementStep_aux_unit,s j (pins _ hj)]⟩
  have same (j) : z j = 0 ↔ u j = 0 := by
    refine ⟨s j,fun hu ↦ pins _ (h.required _ tar j j.isLt ?_)⟩
    simp [improvementStep_aux_unit,hu]
  let S := improvementStep_aux_supp (i := i) z
  have ind : indicator S = u := by
    funext j
    rcases c.1 j with a|a <;> simp [indicator,S,improvementStep_aux_supp,same,a]
  have card : (S.card : ℤ) = gain u := by
    conv => rhs; rw [← ind]
    simp [gain,indicator]
  have cost := (div_eq_iff p.ne').mp (e.symm.trans t)
  have neg : improvementStep_aux_w i ⬝ᵥ u < 0 := by
    exact_mod_cast (cost.trans_lt (mul_neg_of_neg_of_pos h.neg p))
  refine .inr ⟨fun best ↦ ?_,S,rfl,?_⟩
  · have feas : Feasible i.H i.b (Cone.Moves.toggle i.y u) := by
      refine ⟨Cone.Moves.toggle_bits _ _ c.1,?_⟩
      rw [numberOfImprovements_aux_flip _ _ _ i.valid.1,i.valid.2,c.2,add_zero]
    have le := best.2 _ feas
    rw [numberOfImprovements_aux_cost _ _ _ i.valid.1] at le
    exact neg.not_ge (by unfold improvementStep_aux_w; linarith)
  unfold SignedFlows.Improvement
  rw [ind]
  refine ⟨card_pos.mp ?_,c,v,h.neg,?_,⟨⟨u,c,n,?_⟩,?_⟩⟩
  · have hp : (0 : ℤ) < gain u := by exact_mod_cast p
    exact_mod_cast card.trans_gt hp
  · rw [show (S.card : ℚ) = gain u by exact_mod_cast card,mul_comm]
    exact cost
  · rw [improvementStep_aux_norm u c.1]; exact t.symm.trans e
  rintro _ ⟨x,hx,ne,rfl⟩
  obtain ⟨_,hx',e'⟩ := improvementStep_aux_normalize i hx ne
  unfold improvementStep_aux_w at e'
  rw [improvementStep_aux_norm x hx.1,← e']
  exact h.least _ hx'

private theorem improvementStep_aux_pinProj (i : InM) {v k P S F} (h : improvementStep_aux_inv i v k P S F) (j : Fin i.m) :
    improvementStep_aux_proj i (insert (improvementStep_aux_emb i j) F) = improvementStep_aux_targets i v (insert j P) := by
  rw [improvementStep_aux_pin,h.projection]
  ext z
  simp [improvementStep_aux_targets]
  tauto

private theorem improvementStep_aux_refused (i : InM) {v k P S F} (h : improvementStep_aux_inv i v k P S F)
    (j : Fin i.m) (hj : j.val = k)
    (no : ¬ ∃ x, x ∈ improvementStep_aux_feas i (insert (improvementStep_aux_emb i j) F)) : improvementStep_aux_inv i v (k+1) P S F := by
  refine {h with required := ?_}
  intro z hz l hl zl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with a|a
  · exact h.required _ hz l a zl
  have e : l = j := Fin.ext (a.trans hj.symm)
  subst l
  have q : z ∈ improvementStep_aux_proj i (insert (improvementStep_aux_emb i j) F) := by
    rw [improvementStep_aux_pin,h.projection]; exact ⟨hz,zl⟩
  obtain ⟨x,hx,_⟩ := q
  exact (no ⟨x,hx⟩).elim

private theorem improvementStep_aux_accepted (i : InM) {v k P S F} (h : improvementStep_aux_inv i v k P S F)
    (j : Fin i.m) (hj : j.val = k) {x} (hx : x ∈ improvementStep_aux_feas i (insert (improvementStep_aux_emb i j) F)) :
    improvementStep_aux_inv i v (k+1) (insert j P) (improvementStep_aux_supp (i := i) (x ∘ improvementStep_aux_emb i)) (insert (improvementStep_aux_emb i j) F) := by
  have eq := improvementStep_aux_pinProj i h j
  refine ⟨h.neg,h.least,eq,⟨_,eq ▸ (show x ∘ improvementStep_aux_emb i ∈ improvementStep_aux_proj i _ from ⟨x,hx,rfl⟩),rfl⟩,?_⟩
  intro z hz l hl zl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with a|a
  · exact mem_insert_of_mem (h.required z ⟨hz.1,hz.2.1,fun _ hp ↦ hz.2.2 _ (mem_insert_of_mem hp)⟩ l a zl)
  exact mem_insert.mpr (.inl (Fin.ext (a.trans hj.symm)))

/-! ### Producing the requests and reading the answers -/

private def improvementStep_aux_carry (i : InM) (k : ℕ) (F D : improvementStep_aux_mask i) (S : Finset (Fin i.m)) : Value :=
  .pair (improvementStep_aux_data i) (.pair (.idx k) (.pair (.mask F) (.pair (.mask D) (.mask S))))

private def improvementStep_aux_first (i : InM) :=
  improvementStep_aux_ask (improvementStep_aux_carry i 0 (improvementStep_aux_base i) (improvementStep_aux_base i) ∅) (improvementStep_aux_req i (improvementStep_aux_base i) true)

private def improvementStep_aux_next (i : InM) (k : ℕ) (F : improvementStep_aux_mask i) (S : Finset (Fin i.m)) :=
  if h : k < i.m then
    let D := insert (improvementStep_aux_emb i ⟨k,h⟩) F
    improvementStep_aux_ask (improvementStep_aux_carry i (k+1) F D S) (improvementStep_aux_req i D false)
  else improvementStep_aux_return (.pair (.bit false) (.mask S))

section

variable {Ω : Type} {E : Env Ω} {i : Ω → InM} {F : ∀ u, improvementStep_aux_mask (i u)}

private theorem improvementStep_aux_arrayCode (h : SP E (fun u ↦ improvementStep_aux_data (i u)))
    (s : SP E (fun u ↦ .mask (F u))) :
    SP E (fun u ↦ .integerMatrix (improvementStep_aux_A (i u) (F u))) := by
  have g := improvementStep_aux_graphCode h
  have t := matrixCode true g
  have r := (objectiveCode true (fun u ↦ improvementStep_aux_w (i u)) g).len
  have head : SP E (fun u ↦ .integerVector (indicator (F u))) := by
    refine s.len.vector fun D l b ↦ ?_
    refine (((s.pull l).mem b).iteQ (Run.oneQ D) (Run.zeroQ D)).congr fun u ↦ ?_
    simp [indicator,apply_ite Int.cast]
  have tail : SP E (fun u ↦ .vec (improvementStep_aux_rows (i u)) fun a ↦ .rats fun b ↦
      (((improvementStep_aux_M (i u)).A ((rN (i u).m).e b) ((cN (i u).n (i u).m).e a) : ℤ) : ℚ)) := by
    refine r.vec fun _ l a ↦ (s.len.pull l).vector fun _ q b ↦ ?_
    exact (((t.pull l).pull q).get b).get (a.pull q)
  refine (tail.prepend head).congr fun u ↦ ?_
  apply congrArg (Value.vec _)
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    erw [Fin.cons_succ]
    apply congrArg Value.rats
    funext b
    simp only [improvementStep_aux_at]

private theorem improvementStep_aux_requestCode (a : Bool) (h : SP E (fun u ↦ improvementStep_aux_data (i u)))
    (s : SP E (fun u ↦ .mask (F u))) :
    SP E (fun u ↦ improvementStep_aux_req (i u) (F u) a) := by
  have b := objectiveCode true (fun u ↦ improvementStep_aux_w (i u)) (improvementStep_aux_graphCode h)
  have c := rhsCode true (fun u ↦ improvementStep_aux_graph (i u)) (improvementStep_aux_costCode h)
  refine (improvementStep_aux_arrayCode h s).both (Q := fun _ _ ↦ True) ?_
  refine Run.both (Q := fun _ _ ↦ True) (P := fun _ _ ↦ True) ?_ ?_
  · refine (b.prepend (Run.zeroQ E)).congr fun u ↦ ?_
    apply congrArg (Value.vec _)
    funext j
    cases j using Fin.cases with
    | zero => simp [improvementStep_aux_B]
    | succ j => simp [improvementStep_aux_B,improvementStep_aux_M]
  refine s.len.vector fun D l j ↦ ?_
  cases a
  · exact (Run.zeroQ D).congr fun _ ↦ by simp [improvementStep_aux_C]
  exact ((c.pull l).entry j).negQ.congr fun u ↦ by simp [improvementStep_aux_C,improvementStep_aux_M]

private theorem improvementStep_aux_baseCode (h : SP E (fun u ↦ improvementStep_aux_data (i u))) :
    SP E (fun u ↦ .mask (improvementStep_aux_base (i u))) := by
  have c := rhsCode true (fun u ↦ improvementStep_aux_graph (i u)) (improvementStep_aux_costCode h)
  exact c.len.mask fun D _ j ↦ (j.lt (Run.const D 2)).iff fun _ ↦ by simp [improvementStep_aux_base]

private theorem improvementStep_aux_firstCode {E : Env InM} (h : SP E improvementStep_aux_data) : SP E improvementStep_aux_first := by
  have s := improvementStep_aux_baseCode (i := id) h
  have b := (Run.one E).both (Run.oneQ E)
  have v := h.both ((Run.zero E).both (s.both (s.both h.snd.snd.snd.len.empty)))
  exact (Run.no E).both (((Run.zero E).both (b.both v)).both (improvementStep_aux_requestCode true (i := id) h s))

private theorem improvementStep_aux_nextCode {k : Ω → ℕ} {S : ∀ u, Finset (Fin (i u).m)}
    (h : SP E (fun u ↦ improvementStep_aux_data (i u))) (l : SP E (fun u ↦ .idx (k u)))
    (s : SP E (fun u ↦ .mask (F u))) (t : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ improvementStep_aux_next (i u) (k u) (F u) (S u)) := by
  refine (l.lt t.len).branchOn ?_ ?_
  · intro D r
    have p := (s.pull r).insert (i := fun u : {u // k u < (i u).m} ↦ improvementStep_aux_emb (i u.val) ⟨k u.val,u.property⟩)
      ((Run.const D 2).add (l.pull r))
    have b := (Run.one D).both (Run.oneQ D)
    have v := (h.pull r).both (((l.pull r).add (Run.one D)).both
      ((s.pull r).both (p.both (t.pull r))))
    have a := improvementStep_aux_requestCode false (h.pull r) p
    exact ((Run.no D).both (((Run.zero D).both (b.both v)).both a)).congr fun u ↦ by
      rw [improvementStep_aux_next,dite_eq_left u.property]; rfl
  intro D r
  exact ((Run.yes D).both ((Run.no D).both (t.pull r))).congr fun u ↦ by
    rw [improvementStep_aux_next,dite_eq_right u.property]; rfl

end

private structure improvementStep_aux_resume where
  i : InM
  k : ℕ
  le : k ≤ i.m
  F : improvementStep_aux_mask i
  D : improvementStep_aux_mask i
  S : Finset (Fin i.m)
  ok : Bool
  x : improvementStep_aux_pr i
  p : improvementStep_aux_du i

local notation "LPRes" => improvementStep_aux_resume

private def improvementStep_aux_save (j : LPRes) := improvementStep_aux_carry j.i j.k j.F j.D j.S

private def improvementStep_aux_reply (j : LPRes) :=
  if j.ok then improvementStep_aux_yes j.i j.x j.p else improvementStep_aux_no

private def improvementStep_aux_win (j : LPRes) :=
  let S := improvementStep_aux_supp (i := j.i) (j.x ∘ improvementStep_aux_emb j.i)
  if j.k = 0 then
    if 0 < improvementStep_aux_price j.i true ⬝ᵥ j.x then improvementStep_aux_next j.i 0 (improvementStep_aux_base j.i ∪ improvementStep_aux_reduce j.i j.p) S
    else improvementStep_aux_return (.bit true)
  else improvementStep_aux_next j.i j.k j.D S

private def improvementStep_aux_after (j : LPRes) :=
  if j.ok then improvementStep_aux_win j
  else if j.k = 0 then improvementStep_aux_return (.bit true) else improvementStep_aux_next j.i j.k j.F j.S

private theorem improvementStep_aux_reduceCode {Ω : Type} {E : Env Ω} {i : Ω → InM} {p : ∀ u, improvementStep_aux_du (i u)}
    (h : SP E (fun u ↦ improvementStep_aux_data (i u))) (hp : SP E (fun u ↦ .rats (p u))) :
    SP E (fun u ↦ .mask (improvementStep_aux_base (i u) ∪ improvementStep_aux_reduce (i u) (p u))) := by
  have b := improvementStep_aux_baseCode h
  have a := improvementStep_aux_requestCode true h b
  refine b.union (Q := fun _ _ ↦ True) ?_
  refine b.len.mask fun D l j ↦ ?_
  have t : SP D (fun u ↦ .rats fun r ↦
      (overQ (improvementStep_aux_A (i u.1) (improvementStep_aux_base (i u.1)))) r u.2) := by
    refine (hp.len.pull l).vector fun _ r k ↦ ?_
    exact ((((a.fst.pull l).pull r).get k).entry (j.pull r))
  exact (((a.snd.snd.pull l).entry j).ltQ (t.dot (hp.pull l))).iff fun u ↦ by
    rw [improvementStep_aux_reduce,mem_filter]
    exact (and_iff_right (mem_univ _)).symm

private theorem improvementStep_aux_winCode {Ω : Type} {E : Env Ω} {j : Ω → LPRes}
    (a : SP E (fun u ↦ improvementStep_aux_save (j u)))
    (x : SP E (fun u ↦ .rats (j u).x)) (p : SP E (fun u ↦ .rats (j u).p)) :
    SP E (fun u ↦ improvementStep_aux_win (j u)) := by
  have b := improvementStep_aux_requestCode true a.fst (improvementStep_aux_baseCode a.fst)
  have s : SP E (fun u ↦ .mask (improvementStep_aux_supp (i := (j u).i) ((j u).x ∘ improvementStep_aux_emb (j u).i))) := by
    refine a.snd.snd.snd.snd.len.mask fun D l k ↦ ?_
    have z := (x.pull l).entry (j := fun u : Steps (fun u ↦ (j u).i.m) ↦ improvementStep_aux_emb (j u.1).i u.2) ((Run.const D 2).add k)
    exact (z.eqQ (Run.zeroQ D)).neg.iff fun u ↦ by simp [improvementStep_aux_supp]
  have test := (Run.zeroQ E).ltQ (b.snd.snd.dot x)
  have yes := improvementStep_aux_nextCode a.fst (Run.zero E) (improvementStep_aux_reduceCode a.fst p) s
  have step := improvementStep_aux_nextCode a.fst a.snd.fst a.snd.snd.snd.fst s
  exact (a.snd.fst.eq (Run.zero E)).ite
    (test.ite yes ((Run.yes E).both (Run.yes E))) step

private theorem improvementStep_aux_resumeCode {E : Env LPRes} (a : SP E improvementStep_aux_save) (b : SP E improvementStep_aux_reply) :
    SP E improvementStep_aux_after := by
  have ok : SP E (fun j ↦ .bit (decide (j.ok = true))) := by
    have h : SP E (fun j ↦ .pair (.bit (decide (j.ok = true)))
        (if j.ok then .pair (.rats j.x) (.rats j.p) else .bit false)) :=
      b.congr fun j ↦ by cases e : j.ok <;> simp [improvementStep_aux_reply,e,improvementStep_aux_yes,improvementStep_aux_no]
    exact h.fst
  refine ok.branchOn ?_ ?_
  · intro D r
    have h : SP D (fun j ↦ improvementStep_aux_yes j.val.i j.val.x j.val.p) :=
      (b.pull r).congr fun j ↦ by rw [improvementStep_aux_reply,ite_eq_left j.property]
    exact (improvementStep_aux_winCode (j := Subtype.val) (a.pull r) h.snd.fst h.snd.snd).congr fun j ↦ by
      rw [improvementStep_aux_after,ite_eq_left j.property]
  intro D r
  have next := improvementStep_aux_nextCode a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd.snd
  exact (((a.snd.fst.pull r).eq (Run.zero D)).ite
    ((Run.yes D).both (Run.yes D)) (next.pull r)).congr fun j ↦ by
      rw [improvementStep_aux_after,ite_eq_right j.property]; rfl

private def improvementStep_aux_resIn (j : LPRes) := Value.pair (improvementStep_aux_saved (improvementStep_aux_save j)) (improvementStep_aux_reply j)

private theorem improvementStep_aux_fits :
    Seed.Integral.Fits (fun j : LPRes ↦ improvementStep_aux_size j.i)
      (fun j b ↦ (improvementStep_aux_src j.i).width + (improvementStep_aux_reply j).width ≤ b) improvementStep_aux_resIn := by
  let N := fun j : LPRes ↦ improvementStep_aux_size j.i
  have n : Time N (fun j ↦ j.i.n) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have m : Time N (fun j ↦ j.i.m) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have k : Time N (fun j ↦ j.k) := m.mono fun j ↦ j.le
  have col : Time N (fun j ↦ improvementStep_aux_cols j.i) :=
    (Small.const 2).add (m.add (m.mul (m.mul (.const 2))))
  have row : Time N (fun j ↦ improvementStep_aux_rows j.i + 1) :=
    ((Small.const 1).add (n.add ((m.mul n).add (m.mul m)))).add (.const 1)
  have c := (col.add col).add (.const 1)
  have r := (row.add row).add (.const 1)
  have b := (m.add m).add (.const 1)
  have data : Time N (fun j ↦ (improvementStep_aux_data j.i).words) :=
    (improvementStep_aux_words.pull improvementStep_aux_resume.i).mono fun j ↦ by
      change (improvementStep_aux_data j.i).words ≤ (start (improvementStep_aux_data j.i)).words
      rw [start,Value.words]; omega
  have sv : Time N (fun j ↦ (improvementStep_aux_save j).words) := by
    simp only [improvementStep_aux_save,improvementStep_aux_carry,Value.words,Value.mask_words]
    exact (data.add ((k.add (.const 1)).add
      ((c.add ((c.add b).add (.const 1))).add (.const 1)) |>.add (.const 1))).add (.const 1)
  have rep : Time N (fun j ↦ (improvementStep_aux_reply j).words) := by
    refine ((Small.const 1).add (((c.add r).add (.const 1)).add (.const 1))).mono ?_
    intro j
    unfold improvementStep_aux_reply
    split <;> simp [improvementStep_aux_yes,improvementStep_aux_no,Value.words]
    omega
  refine ⟨WordCost.pair (WordCost.pair (.const 1) (WordCost.pair (.const 4) sv)) rep,
    Small.budget ?_⟩
  intro j B h
  change (start (improvementStep_aux_data j.i)).width + _ ≤ _ at h
  simp only [improvementStep_aux_resIn,improvementStep_aux_saved,improvementStep_aux_save,improvementStep_aux_carry,start,Value.width,Value.mask_width] at h ⊢
  omega

private def improvementStep_aux_resumes (q : ICode) (d e : ℕ) :=
  ∀ j : LPRes, improvementStep_aux_bench q (improvementStep_aux_size j.i) ((improvementStep_aux_src j.i).width + (improvementStep_aux_reply j).width) d e
    (improvementStep_aux_resIn j) (improvementStep_aux_after j)

private theorem improvementStep_aux_controllers :
    ∃ q d e, 1 ≤ e ∧
      (∀ i, improvementStep_aux_bench q (improvementStep_aux_size i) (improvementStep_aux_src i).width d e (improvementStep_aux_src i) (improvementStep_aux_first i)) ∧ improvementStep_aux_resumes q d e :=
  improvementStep_aux_compile (x := improvementStep_aux_data) (out := improvementStep_aux_first) (v := improvementStep_aux_save) (z := improvementStep_aux_reply) (next := improvementStep_aux_after)
    ⟨improvementStep_aux_words,Small.budget fun _ _ h ↦ h⟩ improvementStep_aux_fits improvementStep_aux_firstCode improvementStep_aux_resumeCode

private theorem improvementStep_aux_projected (i : InM) (F : improvementStep_aux_mask i) (a : Bool)
    {reply} {next : Option (improvementStep_aux_vec i) → Prop}
    (h : (reply = improvementStep_aux_no ∧ next none) ∨
      ∃ x p, reply = improvementStep_aux_yes i x p ∧ next (some (x ∘ improvementStep_aux_emb i))) :
    projectedLP (improvementStep_aux_req i F a) reply (improvementStep_aux_proj i F) (fun z ↦ if a then improvementStep_aux_cost i z else 0) next :=
  ⟨_,_,improvementStep_aux_A i F,improvementStep_aux_B i,improvementStep_aux_C i a,improvementStep_aux_emb i,rfl,rfl,fun x _ ↦ improvementStep_aux_objective i a x,h⟩

/-! ### A uniform LP program for the unit slice and all pin tests -/

private structure improvementStep_aux_StepQuery where
  i : InM
  pins : improvementStep_aux_mask i
  initial : Bool

namespace improvementStep_aux_StepQuery

private def request (j : improvementStep_aux_StepQuery) := improvementStep_aux_req j.i j.pins j.initial

private def input (j : improvementStep_aux_StepQuery) := start j.request

private def size (j : improvementStep_aux_StepQuery) := improvementStep_aux_size j.i

private def width (j : improvementStep_aux_StepQuery) := (improvementStep_aux_src j.i).width

private theorem fits : Seed.Integral.Fits size (fun j b ↦ j.request.width ≤ b) input := by
  have n : Time size (fun j ↦ j.i.n) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have m : Time size (fun j ↦ j.i.m) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have col : Time size (fun j ↦ improvementStep_aux_cols j.i) :=
    (Small.const 2).add (m.add (m.mul (m.mul (.const 2))))
  have row : Time size (fun j ↦ improvementStep_aux_rows j.i + 1) :=
    ((Small.const 1).add (n.add ((m.mul n).add (m.mul m)))).add (.const 1)
  have c := (col.add col).add (.const 1)
  have r := (row.add row).add (.const 1)
  have unit : Small size (fun j b ↦ j.request.width ≤ b)
      (fun _ ↦ (Value.pair (.idx 1) (.rat 1)).width) := .const _
  refine ⟨?_,unit.max (Small.budget fun _ _ h ↦ h)⟩
  simp only [input,start,request,improvementStep_aux_req,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (Small.const 4).add ((((row.mul c).add row).add (.const 1)).add
    ((r.add c).add (.const 1)) |>.add (.const 1)) |>.add (.const 1)

private def accepts (j : improvementStep_aux_StepQuery) (z : Value) :=
  linearProgram j.width j.request (.answer j.request z) z

private theorem compute {E : Env improvementStep_aux_StepQuery} (arg : Act E input) : Computes E accepts := by
  have seed : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have matrix : Act E (fun j ↦ .integerMatrix (improvementStep_aux_stepDual j.i j.pins)) := by
    refine mapAct seed arg.snd fun D h ↦ ?_
    have A : SP D (fun j ↦ .mat (overQ (improvementStep_aux_A j.i j.pins))) := h.fst
    refine Certificates.minus (A := fun j : improvementStep_aux_StepQuery ↦ (improvementStep_aux_A j.i j.pins)ᵀ) ?_
    exact h.snd.snd.len.vec fun _ l v ↦ (A.pull l).matrixColumn v
  have rhs := Gain.PriceLP.rhsAct seed
    (mapAct seed arg.snd.snd.snd fun _ h ↦ negProgram h)
  have obj := Gain.PriceLP.rhsAct seed
    (mapAct seed arg.snd.snd.fst fun _ h ↦ negProgram h)
  have dim := ((indexBound arg.snd.snd.snd.len).add
    (indexBound arg.snd.snd.fst.len)).add (.const 1)
  obtain ⟨q,d,e,run⟩ := linearProgramming
  obtain ⟨z,hz,ans⟩ := subroutine (seed.fst.pair (matrix.pair (rhs.pair obj))) dim fun j ↦
    run _ _ 1 (improvementStep_aux_stepDual j.i j.pins) (Gain.PriceLP.rhs (-improvementStep_aux_C j.i j.initial))
      (Gain.PriceLP.rhs (-improvementStep_aux_B j.i)) (improvementStep_aux_stepDualSmall j.i j.pins)
  choose tag payload eq yes no using fun j ↦ improvementStep_aux_stepDualStatus j.i j.pins j.initial (ans j)
  have data := actCongr hz eq
  let C := fun j ↦ tag j = true
  have test : Act E (fun j ↦ .bit (decide (C j))) :=
    actCongr data.fst.snd fun j ↦ by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · choose p x pair best using fun j : {j // C j} ↦ yes j.val j.property
    have arrays := actCongr (actOn data.snd C) pair
    have out : Act (E.on C) (fun j ↦ improvementStep_aux_yes j.val.i (x j).val (p j).val) :=
      mapAct (actOn seed C) arrays fun D h ↦
        (Run.yes D).both (h.snd.fractionValues.both h.fst.fractionValues)
    refine ⟨_,out,fun j ↦ ⟨improvementStep_aux_width ..,rfl,_,_,_,_,_,
      improvementStep_aux_tern j.val.i j.val.pins,rfl,.inr (.inr ⟨_,_,rfl,best j⟩)⟩⟩
  have bit := (actOn seed (fun j ↦ ¬ C j)).fst.bool false
  exact ⟨_,bit.pair bit,fun j ↦ ⟨improvementStep_aux_width ..,rfl,_,_,_,_,_,
    improvementStep_aux_tern j.val.i j.val.pins,rfl,.inl ⟨rfl,no j.val j.property⟩⟩⟩

private theorem program :
    ∃ (lp : ICode) (d f : ℕ), 1 ≤ f ∧ ∀ j : improvementStep_aux_StepQuery, ∃ t z,
      IExec lp j.input t z ∧ t.time ≤ (j.size + 2)^d ∧
      t.bits ≤ (j.size + j.request.width + 2)^f ∧ j.accepts z := by
  let E : Env improvementStep_aux_StepQuery := ⟨fun _ ↦ silent,size,input,fun j b ↦ j.request.width ≤ b,fits.1,fits.2⟩
  obtain ⟨z,⟨lp,t,run,time,f,bits⟩,ok⟩ := compute (E := E) (Act.arg _ rfl)
  obtain ⟨d,hd⟩ := Time.bound time
  exact ⟨lp,d,f+1,Nat.succ_pos _,fun j ↦ ⟨t j,z j,run j,hd j,
    (bits j j.request.width le_rfl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)),ok j⟩⟩

end improvementStep_aux_StepQuery

private def improvementStep_aux_stepRequest (i : InM) (req : Value) :=
  ∃ F a, req = improvementStep_aux_req i F a

private def improvementStep_aux_plan (q : ICode) (d e f : ℕ) (i : InM) :=
  improvementStep_aux_stage q (improvementStep_aux_solveLP i f)
    (fun s req z t ↦ improvementStep_aux_stepRequest i req ∧ lpStep i.H i.c i.y s req z t)
    stepResult (improvementStep_aux_accept i) False
    (improvementStep_aux_size i) (improvementStep_aux_src i).width d e

private theorem improvementStep_aux_advance (i : InM) {v k P S F} (h : improvementStep_aux_inv i v k P S F)
    (j : Fin i.m) (hj : j.val = k) (z : Value) (s : StepState i.m)
    (hz : (z = improvementStep_aux_no ∧ s = .face v (k+1) P S) ∨
      ∃ x p, z = improvementStep_aux_yes i x p ∧
        s = .face v (k+1) (insert j P) (improvementStep_aux_supp (i := i) (x ∘ improvementStep_aux_emb i))) :
    lpStep i.H i.c i.y (.face v k P S) (improvementStep_aux_req i (insert (improvementStep_aux_emb i j) F) false) z s := by
  refine ⟨j,hj,?_⟩
  have eq : improvementStep_aux_proj i (insert (improvementStep_aux_emb i j) F) =
      {z ∈ improvementStep_aux_slice i | improvementStep_aux_cost i z = v ∧ ∀ l ∈ insert j P, z l = 0} := improvementStep_aux_pinProj i h j
  have pr := improvementStep_aux_projected i (insert (improvementStep_aux_emb i j) F) false (reply := z)
    (next := fun
      | none => s = .face v (k+1) P S
      | some y => s = .face v (k+1) (insert j P) (improvementStep_aux_supp (i := i) y)) hz
  rw [eq] at pr
  exact pr

private theorem improvementStep_aux_loop {q : ICode} {d e f : ℕ} (he : 1 ≤ e) (hf : 1 ≤ f)
    (res : improvementStep_aux_resumes q d e)
    (i : InM) (v : ℚ) (r k : ℕ) (P S : Finset (Fin i.m)) (F : improvementStep_aux_mask i)
    (h : improvementStep_aux_inv i v k P S F) (count : k+r = i.m)
    (w : ℕ) (input : Value)
    (run : improvementStep_aux_bench q (improvementStep_aux_size i) ((improvementStep_aux_src i).width+w) d e input (improvementStep_aux_next i k F S)) :
    improvementStep_aux_plan q d e f i r w (.face v k P S) input := by
  induction r generalizing k P S F w input with
  | zero =>
    have eq : k = i.m := by omega
    subst k
    rw [improvementStep_aux_next,dite_eq_right (lt_irrefl _)] at run
    exact improvementStep_aux_done run rfl (improvementStep_aux_result i h)
  | succ r ih =>
    have hk : k < i.m := by omega
    let j : Fin i.m := ⟨k,hk⟩
    let D := insert (improvementStep_aux_emb i j) F
    rw [improvementStep_aux_next,dite_eq_left hk] at run
    refine improvementStep_aux_send he run (improvementStep_aux_live i D false hf) ?_
    intro a z hz
    obtain ⟨ht,hz⟩ := improvementStep_aux_unpack i D false hz
    refine ⟨ht,False.elim,?_⟩
    rcases hz with ⟨rfl,no⟩|⟨x,p,rfl,best⟩
    · have step := res ⟨i,k+1,hk,F,D,S,false,0,0⟩
      simp only [improvementStep_aux_after,Bool.false_eq_true,ite_false,Nat.succ_ne_zero] at step
      exact ⟨_, ⟨⟨D,false,rfl⟩,improvementStep_aux_advance i h j rfl _ _ (.inl ⟨rfl,rfl⟩)⟩,
        ih (k+1) P S F (improvementStep_aux_refused i h j rfl no) (by omega) _ _ step⟩
    have step := res ⟨i,k+1,hk,F,D,S,true,x,p⟩
    simp only [improvementStep_aux_after,ite_true,improvementStep_aux_win,Nat.succ_ne_zero,ite_false] at step
    exact ⟨_, ⟨⟨D,false,rfl⟩,improvementStep_aux_advance i h j rfl _ _ (.inr ⟨x,p,rfl,rfl⟩)⟩,
      ih (k+1) _ _ D (improvementStep_aux_accepted i h j rfl best.1) (by omega) _ _ step⟩

private theorem improvementStep_aux_initial (i : InM) (z : Value) (s : StepState i.m)
    (hz : (z = improvementStep_aux_no ∧ s = .optimal) ∨
      ∃ x p, z = improvementStep_aux_yes i x p ∧ s = if improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i) < 0 then
        .face (improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i)) 0 ∅ (improvementStep_aux_supp (i := i) (x ∘ improvementStep_aux_emb i)) else .optimal) :
    lpStep i.H i.c i.y .initial (improvementStep_aux_req i (improvementStep_aux_base i) true) z s := by
  have pr := improvementStep_aux_projected i (improvementStep_aux_base i) true (reply := z)
    (next := fun
      | none => s = .optimal
      | some y => s = if improvementStep_aux_cost i y < 0 then .face (improvementStep_aux_cost i y) 0 ∅ (improvementStep_aux_supp (i := i) y)
                      else .optimal) hz
  rw [improvementStep_aux_projection] at pr
  exact pr

private theorem improvementStep_aux_proof {q : ICode} {d e f : ℕ} (he : 1 ≤ e) (hf : 1 ≤ f)
    (res : improvementStep_aux_resumes q d e)
    (i : InM) (run : improvementStep_aux_bench q (improvementStep_aux_size i) (improvementStep_aux_src i).width d e (improvementStep_aux_src i) (improvementStep_aux_first i)) :
    improvementStep_aux_plan q d e f i (i.m+1) 0 .initial (improvementStep_aux_src i) := by
  refine improvementStep_aux_send he run (improvementStep_aux_live i (improvementStep_aux_base i) true hf) ?_
  intro a z hz
  obtain ⟨ht,hz⟩ := improvementStep_aux_unpack i (improvementStep_aux_base i) true hz
  refine ⟨ht,False.elim,?_⟩
  rcases hz with ⟨rfl,no⟩|⟨x,p,rfl,best⟩
  · have step := res ⟨i,0,Nat.zero_le _, improvementStep_aux_base i,improvementStep_aux_base i,∅,false,0,0⟩
    refine ⟨.optimal,⟨⟨_,true,rfl⟩,improvementStep_aux_initial i _ _ (.inl ⟨rfl,rfl⟩)⟩,improvementStep_aux_done step rfl (improvementStep_aux_optimal i ?_)⟩
    intro z hz
    obtain ⟨x,hx,_⟩ := improvementStep_aux_rationalLift i hz
    exact (no ⟨x,hx⟩).elim
  have step := res ⟨i,0,Nat.zero_le _, improvementStep_aux_base i,improvementStep_aux_base i,∅,true,x,p⟩
  simp only [improvementStep_aux_after,ite_true,improvementStep_aux_win] at step
  have val : improvementStep_aux_price i true ⬝ᵥ x = -improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i) := improvementStep_aux_objective i true x
  simp only [val,neg_pos] at step
  obtain ⟨lo,face⟩ := improvementStep_aux_face i best
  by_cases neg : improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i) < 0
  · rw [ite_eq_left neg] at step
    have inv : improvementStep_aux_inv i (improvementStep_aux_cost i (x ∘ improvementStep_aux_emb i)) 0 ∅ (improvementStep_aux_supp (i := i) (x ∘ improvementStep_aux_emb i))
        (improvementStep_aux_base i ∪ improvementStep_aux_reduce i p) := by
      refine ⟨neg,lo,?_,⟨_,⟨improvementStep_aux_fromLP i best.1,rfl,by simp⟩,rfl⟩,by simp⟩
      simpa [improvementStep_aux_targets] using face
    exact ⟨_,⟨⟨_,true,rfl⟩,improvementStep_aux_initial i _ _ (.inr ⟨x,p,rfl,(ite_eq_left neg).symm⟩)⟩,
      improvementStep_aux_loop he hf res i _ i.m 0 _ _ _ inv (Nat.zero_add _) _ _ step⟩
  rw [ite_eq_right neg] at step
  exact ⟨.optimal,⟨⟨_,true,rfl⟩,improvementStep_aux_initial i _ _ (.inr ⟨x,p,rfl,(ite_eq_right neg).symm⟩)⟩,
    improvementStep_aux_done step rfl (improvementStep_aux_optimal i fun y hy ↦ (le_of_not_gt neg).trans (lo y hy))⟩

/-- Lemma M.3 (Improvement step). Given feasible y, decide optimality or find a
change with least, negative normalized cost. At most m + 1 ternary linear programs
are needed. The controller handles arbitrary optima, allowing their width in its
register bound. With the fixed solver on `start request`, total time includes all LP
computations and both reply and register widths are bounded from the original input.
Each LP also satisfies `LPBound` in its own dimensions with the same uniform exponents. -/
theorem improvementStep :
    ∃ (program lp : ICode) (d e f : ℕ), ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)),
      Loopless H → ∀ (b : Fin n → ℤ) (c y : Fin m → ℤ), Feasible H b y →
        let input := start (stepInput H b c y)
        let width := (n + m + input.width + 2)^f
        chargedStages program (.code lp) (.pair (.idx 1) (.rat 1))
          (linearProgram width) (LPBound d e) (lpStep H c y) stepResult (m + 1) .initial input
          (fun t out ↦ t.time ≤ (n + m + 2)^d ∧ t.bits ≤ (n + m + input.width + t.seen + 2)^e ∧
            StepReply H b c y out) fun t out ↦
            t.time ≤ (n + m + 2)^d ∧ t.seen ≤ width ∧ t.bits ≤ (n + m + input.width + 2)^e ∧
            StepReply H b c y out := by
  obtain ⟨q,d,e,he,first,res⟩ := improvementStep_aux_controllers
  obtain ⟨lp,l,f,hf,solver⟩ := improvementStep_aux_StepQuery.program
  have lim : Time improvementStep_aux_size (fun i ↦ i.m + 1) :=
    (Small.base.mono fun _ ↦ Nat.le_add_left ..).add (.const 1)
  obtain ⟨D,b⟩ := improvementStep_aux_time lim d
  obtain ⟨D',timeBound⟩ := improvementStep_aux_chargedTime lim D l
  let total := fun i : InM ↦ improvementStep_aux_size i + (improvementStep_aux_src i).width
  have base : Time total total := Small.base
  have width := (base.add (.const 2)).pow f
  obtain ⟨E,bitBound⟩ := Time.bound ((((base.add width).add (.const 2)).pow e).max width)
  refine ⟨q,lp,max D (max D' l),max e (max E f),f,fun {n m} H hH rhs c y hy ↦ ?_⟩
  let i : InM := ⟨n,m,H,hH,rhs,c,y,hy⟩
  obtain ⟨_,p,hv,hr⟩ := improvementStep_aux_proof he hf res i (first i)
  have impl : ∀ req, improvementStep_aux_stepRequest i req →
      improvementStep_aux_solverWorks (.code lp) (.pair (.idx 1) (.rat 1))
        (improvementStep_aux_solveLP i f) (LPBound (max D (max D' l)) (max e (max E f)))
        ((improvementStep_aux_size i + 2)^l) ((total i + 2)^f) req := by
    rintro _ ⟨F,a,rfl⟩
    let j : improvementStep_aux_StepQuery := ⟨i,F,a⟩
    obtain ⟨t,z,run,ht,hb,hw,ok⟩ := solver j
    have h : (improvementStep_aux_src i).width ≤ total i + 2 :=
      (Nat.le_add_left ..).trans (Nat.le_add_right ..)
    have bounds := Seed.Euclidean.integer_sized run
    have dim : j.size ≤ improvementStep_aux_rows i + 1 + improvementStep_aux_cols i := by
      change i.n + i.m ≤ 1 + (i.n + (i.m*i.n + i.m*i.m)) + 1 +
        (2 + (i.m + i.m*(i.m*2)))
      omega
    have de : f ≤ max e (max E f) := (le_max_right ..).trans (le_max_right ..)
    refine ⟨t,z,.code run,Seed.Integral.noCalls run,ht,?_,bounds.2.1,bounds.2.2.1,
      bounds.2.2.2.2,⟨hw.trans (h.trans (Nat.le_self_pow (by omega) _)),ok⟩,?_⟩
    · exact hb.trans (Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.add_le_add_left hw j.size) 2) f)
    have time := ht.trans (Nat.pow_le_pow_left (Nat.add_le_add_right dim 2) l)
    have bits := hb.trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_right dim j.request.width) 2) f)
    exact ⟨time.trans (Nat.pow_le_pow_right (by omega) (by omega)),
      (max_le bits (bounds.2.2.2.2.trans bits)).trans (Nat.pow_le_pow_right (by omega) de)⟩
  obtain ⟨valid,exec,charged⟩ :=
    improvementStep_aux_chargePlan (solve := improvementStep_aux_solveLP i f) (data := .pair (.idx 1) (.rat 1))
      (fun _ _ _ h ↦ h.2.1) impl hv hr
  refine ⟨p,valid,improvementStep_aux_mono hr ?_,exec,improvementStep_aux_mono charged ?_⟩
  · rintro t o ⟨time,bits,_,ok⟩
    rw [zero_max] at bits
    exact ⟨(time.trans (b i)).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),
      bits.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),ok⟩
  rintro t o ⟨a,⟨time,bits,_,ok⟩,ht,hb,seen,eq⟩
  rw [zero_max] at bits
  have bt := ht.trans ((Nat.add_le_add_right (time.trans (b i)) _).trans (timeBound i))
  have w := bits.trans (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_left seen (total i)) 2) e)
  have bb := hb.trans ((max_le_max w le_rfl).trans (bitBound i))
  exact ⟨bt.trans (Nat.pow_le_pow_right (by omega) (by omega)),eq.le.trans seen,
    bb.trans (Nat.pow_le_pow_right (by omega) (by omega)),ok⟩

end
end GroupOptimization.DeltaModularIP
end
