import GroupOptimization.DeltaModularIP.Shared.PathSize.Properties
import GroupOptimization.DeltaModularIP.Shared.PortChart.PortReaderCode
import GroupOptimization.DeltaModularIP.Shared.PortLinks.Place
import GroupOptimization.DeltaModularIP.Shared.Terminals.PanelChart

/-! Greedy lifts on a totally unimodular matrix. The number of rows need
not be bounded, since only an independent set contributes to the lift. -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open GroupSFM GroupSFM.Machine IP
open private selector right transfer from GroupOptimization.DeltaModularIP.Shared.PortChart.PortReaderCode
open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

variable {r m : ℕ}

theorem bound_mul {B : Matrix (Fin m) (Fin r) ℤ} {D : Matrix (Fin r) (Fin n) ℤ}
    {b d : ℕ} (hb : ∀ i j, |B i j| ≤ (b : ℤ)) (hd : ∀ i j, |D i j| ≤ (d : ℤ))
    (i : Fin m) (j : Fin n) : |(B * D) i j| ≤ ((r * (b*d) : ℕ) : ℤ) := by
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin r, (b : ℤ) * d := Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hb i k) (hd k j) (abs_nonneg _) (by positivity)
    _ = _ := by simp

private theorem adjSmall {H : Matrix (Fin r) (Fin r) ℤ} (tu : H.IsTotallyUnimodular)
    (i j : Fin r) : |H.adjugate i j| ≤ 1 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
    simp only [abs_neg,abs_one,one_pow,one_mul]
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin r) j.succAbove i.succAbove
    rw [← hs]
    cases s <;> decide

variable {H : Matrix (Fin r) (Fin n) ℤ}

def lift (full : LinearIndependent ℚ (overQ H).row) :=
  selector (Normal.cols full) * IP.Lattice.numerator (Normal.block full)

theorem rightLift (full : LinearIndependent ℚ (overQ H).row) (tu : H.IsTotallyUnimodular) :
    H * lift full = 1 := right full tu

private theorem smallLift (full : LinearIndependent ℚ (overQ H).row)
    (tu : H.IsTotallyUnimodular) (i : Fin n) (j : Fin r) :
    |lift full i j| ≤ (r : ℤ) := by
  have sel (u v) : |selector (Normal.cols full) u v| ≤ ((1 : ℕ) : ℤ) := by
    simp [selector, Matrix.one_apply]
    split <;> simp
  have num (u v) : |IP.Lattice.numerator (Normal.block full) u v| ≤ ((1 : ℕ) : ℤ) := by
    have h : (Normal.block full).IsTotallyUnimodular := tu.submatrix _ _
    rw [IP.Lattice.numerator,Matrix.smul_apply,smul_eq_mul,abs_mul]
    rw [← Int.natCast_natAbs,Int.natAbs_sign_of_ne_zero (Normal.nonsingular full)]
    simpa using adjSmall h u v
  simpa [lift] using bound_mul sel num i j

def revise (H : Matrix (Fin r) (Fin n) ℤ) (X : Matrix (Fin n) (Fin m) ℤ) :=
  lift (sameRows H).1 * (independent H * X)

theorem preserve (tu : H.IsTotallyUnimodular) (X : Matrix (Fin n) (Fin m) ℤ) :
    H * revise H X = H * X := by
  ext i j
  have eq : independent H * revise H X = independent H * X := by
    erw [revise,← Matrix.mul_assoc,rightLift (H := independent H) _ (tu.submatrix _ _),Matrix.one_mul]
  apply congrFun (transfer (H := H) (x := (revise H X).col j) (y := X.col j) ?_) i
  rw [← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,eq]

theorem smallRevise (tu : H.IsTotallyUnimodular) {X : Matrix (Fin n) (Fin m) ℤ}
    (bound : ∀ i j, |(H * X) i j| ≤ 2) (i j) :
    |revise H X i j| ≤ ((n * (n * 2) : ℕ) : ℤ) := by
  have rank : (overQ H).rank ≤ n := by simpa using (overQ H).rank_le_card_width
  have h : ∀ i j, |(independent H * X) i j| ≤ ((2 : ℕ) : ℤ) :=
    fun i j ↦ bound (Greedy.order (overQ H) ∅ rfl i) j
  apply (bound_mul (smallLift (sameRows H).1 (tu.submatrix _ _)) h i j).trans
  exact_mod_cast Nat.mul_le_mul rank (Nat.mul_le_mul_right 2 rank)

variable {Ω : Type} {E : Env Ω} {a b c : Ω → ℕ}

theorem prodCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    {D : ∀ i, Matrix (Fin (b i)) (Fin (c i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (B i))) (other : SP E (fun i ↦ .integerMatrix (D i)))
    (size : SP E (fun i ↦ .idx (c i))) :
    SP E (fun i ↦ .integerMatrix (B i * D i)) := by
  have d : SP E (fun i ↦ .mat (overQ (B i))) := data
  have e : SP E (fun i ↦ .mat (overQ (D i))) := other
  exact (d.matrixMul e size).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

theorem liftCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    (size : SP E (fun i ↦ .idx (b i))) (data : SP E (fun i ↦ .integerMatrix (B i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (B i)).row) :
    SP E (fun i ↦ .integerMatrix (lift (full i))) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  have tr := mat.transposed size
  have ids := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have sel : SP E (fun i ↦ .mat (overQ (selector (Normal.cols (full i))))) := by
    refine (size.identityMatrix.pickColumns ids).congr fun i ↦ congrArg Value.mat ?_
    ext a b
    simp [selector,Normal.cols,overQ,Matrix.one_apply]
  have block : SP E (fun i ↦ .mat (overQ (Normal.block (full i)))) := mat.pickColumns ids
  have inv := block.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Normal.nonsingular (full i)))
  exact prodCode sel inv.snd block.len

theorem reviseCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    {X : ∀ i, Matrix (Fin (b i)) (Fin (c i)) ℤ}
    (size : SP E (fun i ↦ .idx (b i))) (cols : SP E (fun i ↦ .idx (c i)))
    (data : SP E (fun i ↦ .integerMatrix (B i))) (other : SP E (fun i ↦ .integerMatrix (X i))) :
    SP E (fun i ↦ .integerMatrix (revise (B i) (X i))) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have h : SP E (fun i ↦ .integerMatrix (independent (B i))) := mat.pickRows ids
  exact prodCode (liftCode size h (fun i ↦ (sameRows _).1)) (prodCode h other cols) cols

end GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open Gain

private theorem mul_stack {m : ℕ} (P : Matrix (Fin t) (Fin n) ℤ)
    (M : Matrix (Fin f) (Fin n) ℤ) (U V : Matrix (Fin n) (Fin m) ℤ)
    (eq : stack P M * U = stack P M * V) : P * U = P * V ∧ M * U = M * V := by
  constructor
  · ext i j
    simpa only [Matrix.mul_apply,stack_left] using congrArg (fun X ↦ X (i.castAdd f) j) eq
  ext i j
  simpa only [Matrix.mul_apply,stack_right] using congrArg (fun X ↦ X (i.natAdd t) j) eq

def heights (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :=
  (Reading.build A t).R * (revise (stack F.Y F.M) F.X)ᵀ

theorem reads (h : OrientedPanel F A) :
    heights F A * (F.back A)ᵀ = 1 ∧ heights F A * F.Mᵀ = 0 := by
  let Z := revise (stack F.Y F.M) F.X
  obtain ⟨ay,am⟩ := mul_stack F.Y F.M Z F.X (preserve (stackTU h) F.X)
  have read : F.back A * Z = Aᵀ := by
    rw [PortMap.Panel.back,Matrix.mul_assoc,ay,← Matrix.mul_assoc]
    exact public_read h
  change (Reading.build A t).R * Zᵀ * _ = _ ∧ (Reading.build A t).R * Zᵀ * _ = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← transpose_mul,← transpose_mul,read,am,
    killed h,transpose_zero,Matrix.mul_zero,transpose_transpose]
  exact ⟨(Reading.inverse A h.2.1 h.2.2.1).1,rfl⟩

theorem smallHeights (h : OrientedPanel F A) (i j) :
    |heights F A i j| ≤ (heightLimit n : ℤ) := by
  have small (l k) : |(Reading.build A t).R l k| ≤ ((1 : ℕ) : ℤ) :=
    (Reading.inverse A h.2.1 h.2.2.1).2 l k
  have sm (l k) : |(revise (stack F.Y F.M) F.X)ᵀ l k| ≤ ((n * (n * 2) : ℕ) : ℤ) :=
    smallRevise (stackTU h) (stackSmall h) k l
  simpa only [heights,heightLimit,one_mul] using bound_mul small sm i j

theorem full (h : OrientedPanel F A) : LinearIndependent ℚ (overQ F.M).row :=
  h.2.2.2.1.comp Sum.inr Sum.inr_injective

private theorem privateTU (h : OrientedPanel F A) : F.M.IsTotallyUnimodular := by
  have eq : F.M = (stack F.Y F.M).submatrix (Fin.natAdd (n*3)) id := by
    ext i j
    rw [submatrix_apply,stack_right]
    rfl
  rw [eq]
  exact (stackTU h).submatrix _ _

private theorem assemble {P C : Matrix (Fin t) (Fin n) ℤ} {M D : Matrix (Fin f) (Fin n) ℤ}
    (cp : C * Pᵀ = 1) (cm : C * Mᵀ = 0) (dp : D * Pᵀ = 0) (dm : D * Mᵀ = 1) :
    stack C D * (stack P M)ᵀ = 1 := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    simpa only [Matrix.mul_apply,transpose_apply,stack_left,Matrix.one_apply,
      Fin.castAdd_inj] using congrArg (fun X ↦ X i j) cp
  · rename_i i j
    have ne : i.castAdd f ≠ j.natAdd t := by intro e; have := congrArg Fin.val e; simp at this; omega
    simpa only [Matrix.mul_apply,transpose_apply,stack_left,stack_right,Matrix.one_apply,
      ite_eq_right ne,Matrix.zero_apply] using congrArg (fun X ↦ X i j) cm
  · rename_i i j
    have ne : i.natAdd t ≠ j.castAdd f := by intro e; have := congrArg Fin.val e; simp at this; omega
    simpa only [Matrix.mul_apply,transpose_apply,stack_left,stack_right,Matrix.one_apply,
      ite_eq_right ne,Matrix.zero_apply] using congrArg (fun X ↦ X i j) dp
  rename_i i j
  simpa only [Matrix.mul_apply,transpose_apply,stack_right,Matrix.one_apply,
    Fin.natAdd_inj] using congrArg (fun X ↦ X i j) dm

def reader (h : OrientedPanel F A) :=
  stack (heights F A) ((lift (full h))ᵀ * (1 - (F.back A)ᵀ * heights F A))

theorem valid (h : OrientedPanel F A) : PanelInverse F A (reader h) := by
  obtain ⟨cp,cm⟩ := reads h
  have left : reader h * (stack (F.back A) F.M)ᵀ = 1 := by
    apply assemble cp cm
    · rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,cp,
        Matrix.mul_one,sub_self,Matrix.mul_zero]
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,cm,Matrix.mul_zero,
      sub_zero,← transpose_mul,rightLift (full h) (privateTU h),transpose_one]
  refine ⟨left,fun i j ↦ ?_,?_⟩
  · rw [reader,stack_left]
    exact smallHeights h i j
  rw [← Reading.readSpace (panelChart F A (reader h)) left, Reading.space,panelChart]
  simp only [transpose_transpose, Complement.stack_space, PortMap.Panel.space, sup_comm]

end GroupOptimization.DeltaModularIP.Shared.Terminals.PanelProof

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Matrix PortMap GroupSFM GroupSFM.Machine Gain
open scoped Classical

namespace PanelProof

variable {Ω : Type} {E : Env Ω} {a b : Ω → ℕ}

theorem transCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (B i))) (size : SP E (fun i ↦ .idx (b i))) :
    SP E (fun i ↦ .integerMatrix (B i)ᵀ) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  exact mat.transposed size

theorem residualCode {B : ∀ i, Matrix (Fin (a i)) (Fin (a i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (B i))) :
    SP E (fun i ↦ .integerMatrix (1 - B i)) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  have one := mat.len.identityMatrix
  have diff : SP E (fun i ↦ .mat (1 - overQ (B i))) := by
    refine mat.len.vec fun _ l j ↦ (mat.len.pull l).vector fun _ t k ↦ ?_
    exact ((((one.pull l).line j).pull t).entry k).subQ
      ((((mat.pull l).line j).pull t).entry k)
  change SP E (fun i ↦ .mat (overQ (1 - B i)))
  refine diff.congr fun i ↦ congrArg Value.mat ?_
  unfold overQ
  rw [Matrix.map_sub, Matrix.map_one _ (map_zero _) (map_one _)]
  exact map_sub _

theorem compile {n t f : Ω → ℕ}
    {F : ∀ i, PortMap.Panel (n i) (n i*3) (f i)}
    {A : ∀ i, Matrix (Fin (n i*3)) (Fin (t i)) ℤ}
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ (F i).encode))
    (out : SP E (fun i ↦ (F i).result (A i))) (ok : ∀ i, OrientedPanel (F i) (A i)) :
    SP E (fun i ↦ (panelChart (F i) (A i) (reader (ok i))).input) := by
  have N : SP E (fun i ↦ .idx (n i * 3)) := data.fst
  have M : SP E (fun i ↦ .integerMatrix (F i).M) := data.snd.fst
  have X : SP E (fun i ↦ .integerMatrix (F i).X) := data.snd.snd.fst
  have Y : SP E (fun i ↦ .integerMatrix (F i).Y) := data.snd.snd.snd
  have P : SP E (fun i ↦ .integerMatrix ((F i).back (A i))) := out.snd.snd
  have atCode : SP E (fun i ↦ .integerMatrix (A i)ᵀ) := out.fst
  have a : SP E (fun i ↦ .integerMatrix (A i)) := by
    simpa only [transpose_transpose] using transCode atCode N
  have build := Reading.buildCode (A := A) atCode.len a
    (fun i r ↦ (Reading.build_sound (ok i).2.1 r).small)
  have re := reviseCode size N (Gain.Complement.concat Y M) X
  have C : SP E (fun i ↦ .integerMatrix (heights (F i) (A i))) :=
    prodCode build (transCode re N) size
  have inv := liftCode size M (fun i ↦ full (ok i))
  have shift := residualCode (prodCode (transCode P size) C size)
  have D := prodCode (transCode inv M.len) shift size
  exact (transCode (Gain.Complement.concat P M) size).both (Gain.Complement.concat C D)

end PanelProof

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Bounded public heights from the supplied numbered panel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Matrix PortMap Shore GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin

theorem PanelInverse.bound {n f t d : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {R : Matrix (Fin (t+f)) (Fin n) ℤ}
    (ok : PanelInverse F A R) {y : Fin n → ℤ} (hy : ∀ j, |y j| ≤ (d : ℤ)) (i : Fin t) :
    |(R *ᵥ y) (i.castAdd f)| ≤ ((n * (heightLimit n * d) : ℕ) : ℤ) := by
  change |∑ j, R (i.castAdd f) j * y j| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (heightLimit n : ℤ) * d := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (ok.small i j) (hy j) (abs_nonneg _) (by positivity)
    _ = _ := by simp

theorem panelChartBits {Ω : Type} {src : Ω → Value} {n f t : Ω → ℕ}
    {S : ∀ i, Shore.Family (n i)} {p : ∀ i, Fin (n i) → ℕ}
    {D : ∀ i, Boards (Domain (S i)) (p i)} {F : ∀ i, PortMap.Panel (n i) (n i*3) (f i)}
    {A : ∀ i, Matrix (Fin (n i*3)) (Fin (t i)) ℤ}
    (seed : BitData src (fun _ ↦ Seed.seed true))
    (input : BitData src (fun i ↦ Shore.data (S i) (D i) (F i) (A i)))
    (ok : ∀ i, OrientedPanel (F i) (A i)) :
    ∃ R : ∀ i, Matrix (Fin (t i + f i)) (Fin (n i)) ℤ,
      BitData src (fun i ↦ (panelChart (F i) (A i) (R i)).input) ∧
      ∀ i, PanelInverse (F i) (A i) (R i) := by
  refine ⟨_,bitData_iff.mpr ?_,fun i ↦ PanelProof.valid (ok i)⟩
  exact Binary.map (bitData_iff.mp seed) (bitData_iff.mp input) fun _ info ↦
    PanelProof.compile info.fst.len info.snd.snd.fst info.snd.snd.snd ok

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! The middle endpoint is the first vertex shared by the two nonzero rows.
A zero row imposes no condition. If no vertex qualifies, the middle is ground. -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

namespace PathProof

open GroupOptimization.DeltaModularIP.Shared.Flow PortLinks

def candidate (B : Trio t) (v : Fin t) :=
  (B 0 v ≠ 0 ∨ B 1 v ≠ 0) ∧
    ∀ w, (B 0 w ≠ 0 → B 0 v ≠ 0) ∧ (B 1 w ≠ 0 → B 1 v ≠ 0)

def chosen (B : Trio t) (v : Fin t) :=
  candidate B v ∧ ∀ w, candidate B w → v ≤ w

def middle (B : Trio t) (v : Fin t) : ℤ :=
  if chosen B v then if B 0 v = 0 then B 1 v else -B 0 v else 0

def positions (B : Trio t) : Trio t :=
  Matrix.of ![B 0 + middle B, middle B, middle B - B 1]

private theorem third {z : Fin t → ℤ} (s : Simple z) {v w : Fin t}
    (ne : v ≠ w) (x : z v ≠ 0) (y : z w ≠ 0) {u : Fin t} (a : u ≠ v) (b : u ≠ w) :
    z u = 0 := by
  have h : ∑ j ∈ ({u,v,w} : Finset _), |z j| ≤ mass z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
  have sm := (ternary s).1
  simp [a,b,ne,abs_eq_max_neg] at h
  omega

private theorem force {x y z : Fin t → ℤ} (sx : Simple x) (sz : Simple z)
    (sum : z = x + y) {v w : Fin t} (ne : v ≠ w) (a : x v ≠ 0) (b : x w ≠ 0) :
    ∃ u, x u ≠ 0 ∧ ∀ l, y l ≠ 0 → y u ≠ 0 := by
  by_cases hv : y v ≠ 0
  · exact ⟨v,a,fun _ _ ↦ hv⟩
  by_cases hw : y w ≠ 0
  · exact ⟨w,b,fun _ _ ↦ hw⟩
  simp only [not_not] at hv hw
  refine ⟨v,a,fun l nz ↦ False.elim ?_⟩
  have lv : l ≠ v := fun e ↦ nz (e.symm ▸ hv)
  have lw : l ≠ w := fun e ↦ nz (e.symm ▸ hw)
  have c := third sx ne a b lv lw
  have d := third sz ne (by simpa [sum,hv]) (by simpa [sum,hw]) lv lw
  exact nz (by simpa [sum,c] using d)

private theorem least {u : Fin t} (hu : candidate B u) : ∃ i, chosen B i := by
  let S := univ.filter (candidate B)
  have h : S.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  exact ⟨S.min' h,(mem_filter.mp (S.min'_mem h)).2,
    fun w hw ↦ S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩

private theorem middle_unique {v w : Fin t} (x : middle B v ≠ 0) (y : middle B w ≠ 0) :
    v = w := by
  have hit (i) (h : middle B i ≠ 0) : chosen B i := by
    by_contra e
    simp [middle,e] at h
  exact le_antisymm ((hit v x).2 w (hit w y).1) ((hit w y).2 v (hit v x).1)

private theorem sign (h : Legal B) (v : Fin t) :
    |middle B v| ≤ 1 ∧
    (chosen B v → B 0 v ≠ 0 → middle B v = -B 0 v) ∧
    (chosen B v → B 1 v ≠ 0 → middle B v = B 1 v) := by
  have x := abs_le.mp ((ternary (h.1 0)).2 v)
  have y := abs_le.mp ((ternary (h.1 1)).2 v)
  have z := abs_le.mp ((ternary (h.1 2)).2 v)
  have e : B 2 v = B 0 v + B 1 v := congrFun h.2 v
  unfold middle
  rw [abs_le]
  by_cases c : chosen B v
  · simp only [c,ite_true,true_implies]
    split <;> omega
  simp [c]

private theorem simple_pos (h : Legal B) (i : Fin 3) :
    (∀ v, |positions B i v| ≤ 1) ∧
    (∀ v w, positions B i v ≠ 0 → positions B i w ≠ 0 → v = w) := by
  have left (v) : B 0 v ≠ 0 → B 0 v + middle B v ≠ 0 → ¬ chosen B v := by
    intro a b c
    exact b (by rw [(sign h v).2.1 c a,add_neg_cancel])
  have right (v) : B 1 v ≠ 0 → middle B v - B 1 v ≠ 0 → ¬ chosen B v := by
    intro a b c
    exact b (sub_eq_zero.mpr ((sign h v).2.2 c a))
  fin_cases i
  · change (∀ v, |B 0 v + middle B v| ≤ 1) ∧
      (∀ v w, B 0 v + middle B v ≠ 0 → B 0 w + middle B w ≠ 0 → v = w)
    by_cases zero : ∀ v, B 0 v = 0
    · simp only [zero,zero_add]
      exact ⟨fun v ↦ (sign h v).1,fun _ _ ↦ middle_unique⟩
    obtain ⟨l,hl⟩ := not_forall.mp zero
    have hit (v) (x : B 0 v + middle B v ≠ 0) : B 0 v ≠ 0 := by
      by_cases hv : chosen B v
      · exact (hv.1.2 l).1 hl
      simpa [middle,hv] using x
    constructor
    · intro v
      by_cases z : B 0 v + middle B v = 0
      · simp [z]
      simpa [middle,left v (hit v z) z] using (ternary (h.1 0)).2 v
    intro v w a b
    by_contra ne
    obtain ⟨u,x,y⟩ := force (h.1 0) (h.1 2) h.2 ne (hit v a) (hit w b)
    obtain ⟨j,hj⟩ := least (B := B) (u := u) ⟨.inl x,fun k ↦ ⟨fun _ ↦ x,y k⟩⟩
    exact (hj.1.2 l).1 hl (third (h.1 0) ne (hit v a) (hit w b)
      (fun eq ↦ left v (hit v a) a (eq ▸ hj)) (fun eq ↦ left w (hit w b) b (eq ▸ hj)))
  · exact ⟨fun v ↦ (sign h v).1,fun _ _ ↦ middle_unique⟩
  change (∀ v, |middle B v - B 1 v| ≤ 1) ∧
    (∀ v w, middle B v - B 1 v ≠ 0 → middle B w - B 1 w ≠ 0 → v = w)
  by_cases zero : ∀ v, B 1 v = 0
  · simp only [zero,sub_zero]
    exact ⟨fun v ↦ (sign h v).1,fun _ _ ↦ middle_unique⟩
  obtain ⟨l,hl⟩ := not_forall.mp zero
  have hit (v) (x : middle B v - B 1 v ≠ 0) : B 1 v ≠ 0 := by
    by_cases hv : chosen B v
    · exact (hv.1.2 l).2 hl
    simpa [middle,hv] using x
  constructor
  · intro v
    by_cases z : middle B v - B 1 v = 0
    · simp [z]
    simpa [middle,right v (hit v z) z] using (ternary (h.1 1)).2 v
  intro v w a b
  by_contra ne
  obtain ⟨u,x,y⟩ := force (h.1 1) (h.1 2) (h.2.trans (add_comm _ _)) ne (hit v a) (hit w b)
  obtain ⟨j,hj⟩ := least (B := B) (u := u) ⟨.inr x,fun k ↦ ⟨y k,fun _ ↦ x⟩⟩
  exact (hj.1.2 l).2 hl (third (h.1 1) ne (hit v a) (hit w b)
    (fun eq ↦ right v (hit v a) a (eq ▸ hj)) (fun eq ↦ right w (hit w b) b (eq ▸ hj)))

theorem endpoint (h : Legal B) (i : Fin 3) : ∃ p, pin p = positions B i := by
  obtain ⟨small,unique⟩ := simple_pos h i
  by_cases z : ∀ v, positions B i v = 0
  · exact ⟨none,(funext z).symm⟩
  obtain ⟨v,hv⟩ := not_forall.mp z
  refine ⟨some (v,decide (positions B i v = 1)),?_⟩
  funext w
  by_cases e : w = v
  · subst w
    have a := abs_le.mp (small v)
    simp [pin,unit,Stable.Box.act]
    split <;> omega
  have hw : positions B i w = 0 := by_contra fun nw ↦ e (unique w v nw hv)
  simp [pin,unit,e,hw]

end PathProof
end GroupOptimization.DeltaModularIP.Shared.Terminals

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

namespace PathProof

open PortLinks

private theorem edges {p : Path t}
    (a : pin (p 0) - pin (p 1) = B 0)
    (b : pin (p 1) - pin (p 2) = B 1)
    (c : pin (p 0) - pin (p 2) = B 2)
    (i j : Fin 3) (ne : i ≠ j) :
    ∃ k, pin (p i) - pin (p j) = B k ∨ pin (p i) - pin (p j) = -B k := by
  fin_cases i <;> fin_cases j
  · exact False.elim (ne rfl)
  · exact ⟨0,.inl a⟩
  · exact ⟨2,.inl c⟩
  · exact ⟨0,.inr ((neg_sub _ _).symm.trans (congrArg Neg.neg a))⟩
  · exact False.elim (ne rfl)
  · exact ⟨1,.inl b⟩
  · exact ⟨2,.inr ((neg_sub _ _).symm.trans (congrArg Neg.neg c))⟩
  · exact ⟨1,.inr ((neg_sub _ _).symm.trans (congrArg Neg.neg b))⟩
  exact False.elim (ne rfl)

private theorem occurrence (p : Path t) (i) (v) (h : pin (p i) v ≠ 0) :
    ∃ j a, p j = some (v,a) := by
  cases e : p i with
  | none => simp [e,pin] at h
  | some l =>
    have eq : v = l.1 := by
      by_contra ne
      simp [e,pin,unit,ne] at h
    exact ⟨i,l.2,by rw [e,eq]⟩

theorem place (h : Legal B) : ∃ p, Placed B p ∧ pathMatrix p = positions B := by
  choose p eq using endpoint h
  have a : pin (p 0) - pin (p 1) = B 0 := by
    rw [eq,eq]
    exact add_sub_cancel_right _ _
  have b : pin (p 1) - pin (p 2) = B 1 := by
    rw [eq,eq]
    exact sub_sub_cancel _ _
  have c : pin (p 0) - pin (p 2) = B 2 := by rw [h.2,← a,← b,sub_add_sub_cancel]
  refine ⟨p,⟨a,b,c,?_,?_,edges a b c⟩,Matrix.ext fun i j ↦ congrFun (eq i) j⟩
  · intro i j v d e x y
    by_cases ij : i = j
    · subst j
      exact congrArg Prod.snd (Option.some.inj (x.symm.trans y))
    obtain ⟨k,hk⟩ := edges a b c i j ij
    have sm : |(pin (p i) - pin (p j)) v| ≤ 1 := by
      rcases hk with hk|hk <;> simpa only [hk,Pi.neg_apply,abs_neg] using (ternary (h.1 k)).2 v
    cases d <;> cases e <;> first | rfl | norm_num [x,y,pin,unit,Stable.Box.act] at sm
  intro v
  constructor
  · intro hv
    obtain ⟨k,hk⟩ := (mem_filter.mp hv).2
    by_contra no
    have zero i : pin (p i) v = 0 := by_contra fun ne ↦ no (occurrence p i v ne)
    fin_cases k
    · exact hk (by erw [← a,Pi.sub_apply,zero,zero,sub_zero])
    · exact hk (by erw [← b,Pi.sub_apply,zero,zero,sub_zero])
    exact hk (by erw [← c,Pi.sub_apply,zero,zero,sub_zero])
  rintro ⟨i,d,hi⟩
  by_contra no
  have z (k) : B k v = 0 := by_contra fun hv ↦ no (mem_filter.mpr ⟨mem_univ v,k,hv⟩)
  have mid : middle B v = 0 := by simp [middle,z]
  have zero : positions B i v = 0 := by fin_cases i <;> simp [positions,z,mid]
  rw [← eq,hi] at zero
  cases d <;> simp [pin,unit,Stable.Box.act] at zero

end PathProof

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

open GroupSFM GroupSFM.Machine

namespace PathProof

variable {Ω : Type} {E : Env Ω} {s : Ω → ℕ} {M : ∀ i, Trio (s i)} {v : ∀ i, Fin (s i)}

private theorem test (data : SP E (fun i ↦ .integerMatrix (M i)))
    (key : SP E (fun i ↦ .idx (v i).val)) (j : Fin 3) :
    SP E (fun i ↦ .bit (decide (M i j (v i) ≠ 0))) := by
  have mat : SP E (fun i ↦ .mat (overQ (M i))) := data
  exact (((mat.line (i := fun _ ↦ j) (Run.const E j.val)).entry key).eqQ
    (Run.zeroQ E)).neg.iff fun i ↦ by simp [overQ]

private theorem candCode (data : SP E (fun i ↦ .integerMatrix (M i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (candidate (M i) (v i)))) := by
  have x := test data key 0
  have y := test data key 1
  have size : SP E (fun i ↦ .idx (s i)) := (data.get (i := fun _ ↦ 0) (Run.zero E)).len
  refine ((x.disj y).conj (size.all (R := fun i w ↦
    (M i 0 w ≠ 0 → M i 0 (v i) ≠ 0) ∧ (M i 1 w ≠ 0 → M i 1 (v i) ≠ 0)) ?_)).iff fun _ ↦ Iff.rfl
  intro _ l k
  have z := test (M := fun i : Steps s ↦ M i.1) (v := fun i ↦ i.2) (data.pull l) k
  exact ((z 0).imp (x.pull l)).conj ((z 1).imp (y.pull l))

private theorem chosenCode (data : SP E (fun i ↦ .integerMatrix (M i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (chosen (M i) (v i)))) := by
  have size : SP E (fun i ↦ .idx (s i)) := (data.get (i := fun _ ↦ 0) (Run.zero E)).len
  refine ((candCode data key).conj (size.all (R := fun i w ↦ candidate (M i) w → v i ≤ w) ?_)).iff fun _ ↦ Iff.rfl
  intro _ l k
  exact ((candCode (M := fun i : Steps s ↦ M i.1) (v := fun i ↦ i.2)
    (data.pull l) k).imp ((key.pull l).le k)).iff fun _ ↦ Iff.rfl

private theorem middleCode (data : SP E (fun i ↦ .integerMatrix (M i))) :
    SP E (fun i ↦ .integerVector (middle (M i))) := by
  have x : SP E (fun i ↦ .integerVector (M i 0)) := data.get (i := fun _ ↦ 0) (Run.zero E)
  have y : SP E (fun i ↦ .integerVector (M i 1)) := data.get (i := fun _ ↦ 1) (Run.one E)
  refine x.len.vector fun F l k ↦ ?_
  have z := chosenCode (M := fun i : Steps s ↦ M i.1) (v := fun i ↦ i.2) (data.pull l) k
  have a := (x.pull l).entry k
  have b := (y.pull l).entry k
  refine (z.ite ((a.eqQ (Run.zeroQ F)).ite b a.negQ) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : chosen (M i.1) i.2 <;> by_cases zero : M i.1 0 i.2 = 0 <;>
    simp [middle,h,zero]

theorem posCode (data : SP E (fun i ↦ .integerMatrix (M i))) :
    SP E (fun i ↦ .integerMatrix (positions (M i))) := by
  have x : SP E (fun i ↦ .integerVector (M i 0)) := data.get (i := fun _ ↦ 0) (Run.zero E)
  have y : SP E (fun i ↦ .integerVector (M i 1)) := data.get (i := fun _ ↦ 1) (Run.one E)
  have z := middleCode data
  have left : SP E (fun i ↦ .integerVector (M i 0 + middle (M i))) := by
    refine x.len.vector fun F l k ↦ ?_
    exact (((x.pull l).entry k).addQ ((z.pull l).entry k)).congr fun i ↦ by simp
  have right : SP E (fun i ↦ .integerVector (middle (M i) - M i 1)) := by
    refine y.len.vector fun F l k ↦ ?_
    exact (((z.pull l).entry k).subQ ((y.pull l).entry k)).congr fun i ↦ by simp
  refine (Run.const E 3).vec fun F l j ↦ ?_
  have a := j.eqFin (j := fun _ ↦ 0) (Run.zero F)
  have b := j.eqFin (j := fun _ ↦ 1) (Run.one F)
  refine (a.ite (left.pull l) (b.ite (z.pull l) (right.pull l))).congr ?_
  rintro ⟨i,u⟩
  fin_cases u <;> simp [positions] <;> rfl

end PathProof

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

open GroupSFM GroupSFM.Machine

theorem pathList :
    ∀ {Ω : Type} {E : Env Ω} {n t : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (n i * 3)) (Fin (t i)) ℤ},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (A i)ᵀ) →
      (∀ i j, Legal (rows (A i) j)) →
      ∃ p : ∀ i, Fin (n i) → Path (t i),
        SP E (fun i ↦ .vec (n i) fun j ↦ .integerMatrix (pathMatrix (p i j))) ∧
        ∀ i j, Placed (rows (A i) j) (p i j) := by
  intro Ω E n t A size data legal
  choose p valid eq using fun i j ↦ PathProof.place (legal i j)
  refine ⟨p,?_,valid⟩
  have src : SP E (fun i ↦ .mat (overQ (A i)ᵀ)) := data
  refine size.vec fun F l key ↦ ?_
  let B (w : Steps n) := rows (A w.1) w.2
  have trio : SP F (fun w ↦ .integerMatrix (B w)) := by
    change SP F (fun w ↦ .mat (overQ (B w)))
    refine (Run.const F 3).vec fun _ h j ↦ (src.len.pull (h.trans l)).vector fun G e v ↦ ?_
    have x := (src.pull ((e.trans h).trans l)).line v
    exact x.entry ((Run.const G 3).packIndex (key.pull (e.trans h)) (j.pull e))
  exact (PathProof.posCode trio).congr fun i ↦ congrArg Value.integerMatrix (eq i.1 i.2).symm

theorem pathMatrix_none {p : Path t} {i : Fin 3} :
    p i = none ↔ pathMatrix p i = 0 := by
  change p i = none ↔ pin (p i) = 0
  cases p i with
  | none => simp [pin]
  | some l =>
    have ne : pin (some l) ≠ 0 := by
      intro e
      have h := congrFun e l.1
      simp [pin,unit,Stable.Box.act] at h
      split at h <;> contradiction
    simp [ne]

theorem pathMatrix_some {p : Path t} {i : Fin 3} {v : Fin t} {s : Bool} :
    p i = some (v,s) ↔ pathMatrix p i v = Stable.Box.act s 1 := by
  change p i = some (v,s) ↔ pin (p i) v = _
  cases p i with
  | none => cases s <;> simp [pin,Stable.Box.act]
  | some l =>
    rcases l with ⟨u,d⟩
    by_cases h : u = v
    · subst u
      cases s <;> cases d <;> simp [pin,unit,Stable.Box.act]
    cases s <;> simp [pin,unit,h,Ne.symm h,Stable.Box.act]

theorem Placed.physical {p : Path t} (ok : Placed B p) {i j : Fin 3}
    {v w : Fin t} {a b : Bool} (x : p i = some (v,a)) (y : p j = some (w,b)) (ne : v ≠ w) :
    ∃ k, unit (v,a) - unit (w,b) = B k ∨ unit (v,a) - unit (w,b) = - B k := by
  have ij : i ≠ j := by
    rintro rfl
    exact ne (congrArg Prod.fst (Option.some.inj (x.symm.trans y)))
  simpa only [x,y,pin] using ok.edge i j ij

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix
open Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow PortLinks
open scoped Classical

variable {t : ℕ} {B : Trio t}

private theorem twice (h : Legal B) {v} (hv : v ∈ active B) :
    (B 0 v ≠ 0 ∧ B 1 v ≠ 0) ∨ (B 0 v ≠ 0 ∧ B 2 v ≠ 0) ∨ (B 1 v ≠ 0 ∧ B 2 v ≠ 0) := by
  have sum : B 2 v = B 0 v + B 1 v := congrFun h.2 v
  obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
  fin_cases i
  · change B 0 v ≠ 0 at hi
    omega
  · change B 1 v ≠ 0 at hi
    omega
  · change B 2 v ≠ 0 at hi
    omega

theorem shared :
    open Module Function in
    open Binary PortMinor PortMap DisplayTree in
    open Shore in
    ∀ {t : ℕ} {B : Trio t}, Legal B → ∀ v ∈ active B, ∀ w ∈ active B,
      ∃ i, B i v ≠ 0 ∧ B i w ≠ 0 := by
  intro t B h v hv w hw
  rcases twice h hv with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases twice h hw with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩
  all_goals first
    | exact ⟨0,by assumption,by assumption⟩
    | exact ⟨1,by assumption,by assumption⟩
    | exact ⟨2,by assumption,by assumption⟩

private theorem sign_cases {η : Fin t → ℤ} (sg : Signs η) (v : Fin t) :
    η v = 1 ∨ η v = -1 := abs_eq_abs.mp (by simpa using sg v)

private theorem pair {z η : Fin t → ℤ} {S : Finset (Fin t)} (hz : Simple z)
    (sg : Signs η) (ok : place S η z) {v w : Fin t} (ne : v ≠ w)
    (hv : z v ≠ 0) (hw : z w ≠ 0) :
    z = delta η v w ∨ z = -delta η v w := by
  obtain ⟨small,one⟩ := ternary hz
  have sv := abs_le.mp (one v)
  have sw := abs_le.mp (one w)
  have other (i : Fin t) (iv : i ≠ v) (iw : i ≠ w) : z i = 0 := by
    have b : ∑ j ∈ ({i,v,w} : Finset _), |z j| ≤ mass z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
    simp [iv,iw,ne,abs_eq_max_neg] at b
    omega
  have two : mass z = 2 := by
    have b : ∑ j ∈ ({v,w} : Finset _), |z j| ≤ mass z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
    simp [ne,abs_eq_max_neg] at b
    omega
  have bal : η v * z v + η w * z w = 0 := by
    calc
      _ = ∑ i ∈ ({v,w} : Finset _), η i * z i := by simp [ne]
      _ = η ⬝ᵥ z := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        simp only [mem_insert,mem_singleton,not_or] at hi
        rw [other i hi.1 hi.2,mul_zero]
      _ = 0 := ok.2 two
  have alt : (z v = η v ∧ z w = -η w) ∨ (z v = -η v ∧ z w = η w) := by
    rcases sign_cases sg v with a|a <;> rcases sign_cases sg w with b|b <;>
      simp only [a,b,one_mul,neg_mul] at bal <;> omega
  rcases alt with ⟨a,b⟩|⟨a,b⟩
  · left
    funext i
    by_cases iv : i = v
    · simp [delta,iv,ne,a]
    by_cases iw : i = w
    · simp [delta,iw,ne.symm,b]
    simp [other i iv iw,delta,iv,iw]
  right
  funext i
  by_cases iv : i = v
  · simp [delta,iv,ne,a]
  by_cases iw : i = w
  · simp [delta,iw,ne.symm,b]
  simp [other i iv iw,delta,iv,iw]

private theorem relative {z η : Fin t → ℤ} {S : Finset (Fin t)} (hz : Simple z)
    (sg : Signs η) (ok : place S η z) {v w : Fin t} (ne : v ≠ w)
    (hv : z v ≠ 0) (hw : z w ≠ 0) :
    z v = z w ↔ η v ≠ η w := by
  rcases pair hz sg ok ne hv hw with rfl|rfl <;>
    simp [delta,ne,ne.symm] <;>
    rcases sign_cases sg v with a|a <;> rcases sign_cases sg w with b|b <;> omega

private theorem normalize (h : Legal B) {η : Fin t → ℤ} {S : Finset (Fin t)}
    (sg : Signs η) (ok : ∀ j, place S η (B j)) {a : Fin t} (ha : a ∈ active B)
    (first : ∀ b ∈ active B, a ≤ b) (v : Fin t) (hv : v ∈ active B) :
    orientation B v = η a * η v := by
  have rel : negative B v ↔ η a ≠ η v := by
    constructor
    · rintro ⟨b,hb,least,ne,j,nz,e⟩
      have ba := le_antisymm (least a ha) (first b hb)
      subst b
      exact (relative (h.1 j) sg (ok j) ne nz (e ▸ nz)).mp e
    intro diff
    have ne : a ≠ v := fun e ↦ diff (congrArg η e)
    obtain ⟨j,u,w⟩ := shared h a ha v hv
    exact ⟨a,ha,first,ne,j,u,(relative (h.1 j) sg (ok j) ne u w).mpr diff⟩
  rw [orientation,rel]
  rcases sign_cases sg a with e|e <;> rcases sign_cases sg v with d|d <;> norm_num [e,d]

theorem assign :
    open Module Function in
    open Binary PortMinor PortMap DisplayTree in
    open Shore in
    ∀ {t : ℕ} {B : Trio t}, Legal B → (active B).card ≤ 3 ∧ Signs (orientation B) ∧
      ∀ j, place (active B) (orientation B) (B j) := by
  intro t B h
  have sum := h.1 2
  rw [h.2] at sum
  obtain ⟨S,η,bound,sg,p,q,r⟩ := polarize _ _ (h.1 _) (h.1 _) sum
  have ok (j) : place S η (B j) := by
    fin_cases j
    · exact p
    · exact q
    exact h.2.symm ▸ r
  have sub : active B ⊆ S := by
    intro v hv
    obtain ⟨j,hj⟩ := (mem_filter.mp hv).2
    exact by_contra fun out ↦ hj ((ok j).1 v out)
  refine ⟨(card_le_card sub).trans bound,fun v ↦ ?_,fun j ↦ ⟨?_,fun two ↦ ?_⟩⟩
  · unfold orientation
    split <;> simp
  · exact fun i hi ↦ by_contra fun ne ↦ hi (mem_filter.mpr ⟨mem_univ _,j,ne⟩)
  have nonempty : (active B).Nonempty := by
    by_contra empty
    have z (i) : B j i = 0 :=
      by_contra fun ne ↦ empty ⟨i,mem_filter.mpr ⟨mem_univ _,j,ne⟩⟩
    simp [mass,z] at two
  let a := (active B).min' nonempty
  have rel := normalize h sg ok (min'_mem _ nonempty) (fun b hb ↦ min'_le _ b hb)
  calc
    _ = η a * (η ⬝ᵥ B j) := by
      rw [dotProduct,dotProduct,mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases e : B j i = 0
      · simp [e]
      rw [rel i (mem_filter.mpr ⟨mem_univ _,j,e⟩),mul_assoc]
    _ = 0 := by rw [(ok j).2 two,mul_zero]

theorem complete :
    open Module Function in
    open Binary PortMinor PortMap DisplayTree in
    open Shore in
    ∀ {t : ℕ} {B : Trio t}, Legal B → ∀ v ∈ active B, ∀ w ∈ active B, v ≠ w →
      ∃ j, B j = delta (orientation B) v w ∨ B j = -delta (orientation B) v w := by
  intro t B h v hv w hw ne
  obtain ⟨j,a,b⟩ := shared h v hv w hw
  obtain ⟨_,sg,ok⟩ := assign h
  exact ⟨j,pair (h.1 j) sg (ok j) ne a b⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # All terminal pairs satisfy the packing bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

theorem pairBound :
    open Circuits in
    ∀ {n t q : ℕ} (A : Matrix (Fin (n*3)) (Fin t) ℤ),
      Stable.Clause.Packing (Gain.Reading.physical A) q → (∀ i, Legal (rows A i)) → bounded (rows A) q := pairBoundOf assign complete

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Restoring each child's columns to their original positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals.ProductReader

open Matrix DisplayTree Replication Gain
open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

open private split_padded from GroupOptimization.DeltaModularIP.Shared.Gain.CoreFind

variable {n r s m : ℕ}

def pad (f : Fin m → Fin n) (A : Matrix (Fin r) (Fin m) ℤ) :=
  A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix f id

private theorem pad_space (S : Set (Fin n)) (e : Fin m ≃ S) (A : Matrix (Fin r) (Fin m) ℤ) :
    Cap.rowSpace (pad (Subtype.val ∘ e) A) =
      Binary.padded S (copies (Cap.rowSpace A) e.symm) := by
  let extend : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x j ↦ if h : j ∈ S then x (e.symm ⟨j,h⟩) else 0
      map_add' := by intro x y; funext j; by_cases h : j ∈ S <;> simp [h]
      map_smul' := by intro a x; funext j; by_cases h : j ∈ S <;> simp [h] }
  have space : Cap.rowSpace (pad (Subtype.val ∘ e) A) = (Cap.rowSpace A).map extend := by
    rw [Cap.rowSpace,Cap.rowSpace,Submodule.map_span,← Set.range_comp]
    congr 2
    funext i j
    by_cases h : j ∈ S
    · have key (k : Fin m) : (e k).val = j ↔ k = e.symm ⟨j,h⟩ :=
        (Subtype.ext_iff (a1 := e k) (a2 := ⟨j,h⟩)).symm.trans e.eq_symm_apply.symm
      simp [pad,Matrix.mul_apply,Matrix.one_apply,key,extend,h]
    have off (k : Fin m) : (e k).val ≠ j := fun eq ↦ h (eq ▸ (e k).property)
    simp [pad,Matrix.mul_apply,off,extend,h]
  rw [space]
  ext x
  rw [Binary.padded,Binary.mem_cutSum,Submodule.mem_bot,mem_copies]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy,?_⟩,?_⟩
    · funext j
      simp [extend]
    funext j
    simp [extend,show j.val ∉ S from j.property]
  rintro ⟨⟨y,hy,he⟩,hz⟩
  refine ⟨y,hy,?_⟩
  funext j
  by_cases h : j ∈ S
  · simpa [extend,h] using congrFun he ⟨j,h⟩
  simpa [extend,h] using (congrFun hz ⟨j,h⟩).symm

def restore (X : Finset (Fin n)) (A : Matrix (Fin r) (Fin X.card) ℤ)
    (B : Matrix (Fin s) (Fin Xᶜ.card) ℤ) :=
  stack (pad (X.orderEmbOfFin rfl) A) (pad (Xᶜ.orderEmbOfFin rfl) B)

theorem restore_space (X : Finset (Fin n)) (A : Matrix (Fin r) (Fin X.card) ℤ)
    (B : Matrix (Fin s) (Fin Xᶜ.card) ℤ) :
    Cap.rowSpace (restore X A B) = assemble X (Cap.rowSpace A) (Cap.rowSpace B) := by
  rw [restore,Complement.stack_space,assemble,← split_padded]
  exact congrArg₂ (· ⊔ ·) (pad_space _ (X.orderIsoOfFin rfl).toEquiv A)
    (pad_space _ (outside X) B)

section

variable {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {X : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (X i).card) ℤ}

theorem padCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (data : Binary src (fun i ↦ .integerMatrix (A i))) :
    Binary src (fun i ↦ .integerMatrix (pad ((X i).orderEmbOfFin rfl) (A i))) := by
  refine Binary.map seed (mask.pair data) fun E g ↦ ?_
  have mat : SP E (fun i ↦ .mat (overQ (A i))) := g.snd
  have ids := g.fst.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  have sel := g.fst.len.identityMatrix.pickRows ids
  refine (mat.matrixMul sel g.fst.len).congr fun i ↦ ?_
  change Value.mat _ = Value.mat (overQ (pad _ (A i)))
  apply congrArg Value.mat
  rw [pad,overQ,overQ,Matrix.map_mul]
  congr 1
  ext a b
  simp [Matrix.one_apply]

end

end GroupOptimization.DeltaModularIP.Shared.Terminals.ProductReader

end

/-! # Reading generators recursively from the two child encodings -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset DisplayTree GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates
open scoped Classical

namespace ProductReader

variable {P : Gain.Encoding}

private def answer {n : ℕ} (L : Rational n) (y : Value) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) ℤ), y = .integerMatrix A ∧ Cap.rowSpace A = L

private theorem collect {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : ∀ i, Rational (n i)}
    (run : Procedure src (fun i ↦ answer (X i))) :
    ∃ (r : Ω → ℕ) (A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      BitData src (fun i ↦ .integerMatrix (A i)) ∧ ∀ i, Cap.rowSpace (A i) = X i := by
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp run
  choose r A eq rows using ok
  exact ⟨r,A,bitData_iff.mpr (code.congr eq),rows⟩

theorem readLeaf (run : Readable P) : Readable (leaf P) := by
  intro Ω src n L z units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  have test : Binary src (fun i ↦ .bit (decide (0 < n i))) :=
    Binary.map seed size fun E d ↦ (Run.zero E).lt d
  apply collect
  refine Procedure.branch test ?_ ?_
  · let π := fun i : {i // 0 < n i} ↦ i.val
    have live (i : {i // 0 < n i}) : ∃ v, P (n (π i)) (L (π i)) v ∧
        z (π i) = .pair (.bit false) v :=
      (ok (π i)).resolve_left fun h ↦ Nat.ne_of_gt i.property h.1
    choose v hv eq using live
    obtain ⟨r,A,code,space⟩ := run (z := v) (X := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((raw.pull π).congr eq).snd) hv
    exact (bitData_iff.mp code).result fun i ↦ ⟨r i,A i,rfl,space i⟩
  let Z := fun i ↦ (0 : Matrix (Fin 0) (Fin (n i)) ℤ)
  have zero : Binary src (fun i ↦ .integerMatrix (Z i)) := by
    refine Binary.map seed size fun E d ↦ (Run.zero E).vec fun _ l _ ↦ ?_
    exact (d.pull l).vector fun F _ _ ↦ Run.zeroQ F
  refine (zero.pull Subtype.val).result fun i ↦ ⟨0,Z i.val,rfl,?_⟩
  have bot : L i.val = ⊥ := by
    refine eq_bot_iff.mpr fun x _ ↦ funext fun j ↦ ?_
    exact (i.property (Nat.zero_lt_of_lt j.isLt)).elim
  simp [bot,Z,Cap.rowSpace]

private structure Fork (P : Gain.Encoding) (h : ℕ) {n : ℕ} (L : Rational n) where
  X : Finset (Fin n)
  V : Rational X.card
  Y : Rational Xᶜ.card
  l : Value
  r : Value
  eq : L = assemble X V Y
  left : products P h _ V l
  right : products P h _ Y r

theorem readStep (run : Readable P) (h : ℕ) (ih : Readable (products P h)) :
    Readable (products P (h+1)) := by
  intro Ω src n L z units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  let A := fun i ↦ {v : Value // leaf P _ (L i) (.pair (.bit false) v)}
  let B := fun i ↦ Fork P h (L i)
  apply collect
  refine Gain.tagged (A := A) (B := B) (fun _ v ↦ v.val)
    (fun _ w ↦ .pair (.mask w.X) (.pair w.l w.r)) raw ?_ ?_ ?_
  · intro i
    rcases ok i with leafOK | ⟨X,V,Y,l,r,eq,left,right,ans⟩
    · rcases leafOK with ⟨zero,eq⟩ | ⟨v,hv,eq⟩
      · exact .inl ⟨⟨.bit false,.inl ⟨zero,rfl⟩⟩,eq⟩
      exact .inl ⟨⟨v,.inr ⟨v,hv,rfl⟩⟩,eq⟩
    exact .inr ⟨⟨X,V,Y,l,r,eq,left,right⟩,ans⟩
  · intro Ξ π v code
    have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
    obtain ⟨r,H,out,space⟩ := readLeaf run (X := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((no.pull π).pair code)) (fun i ↦ (v i).property)
    exact (bitData_iff.mp out).result fun i ↦ ⟨r i,H i,rfl,space i⟩
  intro Ξ π w code
  have other : Binary (fun i ↦ src (π i)) (fun i ↦ .mask (w i).Xᶜ) := by
    refine Binary.map (seed.pull π) code.fst fun _ g ↦ g.len.mask fun _ l j ↦ ?_
    exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  have leftSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).X.card) :=
    Binary.map (seed.pull π) code.fst fun _ g ↦ g.card
  have rightSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).Xᶜ.card) :=
    Binary.map (seed.pull π) other fun _ g ↦ g.card
  have shared := bitData_iff.mpr (seed.pull π)
  obtain ⟨r,H,cH,sH⟩ := ih (X := fun i ↦ (w i).V) shared (bitData_iff.mpr leftSize)
    (bitData_iff.mpr code.snd.fst) (fun i ↦ (w i).left)
  obtain ⟨s,K,cK,sK⟩ := ih (X := fun i ↦ (w i).Y) shared (bitData_iff.mpr rightSize)
    (bitData_iff.mpr code.snd.snd) (fun i ↦ (w i).right)
  have out := Gain.stackCode (seed.pull π)
    (padCode (seed.pull π) code.fst (bitData_iff.mp cH))
    (padCode (seed.pull π) other (bitData_iff.mp cK))
  refine out.result fun i ↦ ⟨_,restore (w i).X (H i) (K i),rfl,?_⟩
  rw [restore_space,sH,sK]
  exact (w i).eq.symm

end ProductReader

theorem readProducts :
    ∀ E h, Readable E → Readable (products E h) := by
  intro P h run
  induction h with
  | zero => exact ProductReader.readLeaf run
  | succ h ih => exact ProductReader.readStep run h ih

end GroupOptimization.DeltaModularIP.Shared.Terminals

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open RecoverRegular
open scoped Classical

open private register_size from GroupOptimization.DeltaModularIP.Shared.Pricing.Size

private theorem requestTime {Ω : Type} {N s n : Ω → ℕ} {b : ℕ}
    {M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (rows : Time N s) (cols : Time N n) (bound : ∀ i j k, |M i j k| ≤ (b : ℤ)) :
    Time N (fun i ↦ size (Gain.matrixRequest (M i) (.bit false))) := by
  have row := (cols.add cols).add (.const 1)
  have words : Time N (fun i ↦ (Value.integerMatrix (M i)).words) := by
    simp only [Value.integerMatrix, Value.words, Value.integerVector, Value.rats_words,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((rows.mul row).add rows).add (.const 1)
  have mat : Time N (fun i ↦ size (.integerMatrix (M i))) :=
    words.add ((Small.const (b.size + 2)).mono fun i ↦
      Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ register_size (bound i j k))
  exact PathSize.pair (.const _) (PathSize.pair (PathSize.idx cols)
    (PathSize.pair mat (.const _)))

private theorem convert (small : (
    open Finset Matrix Module Function in
    open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    open PortLinks Shore in
    ∀ D {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ RecoverRegular.capSource (H i)) →
      (∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) →
      ∃ (s : Ω → ℕ) (M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
        SP E (fun i ↦ RecoverRegular.capSource (M i)) ∧
        ∀ i, s i ≤ n i ∧ LinearIndependent ℚ (overQ (M i)).row ∧
          (∀ j k, |M i j k| ≤ (D.factorial * D : ℕ)) ∧ Cap.rowSpace (M i) = Cap.rowSpace (H i))) {D a : ℕ} {P : Gain.Encoding}
    (bits : Gain.ConvertAt (Gain.closeDisplay a) P D)
    {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (arg : Act E (fun i ↦ capSource (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) (near : ∀ i, d₂ (Cap.rowSpace (H i)) ≤ a) :
    Computes E (fun i ↦ P (n i) (Cap.rowSpace (H i))) := by
  have reduced : Computes E (fun i y ↦
      ∃ (s : ℕ) (M : Matrix (Fin s) (Fin (n i)) ℤ),
        y = capSource M ∧ s ≤ n i ∧ LinearIndependent ℚ (overQ M).row ∧
        (∀ j k, |M j k| ≤ (D.factorial * D : ℕ)) ∧ Cap.rowSpace M = Cap.rowSpace (H i)) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun _ data ↦ ?_
    obtain ⟨s,M,code,ok⟩ := small D (H := H) data cap
    exact ⟨_,code,fun i ↦ ⟨s i,M i,rfl,ok i⟩⟩
  obtain ⟨_,code,ok⟩ := reduced
  choose s M eq dim indep bound same using ok
  have data := actCongr code eq
  have input : Act E (fun i ↦ Gain.matrixRequest (M i) (.bit false)) :=
    data.fst.pair (data.snd.fst.pair (data.snd.snd.pair (Act.bool arg.fst.fst false)))
  have cols := indexBound arg.snd.fst
  have scale := requestTime (M := M) (cols.mono dim) cols bound
  obtain ⟨q,d,e,run⟩ := bits
  refine subroutine (q := q) (d := d) (e := e) input scale fun i ↦ ?_
  rw [← same i]
  exact run (M i) (.bit false) (indep i) (by rw [same]; exact cap i)
    (by rw [same]; exact near i)

private structure Task (D a : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.rho (Cap.rowSpace H) ≤ D
  near : d₂ (Cap.rowSpace H) ≤ a

variable {D a : ℕ}

private def Task.dim (i : Task D a) := i.r + i.n
private def Task.src (i : Task D a) := capSource i.H

private theorem Task.words : Time (@Task.dim D a) (fun i ↦ i.src.words) := by
  have r : Time (@Task.dim D a) Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have n : Time (@Task.dim D a) Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  simp only [Task.src,capSource,OddPivot.input,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)

theorem strongOfBitsOf (small : (
    open Finset Matrix Module Function in
    open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    open PortLinks Shore in
    ∀ D {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ RecoverRegular.capSource (H i)) →
      (∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) →
      ∃ (s : Ω → ℕ) (M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
        SP E (fun i ↦ RecoverRegular.capSource (M i)) ∧
        ∀ i, s i ≤ n i ∧ LinearIndependent ℚ (overQ (M i)).row ∧
          (∀ j k, |M i j k| ≤ (D.factorial * D : ℕ)) ∧ Cap.rowSpace (M i) = Cap.rowSpace (H i))) :
    open Finset Matrix Module Function in
    open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    open PortLinks Shore in
    ∀ D a (P : Gain.Encoding), Gain.ConvertAt (Gain.closeDisplay a) P D → Strong D a P := by
  intro D a P bits
  let E := Certificates.make (@Task.dim D a) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := convert small bits (H := @Task.H D a) arg Task.cap Task.near
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.dim D a) (src := Task.src)
    (h := Task.words) (accept := fun i ↦ P i.n (Cap.rowSpace i.H)) data ok
  exact ⟨q,d,e,fun {_ _} H cap near ↦ run ⟨_,_,H,cap,near⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # Bounded generators from a greedy row basis

Select independent rows, then normalize a greedy column basis to a
factorial multiple of the identity. Exact division lets the machine
return the rational calculation directly as integral entries.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP RecoverRegular
open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

theorem shorten :
    open Finset Module Function in
    open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow in
    open PortLinks Shore in
    open scoped Classical in
    ∀ D {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ RecoverRegular.capSource (H i)) →
      (∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) →
      ∃ (s : Ω → ℕ) (M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
        SP E (fun i ↦ RecoverRegular.capSource (M i)) ∧
        ∀ i, s i ≤ n i ∧ LinearIndependent ℚ (overQ (M i)).row ∧
          (∀ j k, |M i j k| ≤ (D.factorial * D : ℕ)) ∧ Cap.rowSpace (M i) = Cap.rowSpace (H i) := by
  intro D Ω E r n H data cap
  have full (i) : LinearIndependent ℚ (overQ (independent (H i))).row :=
    (sameRows (H i)).1
  have bound (i) : Cap.AtMost (Cap.rowSpace (independent (H i))) D := by
    rw [(sameRows _).2]
    exact Cap.rho_le_iff.mp (cap i)
  refine ⟨fun i ↦ (overQ (H i)).rank,fun i ↦ Normal.matrix D (full i),?_,fun i ↦ ?_⟩
  · have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd.snd
    have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
    have basis : SP E (fun i ↦ .mat (overQ (independent (H i)))) := mat.pickRows ids
    have tr := basis.transposed data.snd.fst
    have order := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
    have pivot : SP E (fun i ↦ .mat (overQ (Normal.block (full i)))) := basis.pickColumns order
    have inv := pivot.invertQ fun i ↦ (Normal.unit (full i)).ne_zero
    have scaled := (inv.matrixMul basis data.snd.fst).matrixScale (Run.const E D.factorial).castQ
    exact data.fst.both (data.snd.fst.both (scaled.congr fun i ↦
      congrArg Value.mat (Normal.matrix_cast (full i) (bound i)).symm))
  have pres := Normal.presentation (full i) (bound i)
  exact ⟨(rank_le_card_width _).trans (Fintype.card_fin _).le,pres.1,
    Normal.matrix_bound (full i) (bound i),pres.2.trans (sameRows (H i)).2⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # A nearby readable display needs no additional input basis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates
open RecoverRegular
open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

theorem recoverBasis :
    ∀ (E : Gain.Encoding), Readable E → ∀ D C k,
      Gain.ConvertAt (around E C k) (Gain.nearby false E C k) D := by
  intro E read D C k
  apply Gain.Cut.compile
  let Ω := Gain.Cut.Source (around E C k) D
  let src := fun i : Ω ↦ i.input
  have arg : Binary src src := Act.arg _ rfl
  choose R given cap near using fun i : Ω ↦ i.valid
  obtain ⟨r,A,code,eq⟩ := read (n := fun i : Ω ↦ i.n) (X := R) (z := fun i ↦ i.z)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr arg.snd.snd.snd) given
  have rows : Binary src (fun i ↦ .integerMatrix (independent (A i))) := by
    refine Binary.map arg.fst (bitData_iff.mp code) fun F data ↦ ?_
    have mat : SP F (fun i ↦ .mat (overQ (A i))) := data
    exact mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl))
  refine (rows.pair arg.snd.snd.snd).result fun i ↦ ?_
  let B : Gain.Block i.n := ⟨_,independent (A i),i.z⟩
  have span : Cap.rowSpace B.T = R i := (sameRows _).2.trans (eq i)
  exact ⟨B,rfl,⟨(sameRows _).1,span.symm ▸ cap i,by rw [span]; exact given i⟩,
    by rw [span]; exact near i,by simp⟩

theorem neighborhood :
    ∀ (E : Gain.Encoding), Readable E → divisible E → priced E →
      ∀ D C k g, 0 < C → D ≤ C → Gain.BasePricingAt (around E C k) D g := by
  intro E read split price D C k g pos le
  have solve := Gain.displayTransfer E (fun n X ↦ ∃ z, E n X z) C pos
    (fun _ _ z ok ↦ ⟨z,ok⟩) split (price C pos) g k
  exact Gain.convertPricing _ _ _ _ (recoverBasis _ read D C k)
    (Gain.useNearby _ _ _ _ _ le solve)

end GroupOptimization.DeltaModularIP.Shared.Terminals

end
