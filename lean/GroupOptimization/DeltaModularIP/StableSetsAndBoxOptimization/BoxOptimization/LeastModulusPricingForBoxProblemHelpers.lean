import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndSmallEquations
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.BoxOptimizationOnWholeSpace
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.SplittingInTheoremCHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.InterpolationFromSplitting

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)
open leastModulusForAffinePricing_aux_data

/-- Corollary 1.4. Implement every request by an oracle-free program on the
returned data, group labels, slice index and query. Charge packing and execution
and count one optimization exactly for a linear objective on a relaxation. -/
def Slices.chargedRequest (S : Slices n) (B : Box n) (R : RationalSpace (Fin n))
    (i : Fin S.count) (solve : Program) (query : Value) (cost : Cost)
    (reply : Value) : Prop :=
  ∃ (opt : Bool) (run : Cost), PricingRequest (S.X B R i) S.F (S.t i) opt query reply ∧
    solve.Exec (start (.pair S.output (.pair B.labels.input (.pair (.idx i.val) query))))
      run reply ∧ run.calls = 0 ∧
    cost = ((S.argumentCost B i query).join run).join
      { Cost.answer query reply with calls := if opt then 1 else 0 }

namespace leastModulusPricingForBoxProblem_aux_data

open Finset

/-- Count the possible levels using intervals around the image of the lower
corner. The location of the box does not enter the bound. -/
theorem leastModulusPricingForBoxProblem_aux_levels (F : Matrix (Fin k) (Fin n) ℤ)
    {d W : ℕ} (short : ∀ i j, (F i j).natAbs ≤ d) {l u : Fin n → ℤ}
    (width : ∀ i, u i - l i ≤ (W : ℤ)) (X : Set (Fin n → ℤ)) (sub : X ⊆ Set.Icc l u) :
    (F.mulVec '' X).ncard ≤ (2 * (n * (d * W)) + 1)^k := by
  let r := n * (d * W)
  let a := F *ᵥ l
  let lo := fun i ↦ a i - (r : ℤ)
  let hi := fun i ↦ a i + (r : ℤ)
  have range : F.mulVec '' X ⊆ (Finset.Icc lo hi : Finset (Fin k → ℤ)) := by
    rintro _ ⟨x, hx, rfl⟩
    have each (i : Fin k) : |(F *ᵥ x) i - a i| ≤ (r : ℤ) := by
      change |(F *ᵥ x - F *ᵥ l) i| ≤ _
      rw [← mulVec_sub, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin n, (d : ℤ) * W := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr ((sub hx).1 j))]
          have bd : |F i j| ≤ (d : ℤ) := by
            rw [← Int.natCast_natAbs]
            exact_mod_cast short i j
          exact mul_le_mul bd (sub_le_sub_right ((sub hx).2 j) _ |>.trans (width j))
            (sub_nonneg.mpr ((sub hx).1 j)) (by positivity)
        _ = _ := by simp [r]
    apply Finset.mem_Icc.mpr
    constructor
    · intro i
      change a i - r ≤ (F *ᵥ x) i
      linarith only [(abs_le.mp (each i)).1]
    · intro i
      change (F *ᵥ x) i ≤ a i + r
      linarith only [(abs_le.mp (each i)).2]
  refine (Set.ncard_le_ncard range).trans ?_
  rw [Set.ncard_coe_finset, Pi.card_Icc]
  have size (i) : (Finset.Icc (lo i) (hi i)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    unfold lo hi
    omega
  simp [size, r]

/-- Remove the constant term of the refined profit before applying the
minimizing version of interpolation. -/
theorem leastModulusPricingForBoxProblem_aux_mixtures {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (B : ℕ) (split : SplittingBound (kerZ T) F B)
    (γ : (Fin n → ℤ) →+ G) (r : G) (b : Fin m → ℤ) (t : Fin k → ℤ) (l u p : Fin n → ℤ) :
    ExactMixtures (labelledBox T b γ r l u) F t (refinedProfit p l u)
      (2 * (k + 1) * scaledBound G B) := by
  let Q := 2 + ∑ i, (u i - l i)
  let c : Fin n → ℤ := fun i ↦ -(Q^n * p i + Q^i.val)
  let C := 1 - Q^n * (∑ i, min (p i * l i) (p i * u i)) - ∑ i, Q^i.val * l i
  have aff (y : Fin n → ℤ) : (refinedProfit p l u y : ℝ) = C - ((c ⬝ᵥ y : ℤ) : ℝ) := by
    norm_cast
    unfold refinedProfit
    change 1 + Q^n * _ + (∑ i : Fin n, Q^i.val * (y i - l i)) = _
    simp only [C, c, dotProduct, mul_sub, neg_mul, add_mul, mul_assoc,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  intro j x w mix
  obtain ⟨y, hy, ht, hc⟩ := interpolationFromSplitting T F B split γ
    (2 * (k + 1)) le_rfl l u b t r c x w mix
  refine ⟨y, ⟨hy.1, ht⟩, ?_⟩
  simp_rw [aff, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mix.2.1, one_mul]
  exact sub_le_sub_left hc _

namespace leastModulusPricingForBoxProblem_aux_relaxation

open Shared GroupConstrainedIP.Certificates boxOptimizationOnWholeSpace_aux_program

section

variable {n k : ℕ}

theorem within (l u x : Fin n → ℤ) :
    IP.Within (some ∘ l) (some ∘ u) x ↔ l ≤ x ∧ x ≤ u := by
  simp [IP.Within, Pi.le_def]

end

variable {Ω : Type 1} {E : Env Ω} {x : Ω → Value}

variable {n m k : Ω → ℕ}

private theorem endpoints (unit : Fast E (fun _ ↦ Seed.seed true))
    {l : ∀ i, Fin (n i) → ℤ} (hl : Fast E (fun i ↦ .integerVector (l i))) :
    Fast E (fun i ↦ .vec (n i) fun j ↦ Box.endpoint (some (l i j))) := by
  refine Fast.sp unit hl fun _ a ↦ a.len.vec fun D r j ↦ ?_
  exact (Run.yes D).both ((a.pull r).get (i := fun i ↦ i.2) j)

theorem whole {g q : ℕ} (hg : 1 ≤ g)
    (S : ∀ i, TUBlocks (n i)) (use : Ω → Bool) (B : ∀ i, Box (n i))
    (l u : ∀ i, Fin (n i) → ℤ) (hS : ∀ i, (S i).System)
    (pack : ∀ i, (S i).linkGraph.PackingAtMost q)
    (bound : ∀ i, (B i).labels.m ≤ g)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (sys : Fast E (fun i ↦ (S i).input)) (bit : Fast E (fun i ↦ .bit (use i)))
    (base : Fast E (fun i ↦ .fractions (B i).y₀))
    (lo : Fast E (fun i ↦ .integerVector (l i))) (hi : Fast E (fun i ↦ .integerVector (u i)))
    (profit : Fast E (fun i ↦ .integerVector (B i).profit))
    (labels : Fast E (fun i ↦ (B i).labels.input)) :
    let box := fun i ↦ { B i with lower := some ∘ l i, upper := some ∘ u i }
    Solves E (fun i ↦ MaxReply {x | (box i).Feasible ((S i).space (use i)) x} (B i).profit) := by
  intro box
  have mask : Fast E (fun i ↦ (S i).terminalMask) := by
    refine Fast.sp unit sys fun _ a ↦ ?_
    let v := a.snd.snd.snd
    refine v.len.vec fun D r j ↦ ?_
    have row := ((v.pull r).get (i := fun i ↦ i.2) j).snd.snd
    exact row.len.vec fun _ l k ↦ ((row.pull l).get (i := fun i ↦ i.2) k).fst
  have finite : Fast E (fun i ↦ (box i).boundMask) := by
    refine Fast.sp unit lo fun _ a ↦ a.len.vec fun D _ _ ↦ ?_
    exact (Run.yes D).both (Run.yes D)
  have input : Fast E (fun i ↦ start (wholeSpaceInput (S i) (use i) (box i))) :=
    unit.pair ((mask.pair sys).pair (bit.pair (finite.pair
      (base.pair ((endpoints unit lo).pair ((endpoints unit hi).pair (profit.pair labels)))))))
  have time : Time E.N (fun i ↦ n i + (S i).m + (S i).v + (S i).t) := by
    refine sys.fit.1.mono fun i ↦ ?_
    simp only [TUBlocks.input, Value.words, Value.integerMatrix]
    omega
  have comp i : ComponentPacking (S i).linkGraph q := by
    intro _
    rintro ⟨C,hc,pw⟩
    exact pack i ⟨C,fun j ↦ (hc j).1,pw⟩
  obtain ⟨p,d,e,run⟩ := boxOptimizationOnWholeSpace g q hg
  obtain ⟨out,ho,ok⟩ := input.call time fun i ↦ run (S i) (use i) (box i) (hS i) (comp i) (bound i)
  exact boxOptimizationOnWholeSpace_aux_tables.finiteAnswer (B := B) (l := l) (u := u)
    (L := fun i ↦ (S i).space (use i)) unit ⟨out,ho,ok⟩

end leastModulusPricingForBoxProblem_aux_relaxation

namespace leastModulusPricingForBoxProblem_aux_estimates

open GroupConstrainedIP.Certificates boxOptimizationOnWholeSpace_aux_program
open Shared splittingInTheoremC_aux_data

variable {D : ℕ}

namespace Split

open leastModulusPricingForBoxProblem_aux_relaxation

variable (S : Slices n) (B : Box n) (i : Fin S.count)

variable {S} {r : Fin S.blocks.count → ℕ} (f : (Σ j, Fin (r j)) ≃ Fin S.k)
    (F : ∀ j, Matrix (Fin (r j)) (Fin (S.blocks.size j)) ℤ)

open private StarCode.appendRow StarCode.rank_test from GroupOptimization.DeltaModularIP.Shared.StarCode.StarMachine

variable {Ω : Type 1} {E : Env Ω}

theorem leCode {n : Ω → ℕ} {x y : ∀ i, Fin (n i) → ℤ}
    (hx : SP E (fun i ↦ .integerVector (x i))) (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i ≤ y i))) := by
  refine (hx.len.all (R := fun i j ↦ x i j ≤ y i j) ?_).iff fun _ ↦ Iff.rfl
  intro D r j
  exact (((hx.pull r).entry j).leQ ((hy.pull r).entry j)).iff fun _ ↦ Int.cast_le

end Split

namespace Dual

variable {Ω : Type 1} {E : Env Ω} {n m k : Ω → ℕ}

theorem dim_le {n : ℕ} (L : RationalSpace (Fin n)) : finrank ℚ L ≤ n := by
  simpa using L.finrank_le

theorem countCols {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (mat : Fast E (fun i ↦ .integerMatrix (A i)))
    (small : ∀ i, m i ≤ n i) : Fast E (fun i ↦ .idx (m i)) := by
  let C := fun i ↦ 0 < n i
  refine Fast.branch (C := C) (Fast.sp unit mat fun D a ↦ (Run.zero D).lt a.len) ?_ ?_
  · refine Fast.sp (unit.on C) (mat.on C) fun D a ↦ ?_
    exact (a.get (i := fun i ↦ ⟨0,i.2⟩) (Run.zero D)).len
  · refine Fast.sp (unit.on _) (mat.on _) fun D _ ↦ (Run.zero D).congr fun i ↦ ?_
    have hi : ¬ 0 < n i.val := i.2
    have := small i.val
    rw [show m i.val = 0 by omega]

theorem transpose {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (mat : Fast E (fun i ↦ .integerMatrix (A i)))
    (cols : Fast E (fun i ↦ .idx (m i))) : Fast E (fun i ↦ .integerMatrix (A i)ᵀ) :=
  Fast.sp unit (mat.pair cols) fun _ a ↦ GroupConstrainedIP.Intervals.transposeCode a.fst a.snd

def dualRep {n : ℕ} (S : TUBlocks n) (use : Bool) : Presentation n (S.m + S.v) :=
  if use then .basis (stack S.M S.P)ᵀ else .equations (stack S.M S.P)

theorem dualRep_ok {n : ℕ} (S : TUBlocks n) (use : Bool) (hi : S.Independent) :
    (dualRep S use).Describes (dual (S.space use)) := by
  let f : Fin (S.m + S.v) ≃ Fin S.m ⊕ Fin S.v := finSumFinEquiv.symm
  have eq : stack S.M S.P = (S.M.fromRows S.P).submatrix f id := by
    ext i j
    obtain ⟨i,rfl⟩ := f.symm.surjective i
    rw [submatrix_apply, Equiv.apply_symm_apply]
    cases i <;> simp [f]
  have rowEq : row (stack S.M S.P) = row (S.M.fromRows S.P) := by
    rw [eq]
    exact congrArg (Submodule.span ℚ)
      (f.surjective.range_comp (overQ (S.M.fromRows S.P)).row)
  have kerEq : kernel (stack S.M S.P) = kernel (S.M.fromRows S.P) := by
    rw [eq]
    ext x
    simp only [kernel, LinearMap.mem_ker, mulVecLin_apply, funext_iff]
    exact ⟨fun hx i ↦ by obtain ⟨j,rfl⟩ := f.surjective i; exact hx j, fun hx i ↦ hx (f i)⟩
  have perp : dual (row (stack S.M S.P)) = kernel (stack S.M S.P) := Cap.dual_rowSpace _
  cases use with
  | false =>
    change kernel (stack S.M S.P) = dual (row (S.M.fromRows S.P))
    rw [← rowEq,perp]
  | true =>
    change IntegralBasis (stack S.M S.P)ᵀ (dual (kernel (S.M.fromRows S.P)))
    rw [← kerEq, ← perp, dual_eq, dual_eq, Binary.dual_dual, integralBasis_iff,
      transpose_transpose]
    refine ⟨?_, rfl⟩
    rw [eq]
    exact hi.comp f f.injective

theorem dualRep_code {S : ∀ i, TUBlocks (n i)} {use : Ω → Bool}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (sys : Fast E (fun i ↦ (S i).input)) (bit : Fast E (fun i ↦ .bit (use i))) :
    Fast E (fun i ↦ (dualRep (S i) (use i)).input) := by
  have mat : Fast E (fun i ↦ .integerMatrix (stack (S i).M (S i).P)) :=
    Fast.sp unit sys fun _ a ↦ stackProgram a.snd.fst a.snd.snd.fst
  have rows := Fast.sp unit mat fun _ a ↦ a.len
  have trans := transpose unit mat sys.fst
  refine Fast.branch (C := fun i ↦ use i = true) (bit.congr fun _ ↦ by simp) ?_ ?_
  · exact (bit.pair (rows.pair trans)).on _ |>.congr fun i ↦ by
      simp [dualRep,i.property,Presentation.input]
  · exact (bit.pair (rows.pair mat)).on _ |>.congr fun i ↦ by
      simp [dualRep,Bool.eq_false_iff.mpr i.property,Presentation.input]

variable {D g h q : ℕ}

theorem basisCode (hD : 1 ≤ D) (L : ∀ i, RationalSpace (Fin (n i)))
    (A : ∀ i, Presentation (n i) (m i))
    (desc : ∀ i, (A i).Describes (L i)) (cap : ∀ i, μ (L i) ≤ D)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (hn : Fast E (fun i ↦ .idx (n i))) (arg : Fast E (fun i ↦ (A i).input)) :
    ∃ (r t : Ω → ℕ) (Y : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ)
      (Q : ∀ i, Matrix (Fin (t i)) (Fin (n i)) ℤ),
      Fast E (fun i ↦ .integerMatrix (Y i)) ∧ Fast E (fun i ↦ .integerMatrix (Q i)) ∧
      ∀ i, IntegralBasis (Y i) (L i) ∧ kernel (Q i) = L i ∧ EntriesAtMost (Q i) D := by
  obtain ⟨p,d,e,run⟩ := chartsAndSmallBases.2 D hD
  have sz : Time E.N (fun i ↦ n i + m i) := by
    refine (hn.fit.1.add arg.fit.1).mono fun i ↦ ?_
    dsimp only
    cases A i <;> simp only [Presentation.input,Value.words] <;> omega
  obtain ⟨v,hv,ok⟩ := Fast.call (unit.pair (hn.pair arg)) sz fun i ↦
    run (L i) (A i) (desc i) (cap i)
  choose r s Y Q eq basis ker _ small using ok
  exact ⟨r,s,Y,Q,(hv.congr eq).fst,(hv.congr eq).snd,fun i ↦ ⟨basis i,ker i,small i⟩⟩

theorem extendCode (hD : 1 ≤ D)
    (U R : ∀ i, RationalSpace (Fin (n i))) (sub : ∀ i, U i ≤ R i)
    (capU : ∀ i, μ (U i) ≤ D) (capR : ∀ i, μ (R i) ≤ D)
    {Φ : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ} {Ψ : ∀ i, Matrix (Fin (n i)) (Fin (k i)) ℤ}
    (basisU : ∀ i, IntegralBasis (Φ i) (U i)) (basisR : ∀ i, IntegralBasis (Ψ i) (R i))
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (hΦ : Fast E (fun i ↦ .integerMatrix (Φ i)))
    (hΨ : Fast E (fun i ↦ .integerMatrix (Ψ i))) :
    ∃ Y : ∀ i, Matrix (Fin (n i)) (Fin (finrank ℚ (R i) - finrank ℚ (U i))) ℤ,
      Fast E (fun i ↦ .integerMatrix (Y i)ᵀ) ∧ ∀ i, SmallExtension (U i) (R i) (Y i) := by
  obtain ⟨p,d,e,run⟩ := latticeBasesAndSmallEquations.2 D hD
  have hn : Time E.N n := hΦ.fit.1.mono fun i ↦ by
    simp only [Value.integerMatrix, Value.words]
    omega
  have sz : Time E.N (fun i ↦ n i + m i + k i) := by
    refine ((hn.add hn).add hn).mono fun i ↦ ?_
    exact Nat.add_le_add (Nat.add_le_add_left
      (((integralBasis_iff _ _).mp (basisU i)).dim.symm.trans_le (dim_le _)) _)
      (((integralBasis_iff _ _).mp (basisR i)).dim.symm.trans_le (dim_le _))
  obtain ⟨v,hv,ok⟩ := Fast.call (unit.pair (hΦ.pair hΨ)) sz fun i ↦
    run (U i) (R i) (Φ i) (Ψ i) (sub i) (basisU i) (basisR i) (capU i) (capR i)
  choose Y F ext _ eq using ok
  have mat := (hv.congr eq).fst
  exact ⟨Y,transpose unit mat (countCols unit mat fun i ↦
    (Nat.sub_le _ _).trans (dim_le (R i))),ext⟩

end Dual

namespace Keys

variable {Ω : Type 1} {E : Env Ω} {n m k : Ω → ℕ}

def rhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : IP.Fractions n) :=
  fun j ↦ (A *ᵥ clearVec v) j / (factor v : ℤ)

def exactRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : IP.Fractions n) :=
  overQ A *ᵥ v.val = fun j ↦ (rhs A v j : ℚ)

theorem exactRhs_of_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : IP.Fractions n) (x : Fin n → ℤ)
    (hx : (fun j ↦ (x j : ℚ) - v.val j) ∈ kernel A) : exactRhs A v := by
  change overQ A *ᵥ ((fun j ↦ (x j : ℚ)) - v.val) = 0 at hx
  rw [mulVec_sub, sub_eq_zero] at hx
  have eq : overQ A *ᵥ v.val = Polyhedra.intVec ℚ (A *ᵥ x) := hx.symm.trans (castVec A x).symm
  have mul := castVec A (clearVec v)
  rw [cleared, mulVec_smul, eq] at mul
  have nz : (factor v : ℤ) ≠ 0 := by exact_mod_cast (positive v).ne'
  unfold exactRhs
  rw [eq]
  funext j
  have e : (A *ᵥ clearVec v) j = (factor v : ℤ) * (A *ᵥ x) j := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_natCast]
    exact congrFun mul j
  rw [rhs, e, Int.mul_ediv_cancel_left _ nz]
  rfl

theorem rhsCode {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {v : ∀ i, IP.Fractions (n i)}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (mat : Fast E (fun i ↦ .integerMatrix (A i))) (input : Fast E (fun i ↦ .fractions (v i))) :
    Fast E (fun i ↦ .integerVector (rhs (A i) (v i))) ∧
    Fast E (fun i ↦ .bit (decide (exactRhs (A i) (v i)))) := by
  have out : Fast E (fun i ↦ .integerVector (rhs (A i) (v i))) := by
    refine Fast.isp unit (mat.pair input) fun D hs a ↦ ?_
    have num := a.fst.matrixVecZ (clearProgram a.snd)
    have den : SP D (fun i ↦ .rat ((factor (v i) : ℤ) : ℚ)) :=
      (factors a.snd).congr fun _ ↦ by simp
    refine (a.fst.len.integer hs).vec fun _ r j ↦ ?_
    exact ISP.quotientZ (r.silent hs) ((num.pull r).entry j) (den.pull r)
  refine ⟨out,Fast.sp unit ((mat.pair input).pair out) fun D a ↦ ?_⟩
  have mat' : SP D (fun i ↦ .mat (overQ (A i))) := a.fst.fst
  exact ((mat'.mulVec a.fst.snd.fractionValues).vectorEq a.snd).iff
    (B := fun i ↦ exactRhs (A i) (v i)) fun _ ↦ Iff.rfl

end Keys
end leastModulusPricingForBoxProblem_aux_estimates
end leastModulusPricingForBoxProblem_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end
