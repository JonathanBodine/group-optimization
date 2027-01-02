import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.BoxOptimizationOnWholeSpaceHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.LeastModulusForAffinePricingHelpers.Problem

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

namespace leastModulusForAffinePricing_aux_data

open Finset GroupConstrainedIP Shared
open private simultaneousStableSets_aux_digits simultaneousStableSets_aux_range
  simultaneousStableSets_aux_decode
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

local notation "Row" => leastModulusForAffinePricing_aux_row
local notation "ev" => leastModulusForAffinePricing_aux_eval
local notation "pin" => leastModulusForAffinePricing_aux_pin
local notation "ValidAt" => leastModulusForAffinePricing_aux_valid
local notation "square" => leastModulusForAffinePricing_aux_square
local notation "pt" => leastModulusForAffinePricing_aux_point
local notation "enc" => leastModulusForAffinePricing_aux_encode
local notation "entry" => leastModulusForAffinePricing_aux_entry
local notation "obj" => leastModulusForAffinePricing_aux_objective
local notation "Fits" => leastModulusForAffinePricing_aux_fits
local notation "C" => leastModulusForAffinePricing_aux_Run
local notation "grid" => leastModulusForAffinePricing_aux_grid
local notation "rad" => leastModulusForAffinePricing_aux_Q
local notation "decode" => leastModulusForAffinePricing_aux_decode
local notation "Problem" => leastModulusForAffinePricing_aux_Problem

private structure leastModulusForAffinePricing_aux_State where
  I : Problem
  j : ℕ
  r : ℕ
  xs : Fin r → Fin I.n → ℤ
  b : ℕ
  hj : 1 ≤ j
  path : leastModulusForAffinePricing_aux_trials I.X I.F I.t I.a I.count (Set.range xs) j b
  size : r + j ≤ (I.F.mulVec '' Set.range xs).ncard + j

local notation "State" => leastModulusForAffinePricing_aux_State

namespace leastModulusForAffinePricing_aux_State

variable (s : State)

private def data : Value :=
  .pair (.bit true) (.pair s.I.src (.pair (.pair (.idx s.j) (.rat s.j))
    (.vec s.r fun i ↦ .integerVector (s.xs i))))

private def rows : Fin (s.r+1) → Row (s.I.k+1) :=
  Fin.cons (pin 0) (s.I.cut s.j ∘ s.xs)

private theorem inside : Set.range s.xs ⊆ s.I.X :=
  (leastModulusForAffinePricing_aux_budget s.I.finite s.path).1

private theorem bound : s.j ≤ s.I.m ∧ s.r ≤ s.I.levels := by
  obtain ⟨z,q,cert⟩ := s.I.cert
  exact ⟨(leastModulusForAffinePricing_aux_budget s.I.finite s.path).2.2.1 _ s.I.pos _ _ cert,
    (Nat.le_of_add_le_add_right s.size).trans
      (Set.ncard_le_ncard (Set.image_mono s.inside) (s.I.finite.image _))⟩

private theorem valid (y : Fin (s.I.k+1) → ℚ) :
    ValidAt (Set.range s.rows) y ↔ 0 ≤ y 0 ∧
      ∀ x ∈ atModulus (Set.range s.xs) s.I.F s.I.t s.j, (s.I.a x : ℚ) ≤
        y 0 + (fun i ↦ y i.succ) ⬝ᵥ intVec ℚ (s.I.F *ᵥ x - s.I.t) := by
  have eq (x) : ((entry s.I.F s.I.t s.I.p s.I.l s.I.u x).2 : ℚ) = (s.I.a x : ℚ) := rfl
  have zero : ((pin (0 : Fin (s.I.k+1))).2 : ℚ) = 0 := Int.cast_zero
  constructor
  · intro h
    have base := h _ (Set.mem_range_self (0 : Fin (s.r+1)))
    rw [rows,Fin.cons_zero,leastModulusForAffinePricing_aux_pin_eval,zero] at base
    refine ⟨base,?_⟩
    rintro _ ⟨⟨i,rfl⟩,hx⟩
    have a := h _ (Set.mem_range_self i.succ)
    rw [rows,Fin.cons_succ,Function.comp_apply,leastModulusForAffinePricing_aux_Problem.cut,
      ite_eq_left hx,eq,leastModulusForAffinePricing_aux_eval_entry] at a
    exact a
  rintro ⟨h,fit⟩ _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero => rwa [rows,Fin.cons_zero,leastModulusForAffinePricing_aux_pin_eval,zero]
  | succ i =>
    rw [rows,Fin.cons_succ,Function.comp_apply,leastModulusForAffinePricing_aux_Problem.cut]
    split
    · rename_i hx
      rw [eq,leastModulusForAffinePricing_aux_eval_entry]
      exact fit _ ⟨Set.mem_range_self _,hx⟩
    rwa [zero,leastModulusForAffinePricing_aux_pin_eval]

private theorem feasible : ∃ y, ValidAt (Set.range s.rows) y := by
  let z := ∑ i, |(s.I.a (s.xs i) : ℚ)|
  refine ⟨Fin.cons z 0,(s.valid _).mpr ?_⟩
  simp only [Fin.cons_zero,Fin.cons_succ]
  refine ⟨sum_nonneg fun _ _ ↦ abs_nonneg _,?_⟩
  rintro _ ⟨⟨i,rfl⟩,_⟩
  simpa [z,dotProduct] using (le_abs_self (s.I.a (s.xs i) : ℚ)).trans
    (single_le_sum (f := fun i ↦ |(s.I.a (s.xs i) : ℚ)|) (fun _ _ ↦ abs_nonneg _) (mem_univ i))

end leastModulusForAffinePricing_aux_State

namespace leastModulusForAffinePricing_aux_Problem

private theorem srcWords {Ω : Type} {I : Ω → Problem} {U : Ω → ℕ}
    (hn : Time U (fun i ↦ (I i).n)) (hk : Time U (fun i ↦ (I i).k)) :
    Time U (fun i ↦ (I i).src.words) := by
  have a := (hn.add hn).add (.const 1)
  have b := (hk.add hk).add (.const 1)
  have mat := ((hk.mul a).add hk).add (.const 1)
  refine (((Small.const 5).add (mat.add ((b.add ((a.add
    ((a.add a).add (.const 1))).add (.const 1))).add (.const 1)))).add (.const 2)).mono fun i ↦ ?_
  simp [src,start,sliceInput,Value.words,Value.integerVector,Value.rats,Value.integerMatrix]
  omega

private theorem fits : Fits N W src := by
  refine ⟨srcWords (I := fun i ↦ i) (Small.base.mono fun i ↦ ?_) (Small.base.mono fun i ↦ ?_),
    Small.base.mono fun i ↦ ?_⟩
  · exact le_trans (by omega) i.work
  · exact le_trans (by omega) i.work
  · unfold W; omega

end leastModulusForAffinePricing_aux_Problem

namespace leastModulusForAffinePricing_aux_State

private abbrev N (s : State) := s.I.N

private abbrev W (s : State) := s.I.W

private theorem ns : Time W fun s ↦ s.I.n :=
  Small.base.mono fun s ↦ by unfold W leastModulusForAffinePricing_aux_Problem.W; omega

private theorem ks : Time W fun s ↦ s.I.k :=
  Small.base.mono fun s ↦ by unfold W leastModulusForAffinePricing_aux_Problem.W; omega

private theorem srcSmall : Time W fun s ↦ s.I.src.words :=
  leastModulusForAffinePricing_aux_Problem.srcWords (I := I) ns ks

private theorem fits : Fits N W data := by
  have hn : Time N (fun s ↦ s.I.n) := Small.base.mono fun s ↦ le_trans (by omega) s.I.work
  have hj : Time N j := Small.base.mono fun s ↦ s.bound.1.trans (le_trans (by omega) s.I.work)
  have hr : Time N r := Small.base.mono fun s ↦ s.bound.2.trans (le_trans (by omega) s.I.work)
  have src := leastModulusForAffinePricing_aux_Problem.fits
  have a := (hn.add hn).add (.const 1)
  have vec := ((hr.mul a).add hr).add (.const 1)
  have b := ((hj.add (.const 1)).add (.const 1)).add (.const 1)
  have jm : Time W (fun s ↦ RationalTape.ratSize (s.j : ℚ)) := by
    refine (Small.base.add (.const 3)).mono fun s ↦ ?_
    have le := Nat.size_le_size s.bound.1
    simp only [RationalTape.ratSize,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,show Nat.size 1 = 1 from rfl,
      W,leastModulusForAffinePricing_aux_Problem.W]
    omega
  have vw : Time W (fun s ↦ (Value.vec s.r fun i ↦ .integerVector (s.xs i)).width) :=
    (src.2.pull I).mono fun s ↦ Finset.sup_le fun i _ ↦ s.I.width _ (s.inside (Set.mem_range_self i))
  refine ⟨((Small.const 1).add (((src.1.pull I).add
    ((b.add vec).add (.const 1))).add (.const 1))).add (.const 1) |>.mono fun s ↦ ?_,
    (Small.const 0).max ((src.2.pull I).max (((Small.const 0).max jm).max vw))⟩
  simp [data,Value.words,Value.integerVector,Value.rats]

private def Restricted (s : State) (v : Row (s.I.k+1)) :=
  0 < v.2 ∧ ValidAt (Set.range s.rows) (pt v) ∧
    ∀ y, ValidAt (Set.range s.rows) y → pt v 0 ≤ y 0

private theorem rowsCode : C N W data (fun s ↦ .vec (s.r+1) fun i ↦ enc (s.rows i)) := by
  have h := leastModulusForAffinePricing_aux_Run.arg fits
  have unit : C N W data (fun _ ↦ Seed.seed true) := h.snd.fst.fst
  have dim := h.snd.fst.snd.fst.len.add unit.fst
  have stored := h.snd.snd.snd
  have cuts : C N W data (fun s ↦ .vec s.r fun i ↦ enc (s.I.cut s.j (s.xs i))) := by
    refine stored.len.vec ?_
    intro z l i
    have x := (stored.lift l).get (j := fun a ↦ a.2) i
    have small := (srcSmall.add (((Small.const 1).add ((ns.add ns).add
      (.const 1))).add (.const 1))).add (.const 1)
    refine (unit.lift l).localRun ((h.snd.fst.lift l).pair
      ((h.snd.snd.fst.snd.lift l).pair x)) ((small.pull Sigma.fst).mono fun a ↦ ?_) ?_
    · simp [Value.words,Value.integerVector,Value.rats]
    intro E hs a
    exact leastModulusForAffinePricing_aux_Problem.cutCode (U := fun i ↦ i.1.I)
      hs a.fst a.snd.fst a.snd.snd (fun i ↦ i.1.hj)
  have zero := (unit.table dim (ks.add (.const 1))).get (j := fun _ ↦ 0)
    (unit.fst.sub unit.fst)
  have rows : C N W data (fun s ↦ .vec (s.r+1) fun i ↦ enc (s.rows i)) := by
    refine (unit.cons zero cuts).congr fun s ↦ congrArg (Value.vec _) (funext fun i ↦ ?_)
    cases i using Fin.cases <;> simp [leastModulusForAffinePricing_aux_State.rows]
  exact rows

open leastModulusForAffinePricing_aux_counter

private def radix (s : State) := s.r + 1 + (s.I.k + 1)

private def count (s : State) := s.radix ^ (s.I.k + 1)

private theorem posRadix (s : State) : 0 < s.radix := Nat.succ_pos _

private theorem posCount (s : State) : 0 < s.count := pow_pos s.posRadix _

private theorem cap (s : State) : s.count ≤ s.I.big :=
  Nat.pow_le_pow_left (show s.radix ≤ s.I.N from by
    have := s.bound.2
    unfold radix leastModulusForAffinePricing_aux_Problem.N
    omega) _

private def indices (s : State) (a : ℕ) (i : Fin (s.I.k+1)) : Fin s.radix :=
  ⟨digit s.radix a i.val,Nat.mod_lt _ s.posRadix⟩

private def sample (s : State) (a : ℕ) := square (Fin.append s.rows pin ∘ s.indices a)

private def good (s : State) (v : Row (s.I.k+1)) := ValidAt (Set.range s.rows) (pt v)

private def best (s : State) : ℕ → Row (s.I.k+1)
  | 0 => s.sample 0
  | a+1 =>
    let u := s.sample a
    let v := best s a
    if s.good u ∧ (s.good v → pt u 0 ≤ pt v 0) then u else v

private theorem witness (s : State) (i : ℕ) : ∃ j, s.best i = s.sample j := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    rw [best]
    split
    · exact ⟨_,rfl⟩
    exact ih

private theorem posBest (s : State) (i : ℕ) : 0 < (s.best i).2 := by
  obtain ⟨j,h⟩ := s.witness i
  rw [h]
  exact leastModulusForAffinePricing_aux_positive _

private theorem optimal (s : State) (i : ℕ) :
    ∀ j < i, s.good (s.sample j) →
      s.good (s.best i) ∧ pt (s.best i) 0 ≤ pt (s.sample j) 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro j lt ok
    rw [best]
    split
    next h =>
      refine ⟨h.1,?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l|rfl
      · exact (h.2 (ih j l ok).1).trans (ih j l ok).2
      exact le_rfl
    next h =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l|rfl
      · exact ih j l ok
      simp only [ok,true_and,not_forall,not_le] at h
      exact ⟨h.choose,h.choose_spec.le⟩

private def v (s : State) := s.best s.count

private theorem restricted (s : State) : s.Restricted s.v := by
  have aux (y) (hy : ValidAt (Set.range s.rows) y) :
      s.good s.v ∧ pt s.v 0 ≤ y 0 := by
    obtain ⟨j,hj,le⟩ := leastModulusForAffinePricing_aux_cover s.rows
      ⟨0,Fin.cons_zero ..⟩ y hy
    have eq : grid s.rows j = s.sample j.val := rfl
    rw [eq] at hj le
    have h := s.optimal s.count j.val j.isLt hj
    exact ⟨h.1,h.2.trans le⟩
  obtain ⟨y,h⟩ := s.feasible
  exact ⟨s.posBest _,(aux y h).1,fun a ha ↦ (aux a ha).2⟩

private def ds (s : State) (i : ℕ) := digits s.radix i (s.I.k+1)

private theorem sampleCode {Ω : Type} {f : Ω → State} {x : Ω → Value} {a : Ω → ℕ}
    (h : C (N ∘ f) (W ∘ f) x (data ∘ f))
    (dc : C (N ∘ f) (W ∘ f) x (fun i ↦ (f i).ds (a i))) :
    C (N ∘ f) (W ∘ f) x (fun i ↦ enc ((f i).sample (a i))) := by
  have seed := h.snd.fst.fst
  have small := (ks.add (.const 1)).pull f
  have full := (h.comp (rowsCode.pull f)).append (seed.table dc.len small)
  have all : C (N ∘ f) (W ∘ f) x (fun i ↦ .vec (f i).radix fun j ↦
      enc (Fin.append (f i).rows pin j)) := by
    refine full.congr fun i ↦ congrArg (Value.vec _) (funext fun j ↦ ?_)
    cases j using Fin.addCases <;> simp
  let b := fun i ↦ Fin.append (f i).rows pin ∘ (f i).indices (a i)
  have z : C (N ∘ f) (W ∘ f) x (fun i ↦ .vec ((f i).I.k+1) fun j ↦ enc (b i j)) := by
    refine dc.len.vec fun _ r j ↦ ?_
    exact (all.lift r).get (j := fun i ↦ (f i.1).indices (a i.1) i.2)
      ((dc.lift r).get (j := fun i ↦ i.2) j)
  exact seed.localSP z
    (leastModulusForAffinePricing_aux_Run.vectorWords small
      (leastModulusForAffinePricing_aux_Run.rowWords (small.pull Sigma.fst)))
    fun _ w ↦ leastModulusForAffinePricing_aux_squareCode (f := b) w

private theorem dsFits {Ω : Type} (f : Ω → State) (a : Ω → ℕ) :
    Fits (N ∘ f) (W ∘ f) (fun i ↦ (f i).ds (a i)) := by
  have k : Time (N ∘ f) (fun i ↦ (f i).I.k+1) :=
    Small.base.mono fun i ↦ le_trans (by omega) (f i).I.work
  refine ⟨leastModulusForAffinePricing_aux_Run.vectorWords k ?_,(Small.const 0).mono ?_⟩
  · refine (Small.base.add (.const 1)).mono ?_
    intro i
    apply Nat.add_le_add_right
    apply (Nat.mod_lt _ (f i.1).posRadix).le.trans
    have := (f i.1).bound.2
    change (f i.1).radix ≤ (f i.1).I.N
    unfold radix leastModulusForAffinePricing_aux_Problem.N
    omega
  intro i
  exact Finset.sup_le fun _ _ ↦ le_rfl

private theorem bestFits {Ω : Type} (f : Ω → State) (a : Ω → ℕ) :
    Fits (N ∘ f) (W ∘ f) (fun i ↦ enc ((f i).best (a i))) := by
  choose j eq using fun i ↦ (f i).witness (a i)
  have t := dsFits f j
  have arg := leastModulusForAffinePricing_aux_Run.arg (show Fits (N ∘ f) (W ∘ f)
    (fun i ↦ .pair (f i).data ((f i).ds (j i))) from
      ⟨((fits.1.pull f).add t.1).add (.const 1),(fits.2.pull f).max t.2⟩)
  exact ((sampleCode (f := f) (a := j) arg.fst arg.snd).congr fun i ↦
    congrArg _ (eq i).symm).fit

private def rich (s : State) := Value.pair s.data (enc s.v)

private theorem richFits : Fits N W rich :=
  ⟨(fits.1.add (bestFits id count).1).add (.const 1),fits.2.max (bestFits id count).2⟩

private theorem program : C N W rich (fun s ↦ enc s.v) :=
  (leastModulusForAffinePricing_aux_Run.arg richFits).snd

end leastModulusForAffinePricing_aux_State

namespace leastModulusForAffinePricing_aux_State

private def input (b : Bool) (s : State) :=
  Value.pair (.bit true) (.pair (.bit b) s.data)

private def ready (b : Bool) (s : State) :=
  Value.pair (.bit true) (.pair (.bit b) s.rich)

private theorem readyCode (b : Bool) : C N W (ready b) (ready b) :=
  leastModulusForAffinePricing_aux_Run.arg
    ⟨((Small.const 1).add (((Small.const 1).add richFits.1).add (.const 1))).add (.const 1),
      (Small.const 0).max ((Small.const 0).max richFits.2)⟩

open leastModulusForAffinePricing_aux_work

private structure Both (I : Problem) (p : Program) (x : Value) (post : Cost → Value → Prop) : Prop where
  exec : withOracle I.call p x post
  cover : ∀ a y, PricingOperations I.call p x a y → ∃ c, post c y ∧ a ≤ c.time
  some : ∃ c y, post c y
  words : ∀ L, (∀ c y, post c y → c.time ≤ L) → Visit I.call L p x

private theorem pairRun {I : Problem} {p : ICode} {q : Program} {x z : Value} {a : Cost}
    {post : Cost → Value → Prop} (h : IExec p x a z)
    (k : Both I q z fun c y ↦ post (a.join c) y) :
    Both I (.comp (.code p) q) x post := by
  constructor
  · rw [withOracle,RunSpec.comp,withOracle,RequestBatch.iexec h]
    exact k.1
  · intro b y op
    cases op with
    | comp l r =>
      obtain ⟨le,rfl⟩ := code h l
      obtain ⟨c,hc,lb⟩ := k.cover _ _ r
      exact ⟨_,hc,by simp only [Cost.join]; omega⟩
  · obtain ⟨c,y,hc⟩ := k.some
    exact ⟨_,_,hc⟩
  intro L bound
  obtain ⟨c,y,hc⟩ := k.some
  have b := bound _ _ hc
  simp only [Cost.join] at b
  refine .seq (.det h (by omega)) ?_
  rintro w ⟨_,op⟩
  rw [(code h op).2]
  exact k.words L fun u v hv ↦ by
    have le := bound _ _ hv
    simp only [Cost.join] at le
    omega

private theorem codeRun {I : Problem} {p : ICode} {x z : Value} {a : Cost}
    {post : Cost → Value → Prop} (h : IExec p x a z) (k : post a z) :
    Both I (.code p) x post := by
  constructor
  · rwa [withOracle,RequestBatch.iexec h]
  · intro b y op
    obtain ⟨le,rfl⟩ := code h op
    exact ⟨_,k,le⟩
  · exact ⟨_,_,k⟩
  exact fun _ bound ↦ .det h (bound _ _ k)

private theorem selectRun {I : Problem} {p : ICode} {q r : Program} {x : Value} {a : Cost}
    {b : Bool} {post : Cost → Value → Prop} (h : IExec p x a (.bit b))
    (k : Both I (if b then q else r) x fun c y ↦ post (a.join c) y) :
    Both I (.branch (.code p) q r) x post := by
  constructor
  · rw [withOracle,RunSpec.branch,withOracle,RequestBatch.iexec h]
    cases b <;> exact k.1
  · intro i y op
    cases op with
    | branch l r =>
      obtain ⟨le,eq⟩ := code h l
      obtain rfl := Value.bit.inj eq
      obtain ⟨c,hc,lb⟩ := k.cover _ _ r
      exact ⟨_,hc,by simp only [Cost.join]; omega⟩
  · obtain ⟨c,y,hc⟩ := k.some
    exact ⟨_,_,hc⟩
  intro L bound
  obtain ⟨c,y,hc⟩ := k.some
  have b₀ := bound _ _ hc
  simp only [Cost.join] at b₀
  refine .cond (.det h (by omega)) ?_
  rintro w ⟨_,op⟩
  rw [Value.bit.inj (code h op).2]
  exact k.words L fun u v hv ↦ by
    have le := bound _ _ hv
    simp only [Cost.join] at le
    omega

open leastModulusForAffinePricing_aux_counter

/-- The counter is stored as digits. After each square system we retain
just the best feasible point and discard the other determinants. -/
private def buffer (s : State) (i : ℕ) :=
  Value.pair s.data (.pair (s.ds i) (enc (s.best i)))

private def frame (s : State) (b : Bool) (i : ℕ) :=
  Value.pair (.bit true) (.pair (.bit b)
    (if i = 0 then s.data else .pair (.bit false) (s.buffer i)))

private structure Cursor where
  s : State
  b : Bool
  i : ℕ
  lt : i < s.count

namespace Cursor

private abbrev T := N ∘ s

private abbrev U := W ∘ s

private def x (r : Cursor) := r.s.frame r.b r.i

private def y (r : Cursor) :=
  if r.i + 1 = r.s.count then r.s.ready r.b else
    Value.pair (.bit false) (r.s.frame r.b (r.i+1))

private theorem arg : C T U x x := by
  have digits := dsFits s i
  have val := bestFits s i
  have buf : Fits T U (fun r ↦ r.s.buffer r.i) :=
    ⟨((fits.1.pull s).add ((digits.1.add val.1).add (.const 1))).add (.const 1),
      (fits.2.pull s).max (digits.2.max val.2)⟩
  have time := (fits.1.pull s).max (((Small.const 1).add buf.1).add (.const 1))
  have bits := (fits.2.pull s).max ((Small.const 0).max buf.2)
  refine leastModulusForAffinePricing_aux_Run.arg
    ⟨((Small.const 1).add (((Small.const 1).add (time.mono ?_)).add (.const 1))).add (.const 1),
      (Small.const 0).max ((Small.const 0).max (bits.mono ?_))⟩
  all_goals
    intro r
    split
    · exact le_max_left _ _
    exact le_max_right _ _

private theorem unpack : C T U x (fun r ↦ r.s.buffer r.i) := by
  let P := fun r : Cursor ↦ r.i = 0
  let a := fun r : Cursor ↦ if r.i = 0 then r.s.data else Value.pair (.bit false) (r.s.buffer r.i)
  have h : C T U x a := arg.snd.snd
  have read : C T U x fun r ↦ .bit (decide (P r)) := by
    refine h.comp (leastModulusForAffinePricing_aux_Run.prim h.fit .fst .fst ?_ ?_)
    all_goals intro r; unfold a P; split <;> rename_i eq <;> simp [eq,data,Prim.eval,WithLiterals.Prim.eval]
  refine read.branch ?_ ?_
  · let f := fun r : Subtype P ↦ r.val.s
    have z : C (T ∘ Subtype.val) (U ∘ Subtype.val) (x ∘ Subtype.val)
        (data ∘ f) := (h.on P).congr fun r ↦ ite_eq_left r.2
    have dim := z.snd.fst.snd.fst.len.add z.snd.fst.fst.fst
    have dc := leastModulusForAffinePricing_aux_counter.init (m := fun i ↦ (f i).radix) dim
    have v := sampleCode (f := f) (a := fun _ ↦ 0) z dc
    refine (z.pair (dc.pair v)).congr fun r ↦ ?_
    change (f r).buffer 0 = (f r).buffer r.val.i
    rw [show r.val.i = 0 from r.2]
  have z : C (T ∘ (@Subtype.val _ fun r ↦ ¬P r)) (U ∘ Subtype.val) (x ∘ Subtype.val)
      (fun r ↦ .pair (.bit false) (r.val.s.buffer r.val.i)) :=
    (h.on _).congr fun r ↦ ite_eq_right r.2
  exact z.snd

private theorem prep : C T U x y := by
  have d := unpack.fst
  have dc := unpack.snd.fst
  have v := unpack.snd.snd
  have rows := rowsCode.lift (f := s) d
  have unit := d.snd.fst.fst
  have one := unit.fst
  have small := (ks.add (.const 1)).pull s
  have u := sampleCode (f := s) (a := i) d dc
  have pos (r : Cursor) : 0 < (r.s.sample r.i).2 := leastModulusForAffinePricing_aux_positive _
  have prev (r : Cursor) := r.s.posBest r.i
  have ok := unit.valid small rows u pos
  have old := unit.valid small rows v prev
  have val := unit.first (unit.point small u pos)
  have bestVal := unit.first (unit.point small v prev)
  have z : C T U x (fun r ↦ enc (r.s.best (r.i+1))) := by
    refine ((ok.and (old.imp (val.le bestVal))).ite u v).congr fun r ↦ ?_
    rw [best]
    unfold good
    split <;> rfl
  have base := rows.len.add dc.len
  have new := update one base dc (fun r ↦ r.s.posRadix)
  have stop : C T U x (fun r ↦ .bit (decide (r.i + 1 = r.s.count))) := by
    refine (propagate one base dc dc.len (fun _ ↦ le_rfl)
      (fun r ↦ r.s.posRadix)).congr fun r ↦ ?_
    rw [Value.bit.injEq,decide_eq_decide]
    exact last r.s.posRadix r.lt
  have yes := arg.fst
  have b := arg.snd.fst
  have no := one.bool false
  have next := yes.pair (b.pair (no.pair (d.pair (new.pair z))))
  refine (stop.ite (yes.pair (b.pair (d.pair z))) (no.pair next)).congr fun r ↦ ?_
  unfold y
  split
  next h => rw [h]; rfl
  rfl

end Cursor

private def charge (b : Bool) (s : State) := if (!b) = s.I.count then 1 else 0

private def paid (b : Bool) (s : State) (x y : Value) : Cost :=
  { Cost.answer x y with calls := charge b s }

/-- An iteration has two possible stages. The first always asks for a
maximizer. Only after a successful bound check does the second test
membership of the decoded vector. -/
private def Stage (b : Bool) {Ω : Type} (f : Ω → State) (out : Ω → Value)
    (p : Program) (d e : ℕ) :=
  ∀ (s : State) (post : Cost → Value → Prop),
    (∀ i, f i = s → ∀ c : Cost, c.calls = charge b s →
      c.time ≤ (s.N + 2)^d → c.bits ≤ (s.W + 2)^e → post c (out i)) →
    Both s.I p (ready b s) post

private theorem invoke (b : Bool) {Ω : Type} (f : Ω → State) (onto : Function.Surjective f)
    {q : State → Value} (query : C N W rich q) (reply out : Ω → Value)
    (ok : ∀ s c y, s.I.call (q s) c y ↔
      c = paid b s (q s) y ∧ ∃ i, f i = s ∧ reply i = y)
    (process : C (N ∘ f) (W ∘ f) (fun i ↦ .pair (f i).rich (reply i)) out) :
    ∃ p d e, Stage b f out p d e := by
  have keep := (readyCode b).snd.snd
  have ask := keep.comp query
  have size := keep.fit
  have hq := ask.fit
  have hy : Fits (N ∘ f) (W ∘ f) reply :=
    ((leastModulusForAffinePricing_aux_Run.arg process.inp).snd).fit
  obtain ⟨p,a,hp,ap,bp⟩ := keep
  obtain ⟨r,t,hr,at',bt⟩ := ask
  obtain ⟨u,w,hu,au,bu⟩ := process
  let act := fun i ↦ paid b (f i) (q (f i)) (reply i)
  let cost := fun i ↦ (Cost.pair (a (f i)) ((t (f i)).join (act i))
    (f i).rich (reply i)).join (w i)
  have time : Time (N ∘ f) fun i ↦ (cost i).time := by
    have ar := ((((hq.1.pull f).add hy.1).add (.const 1)).pow 2)
    have words := ((size.1.pull f).add hy.1).add (.const 1)
    have op := ((((Small.const 1).add (size.1.pull f)).add hy.1).add words).pow 2
    have first := (((ap.pull f).add (((at'.pull f).add ar).add (.const 1))).add (.const 1)).add op
    exact (first.add au).add (.const 1)
  have bits : Time (W ∘ f) fun i ↦ (cost i).bits :=
    (((bp.pull f).max ((bt.pull f).max ((hq.2.pull f).max hy.2))).max
      ((size.2.pull f).max hy.2)).max bu
  obtain ⟨d,hd⟩ := time.bound
  obtain ⟨e,he⟩ := bits.bound
  refine ⟨.comp (.pair (.code p) (.comp (.code r) (.code (.rational .ask)))) (.code u),d,e,?_⟩
  have result (i) : (cost i).calls = charge b (f i) := by
    simp only [cost,Cost.join,Cost.pair,act,paid,(Seed.Integral.noCalls (hp (f i))).1,
      (Seed.Integral.noCalls (hr (f i))).1,(Seed.Integral.noCalls (hu i)).1,zero_add,add_zero]
  intro s post k
  constructor
  · simp only [withOracle,RunSpec.comp,RunSpec.pair,RequestBatch.iexec (hp s),
      RequestBatch.iexec (hr s),IWithRequests,WithRequests]
    constructor
    · obtain ⟨i,rfl⟩ := onto s
      exact ⟨_,_,(ok _ _ _).mpr ⟨rfl,i,rfl,rfl⟩⟩
    intro c y h
    obtain ⟨rfl,i,rfl,rfl⟩ := (ok _ _ _).mp h
    rw [RequestBatch.iexec (hu i)]
    exact k i rfl (cost i) (result i) (hd i) (he i)
  · intro ops y run
    cases run with
    | comp l g =>
      cases l with
      | pair h v =>
        obtain ⟨aa,rfl⟩ := code (hp s) h
        cases v with
        | comp j m =>
          obtain ⟨bb,rfl⟩ := code (hr s) j
          cases m with
          | instruction h => cases h
          | control e _ => cases e
          | ask rep =>
            obtain ⟨_,i,rfl,rfl⟩ := (ok _ _ _).mp rep
            obtain ⟨cc,rfl⟩ := code (hu i) g
            exact ⟨cost i,k i rfl (cost i) (result i) (hd i) (he i),by
              simp only [cost,Cost.join,Cost.pair]; omega⟩
  · obtain ⟨i,rfl⟩ := onto s
    exact ⟨_,_,k i rfl (cost i) (result i) (hd i) (he i)⟩
  intro L bound
  have le (i : Ω) (e : f i = s) : (cost i).time ≤ L := by
    subst s
    exact bound _ _ (k i rfl (cost i) (result i) (hd i) (he i))
  have input : (a s).time ≤ L ∧ (t s).time ≤ L := by
    obtain ⟨i,e⟩ := onto s
    have h := le i e
    simp only [cost,e,Cost.join,Cost.pair] at h
    omega
  have parseReply {y ops} (m : PricingOperations s.I.call (.code (.rational .ask)) (q s) ops y) :
      ∃ i, f i = s ∧ reply i = y := by
    cases m with
    | instruction h => cases h
    | control e _ => cases e
    | ask rep => exact ((ok _ _ _).mp rep).2
  have get {y} (run : realized s.I.call
      (.comp (.code r) (.code (.rational .ask))) (ready b s) y) :
      ∃ i, f i = s ∧ reply i = y := by
    obtain ⟨_,op⟩ := run
    cases op with
    | comp left right =>
      obtain rfl := (code (hr s) left).2
      exact parseReply right
  have processSize (i) (e : f i = s) : (w i).time ≤ L := by
    have h := le i e
    simp only [cost,Cost.join] at h
    omega
  refine .seq (.fork (.det (hp s) input.1) (.seq (.det (hr s) input.2) ?_) ?_) ?_
  · rintro y ⟨_,op⟩
    rw [(code (hr s) op).2]
    refine .request ((Seed.Euclidean.integer_sized (hr s)).2.2.2.1.trans input.2) ?_
    intro c z hz
    obtain ⟨_,i,ei,rfl⟩ := (ok _ _ _).mp hz
    have len := (Seed.Euclidean.integer_sized (hu i)).2.1.trans (processSize i ei)
    simp only [Value.words] at len
    omega
  · rintro y z ⟨_,op⟩ run
    obtain rfl := (code (hp s) op).2
    obtain ⟨i,ei,rfl⟩ := get run
    rw [← ei]
    exact (Seed.Euclidean.integer_sized (hu i)).2.1.trans (processSize i ei)
  rintro y ⟨_,op⟩
  cases op with
  | pair left right =>
    obtain rfl := (code (hp s) left).2
    obtain ⟨i,ei,rfl⟩ := get ⟨_,right⟩
    rw [← ei]
    exact .det (hu i) (processSize i ei)

private def z (s : State) := pt s.v 0

private def q (s : State) : Fin s.I.k → ℚ := fun i ↦ pt s.v i.succ

private def tilt (s : State) := obj s.I.F s.I.p s.I.l s.I.u s.v

private def Y (s : State) := atModulus s.I.X s.I.F s.I.t s.j

private def dominates (s : State) (x : Fin s.I.n → ℤ) :=
  (s.I.a x : ℚ) ≤ s.z + s.q ⬝ᵥ intVec ℚ (s.I.F *ᵥ x - s.I.t)

private def correct (s : State) := ∀ x ∈ s.Y, s.dominates x

private def candidate (s : State) := decode s.I.l s.I.u s.v

private theorem nonneg (s : State) : 0 ≤ s.z := ((s.valid _).mp s.restricted.2.1).1

private theorem fitList (s : State) :
    ∀ x ∈ atModulus (Set.range s.xs) s.I.F s.I.t s.j, s.dominates x :=
  ((s.valid _).mp s.restricted.2.1).2

private theorem minimal (s : State) (a : ℚ) (ha : 0 ≤ a) (b : Fin s.I.k → ℚ)
    (h : ∀ x ∈ atModulus (Set.range s.xs) s.I.F s.I.t s.j,
      (s.I.a x : ℚ) ≤ a + b ⬝ᵥ intVec ℚ (s.I.F *ᵥ x - s.I.t)) : s.z ≤ a := by
  have r := s.restricted.2.2 (Fin.cons a b)
    ((s.valid _).mpr (by simpa only [Fin.cons_zero,Fin.cons_succ] using And.intro ha h))
  simpa only [Fin.cons_zero,z] using r

private def ask (s : State) :=
  Value.pair (.bit true) (.pair (.idx s.j) (.integerVector s.tilt))

private def mem (s : State) := Value.pair (.bit false) (.integerVector s.candidate)

private theorem short : Time W (fun s ↦ (Value.pair s.I.src (enc s.v)).words) :=
  (srcSmall.add (leastModulusForAffinePricing_aux_Run.rowWords (ks.add (.const 1)))).add (.const 1)

private theorem askCode : C N W rich ask := by
  have h := (leastModulusForAffinePricing_aux_Run.arg richFits).fst
  exact h.fst.pair (h.snd.snd.fst.fst.pair
    (h.snd.fst.fst.localSP (h.snd.fst.pair program) short fun _ d ↦
      leastModulusForAffinePricing_aux_objectiveCode d.fst.snd d.snd))

private theorem candidateCode : C N W rich (fun s ↦ .integerVector s.candidate) := by
  have h := (leastModulusForAffinePricing_aux_Run.arg richFits).fst
  refine h.snd.fst.fst.localRun (h.snd.fst.pair program) short fun _ hs d ↦ ?_
  have b := d.fst.snd.snd.snd.snd
  exact leastModulusForAffinePricing_aux_decodeCode hs b.fst b.snd d.snd
    (fun s ↦ s.I.order) (fun s ↦ s.restricted.1)

private theorem memCode : C N W rich mem :=
  (program.fst.len.bool false).pair candidateCode

private theorem request (s : State) (c : Cost) (y : Value) :
    s.I.call s.ask c y ↔ c = paid false s s.ask y ∧ MaxReply s.Y s.tilt y := by
  constructor
  · rintro ⟨⟨b,h,rfl⟩,_⟩
    cases b
    · obtain ⟨x,e,_⟩ := h
      cases e
    obtain ⟨j,v,_,e,hv⟩ := h
    simp only [ask,Value.pair.injEq,Value.idx.injEq,true_and] at e
    obtain ⟨rfl,hv'⟩ := e
    obtain rfl := Value.heights_injective hv'
    exact ⟨rfl,hv⟩
  rintro ⟨rfl,hy⟩
  refine ⟨⟨true,⟨s.j,s.tilt,s.hj,rfl,hy⟩,rfl⟩,?_⟩
  rintro j x eq
  simp only [ask,Value.pair.injEq,Value.idx.injEq,true_and] at eq
  exact eq.1 ▸ s.bound.1.trans s.I.le

private def hit (s : State) := Value.bit (decide (s.candidate ∈ s.I.X))

private theorem membership (s : State) (c : Cost) (y : Value) :
    s.I.call s.mem c y ↔ c = paid true s s.mem y ∧ y = s.hit := by
  constructor
  · rintro ⟨⟨b,h,rfl⟩,_⟩
    cases b
    · obtain ⟨x,e,hy⟩ := h
      obtain rfl := Value.heights_injective (Value.pair.inj e).2
      exact ⟨rfl,hy⟩
    obtain ⟨_,_,_,e,_⟩ := h
    cases e
  rintro ⟨rfl,rfl⟩
  exact ⟨⟨false,⟨_,rfl,rfl⟩,rfl⟩,by intro _ _ h; cases h⟩

end leastModulusForAffinePricing_aux_State

private structure leastModulusForAffinePricing_aux_Choice where
  s : State
  live : Bool
  x : Fin s.I.n → ℤ
  ok : if live then x ∈ s.Y ∧ ∀ y ∈ s.Y, s.tilt ⬝ᵥ y ≤ s.tilt ⬝ᵥ x else s.Y = ∅ ∧ x = 0

local notation "Choice" => leastModulusForAffinePricing_aux_Choice

namespace leastModulusForAffinePricing_aux_Choice

open leastModulusForAffinePricing_aux_State

private def reply (r : Choice) :=
  Value.pair (.bit r.live) (if r.live then .integerVector r.x else .bit false)

private theorem choices (s : State) (y : Value) :
    MaxReply s.Y s.tilt y ↔ ∃ i : Choice, i.s = s ∧ i.reply = y := by
  constructor
  · rintro (⟨h,rfl⟩|⟨x,hx,rfl,hy⟩)
    · exact ⟨⟨s,false,0,⟨h,rfl⟩⟩,rfl,rfl⟩
    · exact ⟨⟨s,true,x,⟨hx,hy⟩⟩,rfl,rfl⟩
  rintro ⟨⟨s,live,x,h⟩,rfl,rfl⟩
  cases live
  · exact Or.inl ⟨h.1,rfl⟩
  exact Or.inr ⟨x,h.1,rfl,h.2⟩

private theorem onto : Function.Surjective leastModulusForAffinePricing_aux_Choice.s := by
  intro s
  rcases s.Y.eq_empty_or_nonempty with h|h
  · exact ⟨⟨s,false,0,⟨h,rfl⟩⟩,rfl⟩
  have fin : s.Y.Finite := s.I.finite.subset fun _ h ↦ h.1
  obtain ⟨x,hx,hm⟩ := fin.exists_maximalFor (fun z ↦ s.tilt ⬝ᵥ z) _ h
  exact ⟨⟨s,true,x,⟨hx,fun y hy ↦ le_of_not_gt fun lt ↦ lt.not_ge (hm hy lt.le)⟩⟩,rfl⟩

private theorem chosen (r : Choice) (h : r.live) :
    r.x ∈ r.s.Y ∧ ∀ y ∈ r.s.Y, (r.s.I.a y : ℚ) -
        r.s.q ⬝ᵥ intVec ℚ (r.s.I.F *ᵥ y - r.s.I.t) ≤
      (r.s.I.a r.x : ℚ) - r.s.q ⬝ᵥ intVec ℚ (r.s.I.F *ᵥ r.x - r.s.I.t) := by
  have a := r.ok
  rw [ite_eq_left h] at a
  exact ⟨a.1,fun y hy ↦ (leastModulusForAffinePricing_aux_order r.s.I.F r.s.I.t
    r.s.I.p r.s.I.l r.s.I.u r.x y r.s.v r.s.restricted.1).mp (a.2 _ hy)⟩

private theorem iffCorrect (r : Choice) :
    r.s.correct ↔ (r.live = true → r.s.dominates r.x) := by
  refine ⟨fun a h ↦ a _ (r.chosen h).1,?_⟩
  intro a y hy
  by_cases h : r.live
  · exact sub_le_iff_le_add.mp (((r.chosen h).2 y hy).trans (sub_le_iff_le_add.mpr (a h)))
  have e := r.ok
  rw [ite_eq_right h] at e
  exact (Set.notMem_empty y (e.1 ▸ hy)).elim

private def write (r : Choice) : Value :=
  .pair (.bit true) (.pair (.bit false) (.pair (.bit true)
    (.pair r.s.I.src (.pair (.pair (.idx r.s.j) (.rat r.s.j))
      (.vec (r.s.r+1) fun i ↦ .integerVector (Fin.cons (α := fun _ ↦ Fin r.s.I.n → ℤ) r.x r.s.xs i))))))

private def out (r : Choice) := if r.s.correct then input true r.s else r.write

private abbrev src (r : Choice) := Value.pair r.s.rich r.reply

private abbrev CodeOn := C (N ∘ s) (W ∘ s) src

private theorem argument : CodeOn src := by
  have size : Time (N ∘ s) (fun r ↦ r.s.I.n) :=
    Small.base.mono fun r ↦ le_trans (by omega) r.s.I.work
  have time : Time (N ∘ s) (fun r ↦ r.reply.words) := by
    refine ((size.add size).add (.const 3)).mono fun r ↦ ?_
    simp only [reply,Value.words]
    split <;> simp [Value.integerVector,Value.words,Value.rats]
    omega
  have bits : Time (W ∘ s) (fun r ↦ r.reply.width) := by
    refine (leastModulusForAffinePricing_aux_Problem.fits.2.pull (I ∘ s)).mono fun r ↦ ?_
    simp only [reply,Value.width,zero_le, max_eq_right]
    split
    · rename_i h
      exact r.s.I.width r.x (r.chosen h).1.1
    · exact Nat.zero_le _
  exact leastModulusForAffinePricing_aux_Run.arg
    ⟨((richFits.1.pull s).add time).add (.const 1),(richFits.2.pull s).max bits⟩

private theorem pointCode : CodeOn (fun r ↦ .integerVector r.x) := by
  have a := argument
  have test : CodeOn (fun r ↦ .bit (decide (r.live = true))) := a.snd.fst.congr fun _ ↦ by simp
  refine test.branch ?_ ?_
  · exact (a.snd.snd.on _).congr fun r ↦ ite_eq_left r.2
  have d := a.fst.fst.snd.fst
  have zero := d.fst.localSP d (srcSmall.pull s) fun _ g ↦ g.snd.snd.snd.fst.len.zeroHeights
  refine (zero.on _).congr fun r ↦ ?_
  have ok := r.val.ok
  rw [ite_eq_right r.2] at ok
  simp only [Function.comp_apply,ok.2]
  rfl

private theorem decideCode : CodeOn (fun r ↦ .bit (decide r.s.correct)) := by
  have h := argument.fst.fst
  have seed := h.snd.fst.fst
  have x := pointCode
  have a := program.lift (f := s) argument.fst
  have sm := (short.add ((ns.add ns).add (.const 1))).add (.const 1)
  have valid : CodeOn (fun r ↦ .bit (decide (r.s.dominates r.x))) := by
    refine seed.localSP ((h.snd.fst.pair a).pair x) ((sm.pull s).mono fun r ↦ ?_) ?_
    · simp [Value.words,Value.integerVector,Value.rats]
    intro D z
    have row := leastModulusForAffinePricing_aux_entryCode z.fst.fst.snd z.snd
    have p : SP D (fun r ↦ .rats (pt r.s.v)) := by
      refine z.fst.snd.fst.len.vector fun _ l i ↦ ?_
      exact ((z.fst.snd.fst.pull l).entry i).divQ (z.fst.snd.snd.pull l)
        fun i ↦ by exact_mod_cast i.1.s.restricted.1.ne'
    refine (row.snd.leQ (row.fst.dot p)).iff fun i ↦ ?_
    rw [show ((fun j ↦ (((entry i.s.I.F i.s.I.t i.s.I.p i.s.I.l i.s.I.u i.x).1 j : ℤ) : ℚ))
      ⬝ᵥ pt i.s.v) = _ from leastModulusForAffinePricing_aux_eval_entry ..]
    rfl
  have live : CodeOn (fun r ↦ .bit (decide (r.live = true))) :=
    argument.snd.fst.congr fun _ ↦ by simp
  exact (live.imp valid).congr fun r ↦ by rw [Value.bit.injEq,decide_eq_decide,r.iffCorrect]

private theorem process : CodeOn out := by
  have a := argument.fst.fst
  have yes := a.fst
  have no := program.fst.len.bool false |>.lift (f := s) argument.fst
  have xs := a.snd.fst.fst.cons pointCode a.snd.snd.snd
  have writeCode : CodeOn write := by
    refine (yes.pair (no.pair (yes.pair
      (a.snd.fst.pair (a.snd.snd.fst.pair xs))))).congr fun r ↦ ?_
    unfold write
    congr 7
    funext i
    cases i using Fin.cases <;> simp
  exact decideCode.ite (yes.pair (yes.pair a)) writeCode

private theorem optimize : ∃ p d e, Stage false s out p d e := by
  refine invoke false s onto askCode reply out ?_ process
  intro a c y
  rw [request,choices]

private theorem advance (r : Choice) (h : ¬ r.s.correct) :
    ∃ t : State, t.I = r.s.I ∧ t.r + t.j = r.s.r + r.s.j + 1 ∧
      t.b = r.s.b + charge false r.s ∧ r.write = input false t := by
  have fail := mt r.iffCorrect.mpr h
  push Not at fail
  obtain ⟨live,viol⟩ := fail
  have pick := r.chosen live
  let s := r.s
  have a := leastModulusForAffinePricing_aux_trials.record s.z s.q r.x
    s.path s.fitList pick.1 pick.2 (lt_of_not_ge viol)
  have fresh : s.I.F *ᵥ r.x ∉ s.I.F.mulVec '' Set.range s.xs := by
    rintro ⟨y,hy,eq⟩
    have fit := s.fitList y ⟨hy,by rw [eq]; exact pick.1.2⟩
    have best := (leastModulusForAffinePricing_aux_budget s.I.finite s.path).2.1
      y hy r.x pick.1.1 eq
    unfold dominates at fit
    rw [eq] at fit
    exact viol ((Int.cast_le.mpr best).trans fit)
  refine ⟨⟨s.I,s.j,s.r+1,Fin.cons r.x s.xs,s.b + charge false s,s.hj,?_,?_⟩,rfl,?_,rfl,rfl⟩
  · rw [Fin.range_cons]
    simpa [charge] using a
  · rw [Fin.range_cons,Set.image_insert_eq,
      Set.ncard_insert_of_notMem fresh ((Set.finite_range _).image _)]
    have := s.size
    omega
  · dsimp [s]; omega

end leastModulusForAffinePricing_aux_Choice

namespace leastModulusForAffinePricing_aux_State

private def done (s : State) : Prop :=
  s.z = 0 ∨ s.candidate ∈ s.I.X ∧ s.I.F *ᵥ s.candidate = s.I.t ∧
    s.z = s.I.a s.candidate

private def answer (s : State) :=
  if s.z = 0 then Value.pair (.bit false) (.bit false)
  else Value.pair (.bit true) (.integerVector s.candidate)

private def result (s : State) :=
  Value.pair (.pair (.idx s.j) (.pair (.rat s.z) (.rats s.q))) s.answer

private def again (s : State) :=
  Value.pair (.bit true) (.pair (.bit false) (.pair (.bit true)
    (.pair s.I.src (.pair (.pair (.idx (s.j+1)) (.rat (s.j+1 : ℕ)))
      (.vec s.r fun i ↦ .integerVector (s.xs i))))))

private def finish (s : State) := if s.done then Value.pair (.bit false) s.result else s.again

private theorem recovery (s : State) {x : Fin s.I.n → ℤ} (hx : x ∈ s.I.X)
    (eq : s.z = s.I.a x) : s.candidate = x := by
  have d := s.restricted.1
  change (s.v.1 0 : ℚ) / s.v.2 = _ at eq
  rw [div_eq_iff (by exact_mod_cast d.ne' : (s.v.2 : ℚ) ≠ 0)] at eq
  have e : s.v.1 0 = s.I.a x * s.v.2 := by exact_mod_cast eq
  unfold candidate leastModulusForAffinePricing_aux_decode
  rw [e,Int.mul_ediv_cancel _ d.ne']
  exact funext (leastModulusForAffinePricing_aux_radix s.I.p s.I.l s.I.u x (s.I.box hx)).2.1

private theorem success (s : State) (ok : s.correct) (stop : s.done) :
    ExactPriceCertificate s.I.X s.I.F s.I.t s.I.a s.j s.z s.q ∧
    s.answer = leastModulusForAffinePricing_aux_answer s.I.l s.I.u s.z := by
  refine ⟨⟨s.nonneg,ok,?_⟩,?_⟩
  · exact stop.imp_right fun h ↦ ⟨s.candidate,⟨h.1,h.2.1⟩,h.2.2⟩
  rcases stop with hz|⟨hx,_,eq⟩
  · simp [answer,leastModulusForAffinePricing_aux_answer,hz]
  have h := funext (leastModulusForAffinePricing_aux_radix s.I.p s.I.l s.I.u s.candidate
    (s.I.box hx)).2.1
  unfold answer leastModulusForAffinePricing_aux_answer
  rw [eq,Rat.num_intCast]
  simp only [leastModulusForAffinePricing_aux_Problem.a] at *
  rw [h]

private theorem failure (s : State) (ok : s.correct) (bad : ¬ s.done) :
    ∃ t : State, t.I = s.I ∧ t.r + t.j = s.r + s.j + 1 ∧ t.b = s.b + 1 ∧
      s.again = input false t := by
  have pos := s.nonneg.lt_of_ne (Ne.symm fun e ↦ bad (.inl e))
  have fail : ∀ x ∈ exactSlice s.I.X s.I.F s.I.t, s.z ≠ s.I.a x := by
    intro x hx eq
    apply bad
    right
    rw [s.recovery hx.1 eq]
    exact ⟨hx.1,hx.2,eq⟩
  have step := leastModulusForAffinePricing_aux_trials.next s.z s.q s.path ok s.minimal pos fail
  exact ⟨⟨s.I,s.j+1,s.r,s.xs,s.b+1,by omega,step,Nat.add_le_add_right
    (Nat.le_of_add_le_add_right s.size) _⟩,rfl,(Nat.add_assoc ..).symm,rfl,rfl⟩

private theorem codeZ : C N W rich (fun s ↦ .rat s.z) := by
  have seed := ((leastModulusForAffinePricing_aux_Run.arg richFits).fst).snd.fst.fst
  exact seed.first (seed.point (ks.add (.const 1)) program fun s ↦ s.restricted.1)

private theorem codeResult : C N W rich result := by
  have h := (leastModulusForAffinePricing_aux_Run.arg richFits).fst
  have seed := h.snd.fst.fst
  have pv := seed.point (ks.add (.const 1)) program fun s ↦ s.restricted.1
  have q : C N W rich (fun s ↦ .rats s.q) := by
    refine h.snd.fst.snd.fst.len.vec ?_
    intro r l j
    exact (pv.lift l).get (j := fun i ↦ i.2.succ) (j.add (seed.fst.lift l))
  have zero := seed.localSP codeZ (.const 1) fun D a ↦ a.eqQ (Run.zeroQ D)
  have no := seed.fst.bool false
  exact (h.snd.snd.fst.fst.pair (codeZ.pair q)).pair
    (zero.ite (no.pair no) (h.fst.pair candidateCode))

private theorem codeAgain : C N W rich again := by
  have h := (leastModulusForAffinePricing_aux_Run.arg richFits).fst
  have unit := h.snd.fst.fst
  have step : C N W rich (fun s ↦ .rat (s.j+1 : ℕ)) := by
    refine unit.localSP h.snd.snd.fst.snd (.const 1) fun D a ↦ ?_
    exact (a.addQ (Run.oneQ D)).congr fun _ ↦ by simp
  exact h.fst.pair ((unit.fst.bool false).pair (h.fst.pair (h.snd.fst.pair
    (((h.snd.snd.fst.fst.add unit.fst).pair step).pair h.snd.snd.snd))))

private theorem checkCode : C N W (fun s ↦ .pair s.rich s.hit) finish := by
  have h := leastModulusForAffinePricing_aux_Run.arg (show
    Fits N W (fun s ↦ .pair s.rich s.hit) from
    ⟨(richFits.1.add (.const 1)).add (.const 1),richFits.2.max (.const 0)⟩)
  have seed := h.fst.fst.snd.fst.fst
  have test : C N W (fun s ↦ .pair s.rich s.hit) (fun s ↦ .bit (decide s.done)) := by
    have a := h.fst.fst.snd.fst.pair ((h.fst.comp candidateCode).pair ((h.fst.comp codeZ).pair h.snd))
    have small := (srcSmall.add ((((ns.add ns).add (.const 1)).add
      (.const 3)).add (.const 1))).add (.const 1)
    refine seed.localSP a (small.mono fun i ↦ ?_) fun D arg ↦ ?_
    · simp [Value.words,Value.integerVector,Value.rats,hit]
    have data := arg.fst.snd
    have y := arg.snd.fst
    have z := arg.snd.snd.fst
    have val := leastModulusForAffinePricing_aux_profitCode data.snd.snd.fst
      data.snd.snd.snd.fst data.snd.snd.snd.snd y
    have mem : SP D (fun s ↦ .bit (decide (s.candidate ∈ s.I.X))) := arg.snd.snd.snd
    have level := (data.fst.matrixVecZ y).heightsEq data.snd.fst
    exact ((z.eqQ (Run.zeroQ D)).disj (mem.conj (level.conj (z.eqQ val)))).iff fun _ ↦ Iff.rfl
  exact test.ite ((seed.fst.bool false).pair (h.fst.comp codeResult)) (h.fst.comp codeAgain)

private theorem validate : ∃ p d e, Stage true id finish p d e := by
  refine invoke true id Function.surjective_id memCode hit finish ?_ checkCode
  intro s c y
  rw [membership]
  simp [eq_comm]

end leastModulusForAffinePricing_aux_State

namespace leastModulusForAffinePricing_aux_Problem

private def initial (I : Problem) : State :=
  ⟨I,1,0,Fin.elim0,0,le_rfl,by rw [Set.range_eq_empty]; exact .start,by omega⟩

private theorem seedCode : C N W src (fun I ↦ I.initial.input false) := by
  have h := leastModulusForAffinePricing_aux_Run.arg fits
  have seed : C N W src (fun _ ↦ Seed.seed true) := h.fst
  have zero : C N W src (fun _ ↦ .idx 0) :=
    (seed.fst.sub seed.fst).congr fun _ ↦ rfl
  have yes := seed.fst.bool true
  refine yes.pair ((seed.fst.bool false).pair
    (yes.pair (h.pair (seed.pair (zero.vec ?_)))))
  intro r l i
  exact i.congr fun a ↦ a.2.elim0

private def Terminal (I : Problem) (y : Value) (b : ℕ) :=
  ∃ z q j L, leastModulusForAffinePricing_aux_trials I.X I.F I.t I.a I.count L j b ∧
    1 ≤ j ∧ ExactPriceCertificate I.X I.F I.t I.a j z q ∧
    y = .pair (.pair (.idx j) (.pair (.rat z) (.rats q)))
      (leastModulusForAffinePricing_aux_answer I.l I.u z)

private def Sized (I : Problem) (d e : ℕ) (a : Cost) :=
  a.time ≤ (I.N+2)^d ∧ a.bits ≤ (I.W+2)^e

private def fuel (I : Problem) := I.big * (2*(I.levels+I.m)+3)

end leastModulusForAffinePricing_aux_Problem

namespace leastModulusForAffinePricing_aux_State

private def test : ICode := .rational (.prim .fst)

private def select : ICode := .comp (.rational (.prim .snd)) test

private def flag (s : State) (b : Bool) := Cost.step (s.ready b) (.bit true)

private def read (s : State) (b : Bool) :=
  (Cost.step (s.ready b) (.pair (.bit b) s.rich)).join
    (.step (.pair (.bit b) s.rich) (.bit b))

private def wrap (y : Value) := Value.pair (.bit false) y

private def stopCost (y : Value) := Cost.step (wrap y) (.bit false)

private def stripCost (y : Value) := Cost.step (wrap y) y

private def full (s : State) (b : Bool) (c : Cost) := (s.flag b).join ((s.read b).join c)

private def spent (s : State) (b : Bool) := s.b + if b then s.charge false else 0

private def rank (s : State) (b : Bool) := 2*(s.r+s.j)+b.toNat

private theorem flagExec (s : State) (b : Bool) :
    IExec test (s.ready b) (s.flag b) (.bit true) := .rational (.prim rfl)

private theorem readExec (s : State) (b : Bool) :
    IExec select (s.ready b) (s.read b) (.bit b) :=
  .comp (.rational (.prim rfl)) (.rational (.prim rfl))

private theorem stopExec (y : Value) :
    IExec test (wrap y) (stopCost y) (.bit false) := .rational (.prim rfl)

private theorem fullCalls (s : State) (b : Bool) (c : Cost) :
    (s.full b c).calls = c.calls := by simp [full,read,flag,Cost.join,Cost.step]

private theorem overhead (d₀ d₁ e₀ e₁ : ℕ) :
    ∃ d e, (∀ (s : State) b c, s.I.Sized (if b then d₁ else d₀)
        (if b then e₁ else e₀) c → s.I.Sized d e (s.full b c)) ∧
      ∀ s : State, s.I.Sized d e (stopCost s.result) ∧ s.I.Sized d e (stripCost s.result) := by
  have f := (readyCode false).fit
  have g := (readyCode false).snd.fit
  have r := codeResult.fit
  have a := ((f.1.add (.const 1)).add (.const 1)).pow 2
  have t := ((((f.1.add g.1).add (.const 1)).pow 2).add
    (((g.1.add (.const 1)).add (.const 1)).pow 2)).add (.const 1)
  have u := (f.2.max (.const 0))
  have v := (f.2.max g.2).max (g.2.max (.const 0))
  have w := ((Small.const 1).add r.1).add (.const 1)
  have z := (Small.const 0).max r.2
  have h : Time N fun s ↦ (s.N+2)^d₀ := (Small.base.add (.const 2)).pow _
  have j : Time W fun s ↦ (s.W+2)^e₀ := (Small.base.add (.const 2)).pow _
  obtain ⟨d,hd⟩ := Time.bound ((((a.add ((t.add (h.max ((Small.base.add (.const 2)).pow d₁))).add
    (.const 1))).add (.const 1)).max (((w.add (.const 1)).add (.const 1)).pow 2)).max
      (((w.add r.1).add (.const 1)).pow 2))
  obtain ⟨e,he⟩ := Time.bound (((u.max (v.max (j.max ((Small.base.add (.const 2)).pow e₁)))).max
    (z.max (.const 0))).max (z.max r.2))
  have aux (s : State) : s.I.Sized d e (s.full false
      ⟨max ((s.N+2)^d₀) ((s.N+2)^d₁),0,0,max ((s.W+2)^e₀) ((s.W+2)^e₁)⟩) ∧
      s.I.Sized d e (stopCost s.result) ∧ s.I.Sized d e (stripCost s.result) :=
    ⟨⟨(max_le_iff.mp (max_le_iff.mp (hd s)).1).1,(max_le_iff.mp (max_le_iff.mp (he s)).1).1⟩,
     ⟨(max_le_iff.mp (max_le_iff.mp (hd s)).1).2,(max_le_iff.mp (max_le_iff.mp (he s)).1).2⟩,
     (max_le_iff.mp (hd s)).2,(max_le_iff.mp (he s)).2⟩
  refine ⟨d,e,?_,fun s ↦ (aux s).2⟩
  intro s b c hc
  have ha := (aux s).1
  cases b <;> simp only [leastModulusForAffinePricing_aux_Problem.Sized,full,flag,read,
    Cost.join,Cost.step,N,W,ready,Value.words,Value.width,Bool.false_eq_true,ite_false,ite_true]
    at ha hc ⊢ <;> omega

end leastModulusForAffinePricing_aux_State

namespace leastModulusForAffinePricing_aux_State

private def Move (s : State) (b : Bool) (d e : ℕ) (a : Cost) (x : Value) :=
  s.I.Sized d e a ∧
    ((∃ (t : State) (b' : Bool), t.I = s.I ∧ s.rank b < t.rank b' ∧
      t.spent b' = s.spent b + a.calls ∧ (b' = true → t.correct) ∧ x = t.input b') ∨
    ∃ y B, x = wrap y ∧ s.I.Terminal y B ∧ s.spent b + a.calls ≤ B+1 ∧
      s.I.Sized d e (stopCost y) ∧ s.I.Sized d e (stripCost y))

private def Body (p : Program) (d e : ℕ) :=
  ∀ (s : State) (b : Bool), (b = true → s.correct) → ∀ post : Cost → Value → Prop,
    (∀ c x, s.Move b d e ((s.flag b).join c) x → post c x) →
    Both s.I p (s.ready b) post

private theorem bodyCode : ∃ p d e, Body p d e := by
  obtain ⟨p,d₀,e₀,hp⟩ := leastModulusForAffinePricing_aux_Choice.optimize
  obtain ⟨q,d₁,e₁,hq⟩ := validate
  obtain ⟨d,e,bound,last⟩ := overhead d₀ d₁ e₀ e₁
  refine ⟨.branch (.code select) q p,d,e,?_⟩
  intro s b ok post h
  apply selectRun (s.readExec b)
  cases b
  · apply hp
    rintro r rfl c hc ht hw
    apply h
    refine ⟨bound r.s false c ⟨ht,hw⟩,.inl ?_⟩
    change ∃ (t : State) (b' : Bool), t.I = r.s.I ∧ r.s.rank false < t.rank b' ∧
      t.spent b' = r.s.spent false + (r.s.full false c).calls ∧
      (b' = true → t.correct) ∧ r.out = t.input b'
    rw [fullCalls,hc,leastModulusForAffinePricing_aux_Choice.out]
    split
    · exact ⟨r.s,true,rfl,by simp [rank],by simp [spent],fun _ ↦ by assumption,rfl⟩
    next bad =>
      obtain ⟨t,eq,inc,a,out⟩ := r.advance bad
      exact ⟨t,false,eq,by simp [rank,inc],by simp [spent,a],by simp,out⟩
  apply hq
  intro i eq c hc ht hw
  change i = s at eq
  subst i
  have yes := ok rfl
  have total : s.spent true + (s.full true c).calls = s.b+1 := by
    rw [fullCalls,hc]
    simp only [spent,charge,ite_true]
    cases s.I.count <;> simp
  apply h
  refine ⟨bound s true c ⟨ht,hw⟩,?_⟩
  unfold finish
  split
  next done =>
    obtain ⟨cert,eq⟩ := s.success yes done
    exact .inr ⟨s.result,s.b,rfl,⟨s.z,s.q,s.j,Set.range s.xs,s.path,s.hj,cert,by
      unfold result; rw [eq]⟩,total.le,last s⟩
  next bad =>
    obtain ⟨t,eq,inc,a,out⟩ := s.failure yes bad
    exact .inl ⟨t,false,eq,by simp [rank,inc]; omega,by
      change t.spent false = s.spent true + (s.full true c).calls
      rw [total]; simp [spent,a],by simp,out⟩

end leastModulusForAffinePricing_aux_State

namespace leastModulusForAffinePricing_aux_Problem

open leastModulusForAffinePricing_aux_State
open leastModulusForAffinePricing_aux_State.Cursor
open leastModulusForAffinePricing_aux_work

private def height (r : Cursor) := r.s.I.big * r.s.rank r.b + r.i

private def tick (r : Cursor) := Cost.step r.x (.bit true)

private theorem tickExec (r : Cursor) : IExec test r.x (tick r) (.bit true) :=
  .rational (.prim rfl)

private theorem room (r : Cursor) : height r + 2 ≤ r.s.I.fuel := by
  have lt := r.lt.trans_le r.s.cap
  have pos : 1 ≤ r.s.I.big := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) lt)
  have rank : r.s.rank r.b + 2 ≤ 2*(r.s.I.levels+r.s.I.m)+3 := by
    have ⟨h,g⟩ := r.s.bound
    unfold leastModulusForAffinePricing_aux_State.rank
    cases r.b <;> simp <;> omega
  apply le_trans _ (Nat.mul_le_mul_left r.s.I.big rank)
  rw [Nat.mul_add]
  unfold height
  omega

private def Next (r : Cursor) (d e : ℕ) (a : Cost) (x : Value) :=
  r.s.I.Sized d e a ∧
    ((∃ t : Cursor, t.s.I = r.s.I ∧ height r < height t ∧
      t.s.spent t.b = r.s.spent r.b + a.calls ∧ (t.b = true → t.s.correct) ∧ x = t.x) ∨
    ∃ y B, x = wrap y ∧ r.s.I.Terminal y B ∧ r.s.spent r.b + a.calls ≤ B+1 ∧
      r.s.I.Sized d e (stopCost y) ∧ r.s.I.Sized d e (stripCost y))

private def Advance (p : Program) (d e : ℕ) :=
  ∀ r : Cursor, (r.b = true → r.s.correct) → ∀ post : Cost → Value → Prop,
    (∀ c x, Next r d e ((tick r).join c) x → post c x) →
    Both r.s.I p r.x post

private theorem scanCost {p : ICode} {a : Cursor → Cost}
    (run : ∀ r : Cursor, IExec p r.x (a r) r.y)
    (time : Time T fun r ↦ (a r).time) (bits : Time U fun r ↦ (a r).bits) (d e : ℕ) :
    ∃ D E, ∀ r : Cursor,
      (∀ c, r.s.I.Sized d e c → r.s.I.Sized D E c) ∧
      ∀ c, (r.s.I.Sized d e c ∨ ∃ z, r.y = wrap z ∧ c = (stopCost z).join (stripCost z)) →
        r.s.I.Sized D E ((tick r).join ((a r).join c)) := by
  have comp : C T U x y := ⟨p,a,run,time,bits⟩
  have u := comp.inp
  have v := comp.fit
  have t : Time T fun r ↦ (T r+2)^d := (Small.base.add (.const 2)).pow _
  have b : Time U fun r ↦ (U r+2)^e := (Small.base.add (.const 2)).pow _
  have left := ((u.1.add (.const 1)).add (.const 1)).pow 2
  have right := ((((v.1.add (.const 1)).add (.const 1)).pow 2).add
    (((v.1.add v.1).add (.const 1)).pow 2)).add (.const 1)
  obtain ⟨D,hD⟩ := Time.bound (t.max ((left.add
    ((time.add (t.max right)).add (.const 1))).add (.const 1)))
  obtain ⟨E,hE⟩ := Time.bound (b.max ((u.2.max (.const 0)).max (bits.max (b.max v.2))))
  refine ⟨D,E,fun r ↦ ?_⟩
  obtain ⟨td,tu⟩ := max_le_iff.mp (hD r)
  obtain ⟨be,bu⟩ := max_le_iff.mp (hE r)
  refine ⟨fun c hc ↦ ⟨hc.1.trans td,hc.2.trans be⟩,fun c hc ↦ ?_⟩
  have cap : c.time ≤ max ((T r+2)^d)
      (((r.y.words+1+1)^2+(r.y.words+r.y.words+1)^2)+1) ∧
      c.bits ≤ max ((U r+2)^e) r.y.width := by
    rcases hc with h|⟨z,hz,rfl⟩
    · exact ⟨h.1.trans (le_max_left _ _),h.2.trans (le_max_left _ _)⟩
    rw [hz]
    constructor
    · apply le_trans _ (le_max_right ..)
      exact Nat.add_le_add_right (Nat.add_le_add le_rfl
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left
          (by simp [wrap,Value.words]; omega) _) _) _)) _
    apply le_trans _ (le_max_right ..)
    simp [stopCost,stripCost,Cost.join,Cost.step,wrap,Value.width]
  exact ⟨le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.add_le_add (Nat.add_le_add le_rfl cap.1) le_rfl)) le_rfl) tu,
    le_trans (max_le_max le_rfl (max_le_max le_rfl cap.2)) bu⟩

private theorem advance : ∃ p d e, Advance p d e := by
  obtain ⟨q,d,e,body⟩ := bodyCode
  obtain ⟨p,a,run,time,bits⟩ := prep
  obtain ⟨D,E,h⟩ := scanCost run time bits d e
  let pop := ICode.rational (.prim .snd)
  refine ⟨.comp (.code p) (.branch (.code test) q (.code pop)),D,E,?_⟩
  intro r ok post k
  have paid (c : Cost) :
      ((tick r).join ((a r).join c)).calls = c.calls := by
    simp [tick,Cost.step,Cost.join,(Seed.Integral.noCalls (run r)).1]
  apply pairRun (run r)
  by_cases last : r.i+1 = r.s.count
  · rw [show r.y = r.s.ready r.b from ite_eq_left last]
    apply selectRun (r.s.flagExec r.b)
    apply body r.s r.b ok
    intro c z hz
    apply k
    refine ⟨(h r).2 _ (.inl hz.1),?_⟩
    rw [paid]
    rcases hz.2 with ⟨t,b,eq,lt,spent,yes,out⟩|⟨y,B,eq,term,calls,last',strip⟩
    · refine .inl ⟨⟨t,b,0,t.posCount⟩,eq,?_,spent,yes,out⟩
      change height r < t.I.big * t.rank b + 0
      rw [eq,add_zero]
      have u := Nat.mul_le_mul_left r.s.I.big lt
      rw [Nat.mul_succ] at u
      exact lt_of_lt_of_le (Nat.add_lt_add_left (r.lt.trans_le r.s.cap) _) u
    exact .inr ⟨_,_,eq,term,calls,(h r).1 _ last',(h r).1 _ strip⟩
  let t : Cursor := ⟨r.s,r.b,r.i+1,lt_of_le_of_ne r.lt last⟩
  have eq : r.y = wrap t.x := ite_eq_right last
  rw [eq]
  apply selectRun (stopExec t.x)
  have strip : IExec pop (wrap t.x) (stripCost t.x) t.x := .rational (.prim rfl)
  apply codeRun strip
  apply k
  refine ⟨(h r).2 _ (.inr ⟨_,eq,rfl⟩),.inl ⟨t,rfl,?_,?_,ok,rfl⟩⟩
  · exact Nat.lt_succ_self _
  rw [paid]
  simp [t,stopCost,stripCost,Cost.join,Cost.step]

private def Trace (I : Problem) (b d e f l : ℕ) (a : Fin l → Cost) (last : Cost) (z : Value) :=
  l ≤ f ∧ (∀ i, I.Sized d e (a i)) ∧ I.Sized d e last ∧
    ∃ y B, z = wrap y ∧ I.Terminal y B ∧ b + (Cost.many a).calls + last.calls ≤ B+1 ∧
      I.Sized d e (stripCost y)

private theorem prepend {I : Problem} {b d e f l : ℕ} {a : Fin l → Cost} {last : Cost}
    {z : Value} {c : Cost} (hc : I.Sized d e c) (h : I.Trace (b+c.calls) d e f l a last z) :
    I.Trace b d e (f+1) (l+1) (Fin.cons (α := fun _ ↦ Cost) c a) last z := by
  obtain ⟨le,h,hl,y,B,rfl,T,paid,hb⟩ := h
  refine ⟨Nat.succ_le_succ le,?_,hl,y,B,rfl,T,?_,hb⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hc
    | succ j => simpa using h j
  simpa [Cost.many,Fin.sum_univ_succ,add_assoc] using paid

private theorem loop {p : Program} {d e : ℕ} (body : Advance p d e) (f : ℕ) (r : Cursor)
    (ok : r.b = true → r.s.correct) (enough : r.s.I.fuel ≤ f + height r)
    (post : ∀ l : ℕ, (Fin l → Cost) → Cost → Value → Prop)
    (k : ∀ l a last z, r.s.I.Trace (r.s.spent r.b) d e f l a last z → post l a last z) :
    loopRequests (withOracle r.s.I.call (.code test)) (withOracle r.s.I.call p) f r.x post := by
  induction f generalizing r post with
  | zero => have := room r; omega
  | succ f ih =>
    rw [loopRequests,withOracle,RequestBatch.iexec (tickExec r)]
    refine (body r ok _ ?_).1
    intro c x move
    obtain ⟨hc,go|stop⟩ := move
    · obtain ⟨t,eq,inc,paid,yes,rfl⟩ := go
      have rem : t.s.I.fuel ≤ f + height t := by rw [eq]; omega
      have rec' := ih t yes rem
      rw [eq,paid] at rec'
      apply rec'
      intro l a last z tr
      exact k _ _ _ _ (prepend hc tr)
    obtain ⟨y,B,rfl,T,paid,hl,hw⟩ := stop
    cases f with
    | zero => have := room r; omega
    | succ g =>
      rw [loopRequests,RequestBatch.iexec (stopExec y)]
      apply k
      apply prepend hc
      refine ⟨Nat.zero_le _,fun i ↦ i.elim0,hl,y,B,rfl,T,?_,hw⟩
      simpa [Cost.many,stopCost,Cost.step] using paid

private theorem stopOps {I : Problem} {p : Program} {y z : Value} {a : ℕ}
    (op : PricingOperations I.call (.whileLoop (.code test) p) (wrap y) a z) :
    a ≤ (stopCost y).time ∧ z = wrap y := by
  cases op with
  | stop h => exact ⟨(code (stopExec y) h).1,rfl⟩
  | step h _ _ => cases (code (stopExec y) h).2

private theorem loopOps {p : Program} {d e : ℕ} (body : Advance p d e) (f : ℕ) (r : Cursor)
    (ok : r.b = true → r.s.correct) (enough : r.s.I.fuel ≤ f + height r)
    {a : ℕ} {z : Value}
    (op : PricingOperations r.s.I.call (.whileLoop (.code test) p) r.x a z) :
    ∃ y, z = wrap y ∧ a + (stripCost y).time ≤ (f+2)*(r.s.I.N+2)^d := by
  induction f generalizing r a with
  | zero => have := room r; omega
  | succ f ih =>
    cases op with
    | stop h => cases (code (tickExec r) h).2
    | step h j rem =>
      have w := (code (tickExec r) h).1
      obtain ⟨c,move,le⟩ := (body r ok (fun c x ↦ Next r d e ((tick r).join c) x)
        (fun _ _ h ↦ h)).2 _ _ j
      have cost := move.1.1
      simp only [Cost.join] at cost
      have mul : (f+1+2)*(r.s.I.N+2)^d = (f+2)*(r.s.I.N+2)^d+(r.s.I.N+2)^d := Nat.succ_mul _ _
      rw [mul]
      rcases move.2 with ⟨t,eq,inc,_,yes,rfl⟩|⟨y,B,rfl,_,_,hl,hw⟩
      · have smaller : t.s.I.fuel ≤ f + height t := by rw [eq]; omega
        have rec' := @ih t yes smaller
        rw [eq] at rec'
        obtain ⟨y,eqy,hy⟩ := rec' rem
        exact ⟨_,eqy,by omega⟩
      obtain ⟨bound,eq⟩ := stopOps (I := r.s.I) rem
      have last := bound.trans hl.1
      have strip := hw.1
      have large := Nat.mul_le_mul_right ((r.s.I.N+2)^d) (show 2 ≤ f+2 from by omega)
      exact ⟨y,eq,by omega⟩

/-- Every active invocation is charged within a single iteration. This includes
all prefixes of runs using different legal choices on earlier requests. -/
private theorem loopWords {p : Program} {d e L : ℕ} (body : Advance p d e) (f : ℕ) (r : Cursor)
    (ok : r.b = true → r.s.correct) (enough : r.s.I.fuel ≤ f + height r)
    (cap : (r.s.I.N+2)^d ≤ L) :
    Visit r.s.I.call L (.comp (.whileLoop (.code test) p) (.code (.rational (.prim .snd)))) r.x := by
  suffices parts : Visit r.s.I.call L (.whileLoop (.code test) p) r.x ∧
      ∀ y, realized r.s.I.call (.whileLoop (.code test) p) r.x y →
        Visit r.s.I.call L (.code (.rational (.prim .snd))) y from .seq parts.1 parts.2
  induction f generalizing r with
  | zero => have := room r; omega
  | succ f ih =>
    have inst := body r ok (fun c x ↦ Next r d e ((tick r).join c) x) (fun _ _ h ↦ h)
    have cost (c x) (h : Next r d e ((tick r).join c) x) :
        (tick r).time ≤ L ∧ c.time ≤ L := by
      have z := h.1.1.trans cap
      simp only [Cost.join] at z
      omega
    obtain ⟨c,x,hc⟩ := inst.some
    have guard : Visit r.s.I.call L (.code test) r.x := .det (tickExec r) (cost c x hc).1
    have step := inst.words L (fun c x h ↦ (cost c x h).2)
    have next (z) (op : realized r.s.I.call p r.x z) :
        Visit r.s.I.call L (.whileLoop (.code test) p) z ∧
        ∀ y, realized r.s.I.call (.whileLoop (.code test) p) z y →
          Visit r.s.I.call L (.code (.rational (.prim .snd))) y := by
      obtain ⟨a,ha⟩ := op
      obtain ⟨_,h,_⟩ := inst.cover _ _ ha
      rcases h.2 with ⟨t,eq,inc,_,yes,rfl⟩|⟨y,B,rfl,_,_,hl,hw⟩
      · have rem : t.s.I.fuel ≤ f + height t := by rw [eq]; omega
        have bound : (t.s.I.N+2)^d ≤ L := by rw [eq]; exact cap
        have rec' := ih t yes rem bound
        rw [eq] at rec'
        exact rec'
      have no : ¬realized r.s.I.call (.code test) (wrap y) (.bit true) := by
        rintro ⟨_,a⟩
        cases (code (stopExec y) a).2
      refine ⟨.again (.det (stopExec y) (hl.1.trans cap)) (fun h ↦ (no h).elim)
        (fun h ↦ (no h).elim),?_⟩
      rintro w ⟨_,a⟩
      rw [(stopOps (I := r.s.I) a).2]
      exact .det (show IExec (.rational (.prim .snd)) (wrap y) (stripCost y) y from
        .rational (.prim rfl)) (hw.1.trans cap)
    refine ⟨.again guard (fun _ ↦ step) (fun _ z hz ↦ (next z hz).1),?_⟩
    rintro y ⟨_,op⟩
    cases op with
    | stop h => cases (code (tickExec r) h).2
    | step _ one rest => exact (next _ ⟨_,one⟩).2 y ⟨_,rest⟩

end leastModulusForAffinePricing_aux_Problem

namespace leastModulusForAffinePricing_aux_Problem

open leastModulusForAffinePricing_aux_State

private theorem aggregate (a : Problem → Cost) (d e : ℕ)
    (ht : Time N fun i ↦ (a i).time) (hb : Time W fun i ↦ (a i).bits) :
    ∃ D E, ∀ (I : Problem) (l : ℕ) (c : Fin l → Cost) (u v : Cost),
      l ≤ I.fuel → (∀ i, I.Sized d e (c i)) → I.Sized d e u → I.Sized d e v →
      ((a I).join (((Cost.many c).join u).join v)).time ≤ (I.big+2)^D ∧
      ((a I).join (((Cost.many c).join u).join v)).bits ≤ (I.W+2)^E := by
  have n : Time big N := Small.base.mono fun I ↦ Nat.le_self_pow (Nat.succ_ne_zero _) _
  obtain ⟨h,k⟩ := ht.bound
  have init : Time big (fun i ↦ (a i).time) := ((n.add (.const 2)).pow h).mono k
  have sums : Time big fun I ↦ I.levels + I.m :=
    n.mono fun I ↦ by have := I.work; omega
  have f : Time big fuel := Small.base.mul (((Small.const 2).mul sums).add (.const 3))
  have x : Time big fun I ↦ (I.N+2)^d := (n.add (.const 2)).pow _
  have y : Time W fun I ↦ (I.W+2)^e := (Small.base.add (.const 2)).pow _
  have steps := (f.mul x).add ((f.add (.const 1)).pow 2)
  obtain ⟨D,hD⟩ := Time.bound ((init.add ((((steps.add x).add (.const 1)).add x).add
    (.const 1))).add (.const 1))
  obtain ⟨E,hE⟩ := Time.bound (hb.max ((y.max y).max y))
  refine ⟨D,E,?_⟩
  intro I l c u v le ch uh vh
  have sum : ∑ i, (c i).time ≤ I.fuel * (I.N+2)^d := calc
    _ ≤ ∑ _i : Fin l, (I.N+2)^d := sum_le_sum fun i _ ↦ (ch i).1
    _ = l * (I.N+2)^d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ le
  have m : (Cost.many c).time ≤ I.fuel * (I.N+2)^d + (I.fuel+1)^2 :=
    Nat.add_le_add sum (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)
  have w : (Cost.many c).bits ≤ (I.W+2)^e := by
    simp only [Cost.many]
    exact Finset.sup_le fun i _ ↦ (ch i).2
  exact ⟨le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m uh.1) le_rfl)
        vh.1) le_rfl)) le_rfl) (hD I),
    le_trans (max_le_max le_rfl (max_le_max (max_le_max w uh.2) vh.2)) (hE I)⟩

end leastModulusForAffinePricing_aux_Problem

namespace leastModulusForAffinePricing_aux_Problem

open leastModulusForAffinePricing_aux_State
open leastModulusForAffinePricing_aux_work

private theorem opBudget {a : Problem → Cost} (ht : Time N fun i ↦ (a i).time) (d : ℕ) :
    ∃ c, ∀ I : Problem, (a I).time + (I.fuel+2)*(I.N+2)^d ≤ I.N^(I.k+c) := by
  have sums : Time N fun I ↦ I.levels+I.m :=
    Small.base.mono fun I ↦ by have := I.work; omega
  have x : Time N fun I ↦ (I.N+2)^d := (Small.base.add (.const 2)).pow _
  obtain ⟨h,bound⟩ := Time.bound (ht.add ((((Small.const 2).mul sums).add (.const 5)).mul x))
  refine ⟨1+2*h,fun I ↦ ?_⟩
  have base : 2 ≤ I.N := by unfold N; omega
  have pos : 1 ≤ I.big := Nat.one_le_pow _ _ (by omega)
  have l : I.fuel + 2 ≤ I.big * (2*(I.levels+I.m)+5) := by
    unfold fuel
    rw [show 2*(I.levels+I.m)+5 = 2*(I.levels+I.m)+3+2 by omega,Nat.mul_add I.big (2*(I.levels+I.m)+3) 2]
    omega
  calc
    _ ≤ I.big * (a I).time + (I.big * (2*(I.levels+I.m)+5)) * (I.N+2)^d :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ pos) (Nat.mul_le_mul_right _ l)
    _ ≤ I.big * (I.N+2)^h := by
      rw [Nat.mul_assoc,← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (bound I)
    _ ≤ I.big * (I.N^2)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = I.N^(I.k+(1+2*h)) := by rw [big,← pow_mul,← pow_add,Nat.add_assoc]

private theorem search : ∃ (p : Program) (c d e : ℕ), ∀ (I : Problem) (post : Cost → Value → Prop),
    (∀ (a : Cost) y b, I.Terminal y b → a.calls ≤ b+1 →
      (∀ ops, PricingOperations I.call p I.src ops y → ops ≤ I.N^(I.k+c)) →
      PricingWordBound I.call p I.src (I.N^d) →
      a.time ≤ (I.big+2)^d → a.bits ≤ (I.W+2)^e → post a y) →
      withOracle I.call p I.src post := by
  obtain ⟨r,a,init,ht,hb⟩ := seedCode
  obtain ⟨p,d,e,body⟩ := advance
  obtain ⟨D,E,combined⟩ := aggregate a d e ht hb
  obtain ⟨C₀,limit⟩ := opBudget (a := a) ht d
  obtain ⟨k₀,words⟩ := Time.bound (ht.max ((Small.base.add (.const 2)).pow d))
  refine ⟨.comp (.code r) (.comp (.whileLoop (.code test) p)
    (.code (.rational (.prim .snd)))),C₀,max D (2*k₀),E,?_⟩
  intro I post k
  let start : Cursor := ⟨I.initial,false,0,I.initial.posCount⟩
  have enough : I.fuel ≤ I.fuel + height start := Nat.le_add_right _ _
  simp only [withOracle,RunSpec.comp,RequestBatch.iexec (init I)]
  refine ⟨I.fuel,?_⟩
  apply loop body I.fuel start (by simp [start]) enough
  intro l c u z tr
  obtain ⟨le,ch,uh,y,b,rfl,sol,calls,vh⟩ := tr
  have strip (v : Value) : IExec (.rational (.prim .snd)) (wrap v) (stripCost v) v :=
    .rational (.prim rfl)
  rw [RequestBatch.iexec (strip y)]
  obtain ⟨t,w⟩ := combined I l c u _ le ch uh vh
  have hN : 2 ≤ I.N := by unfold N; omega
  have small := (words I).trans (show (I.N+2)^k₀ ≤ I.N^(max D (2*k₀)) from calc
    _ ≤ (I.N^2)^k₀ := Nat.pow_le_pow_left (by nlinarith) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (le_max_right ..))
  have visit : Visit I.call (I.N^(max D (2*k₀))) (.comp (.code r)
      (.comp (.whileLoop (.code test) p) (.code (.rational (.prim .snd))))) I.src := by
    refine .seq (.det (init I) (max_le_iff.mp small).1) ?_
    rintro z ⟨_,op⟩
    rw [(code (init I) op).2]
    exact loopWords body I.fuel start (by simp [start]) enough (max_le_iff.mp small).2
  refine k _ y b sol ?_ ?_ visit.sound (t.trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..))) w
  · simpa [Cost.join,stripCost,Cost.step,(Seed.Integral.noCalls (init I)).1,spent,initial,start]
      using calls
  intro ops run
  cases run with
  | comp h j =>
    obtain ⟨first,rfl⟩ := code (init I) h
    cases j with
    | comp m n =>
      obtain ⟨v,rfl,small⟩ := loopOps body I.fuel start (by simp [start]) enough m
      have last := (code (strip v) n).1
      change _ + _ ≤ (I.fuel+2)*(I.N+2)^d at small
      exact le_trans (Nat.add_le_add first (le_trans (Nat.add_le_add_left last _) small)) (limit I)

end leastModulusForAffinePricing_aux_Problem
end leastModulusForAffinePricing_aux_data
open leastModulusForAffinePricing_aux_data

/-- Uniform resource bounds for Proposition 18.5. The same exponent controls
the size of each intermediate value and the total work per search over square
systems. The postcondition allows either bound to be used by the caller. -/
theorem leastModulusForAffinePricing_aux_uniform :
    ∃ (program : Program) (c d e : ℕ), ∀ (k₀ : ℕ) {n : ℕ} (F : Matrix (Fin k₀) (Fin n) ℤ)
      (t : Fin k₀ → ℤ) (p ℓ u : Fin n → ℤ) (X : Set (Fin n → ℤ)) (M : ℕ),
      ℓ ≤ u → X ⊆ Set.Icc ℓ u → 1 ≤ M → ExactMixtures X F t (refinedProfit p ℓ u) M →
      let levels := (F.mulVec '' X).ncard
      let input := start (sliceInput F t p ℓ u)
      ∀ countOptimizations : Bool,
        let call := fun query cost reply ↦
          pricingOracle X F t countOptimizations query cost reply ∧
            ∀ (j : ℕ) (v : Value), query = .pair (.bit true) (.pair (.idx j) v) → j ≤ M
        let result := fun (cost : Cost) (out : Value) ↦
          ∃ (m : ℕ) (price answer : Value), out = .pair price answer ∧
            m ≤ M ∧ PriceReply X F t p ℓ u m price ∧ MaxReply (exactSlice X F t) p answer ∧
            cost.calls ≤ (if countOptimizations then levels + m else m) ∧
            let Npr := n + levels + m + k₀ + 2
            (∀ ops, PricingOperations call program input ops out → ops ≤ Npr^(k₀ + c)) ∧
            PricingWordBound call program input (Npr^d) ∧
            cost.time ≤ (Npr^(k₀ + 1) + 2)^d ∧
            cost.bits ≤ (n + k₀ + input.width + m.size + 2)^e
        ∀ post : Cost → Value → Prop, (∀ cost out, result cost out → post cost out) →
          withOracle call program input post := by
  obtain ⟨program,c,d,e,run⟩ := leastModulusForAffinePricing_aux_Problem.search
  refine ⟨program,c,d,e,?_⟩
  intro k₀ n F t p ℓ u X M order box hM mix levels input count call result post finish
  have fin := (Set.finite_Icc ℓ u).subset box
  obtain ⟨m,le,pos,existsCert,least⟩ := leastModulusForAffinePricing_aux_least fin hM mix
  let I : leastModulusForAffinePricing_aux_Problem :=
    ⟨n,k₀,F,t,p,ℓ,u,X,M,m,count,order,box,le,pos,existsCert,least⟩
  apply run I
  rintro cost y b ⟨z,q,j,L,steps,hj,cert,rfl⟩ calls ops words time bits
  apply finish
  obtain ⟨incl,_,lower,budget⟩ := leastModulusForAffinePricing_aux_budget fin steps
  obtain ⟨v,w,hv⟩ := existsCert
  have eq := le_antisymm (lower m pos v w hv) (least j hj z q cert)
  subst j
  obtain ⟨price,answer⟩ := leastModulusForAffinePricing_aux_reply box pos cert least
  refine ⟨m,_,_,rfl,le,price,answer,calls.trans (budget.trans ?_),ops,words,time,bits⟩
  cases count
  · exact le_rfl
  exact Nat.add_le_add_right (Set.ncard_le_ncard (Set.image_mono incl) (fin.image _)) _

end GroupOptimization.DeltaModularIP.StableBox
end
