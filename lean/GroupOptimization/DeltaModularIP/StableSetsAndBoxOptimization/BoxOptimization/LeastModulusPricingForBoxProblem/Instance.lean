import GroupOptimization.DeltaModularIP.ApproximationByTUBlocks.Approximation
import GroupOptimization.DeltaModularIP.BoundedDistanceToRegularity
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.Interface
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.NearSignedBlocks
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.LeastModulusPricingForBoxProblemHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.SplittingInTheoremC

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

namespace leastModulusPricingForBoxProblem_aux_data

open Finset

/-- One batch in each component. Zero components can be left in the remainder. -/
private theorem leastModulusPricingForBoxProblem_aux_batch {B a : ℕ}
    {Y : Submodule ℤ (Fin n → ℤ)} {F : Matrix (Fin k) (Fin n) ℤ}
    (h : SplittingBound Y F B) (large : (B + 1).factorial ≤ a)
    (z : Fin n → ℤ) (hz : z ∈ Y) (p : Fin k → ℤ) (hp : F *ᵥ z = (a : ℤ) • p) :
    ∃ y ∈ Y, F *ᵥ y = (B.factorial : ℤ) • p ∧ Conformal z y := by
  by_cases zero : p = 0
  · exact ⟨0,Y.zero_mem,by simp [zero],fun i ↦ ⟨min_le_left ..,le_max_left ..⟩⟩
  obtain ⟨r,q,d,hd,hq,hr⟩ := Shared.Gain.primitive_gain p zero
  have pos : 0 < a := (Nat.factorial_pos _).trans_le large
  have prod : F *ᵥ z = ((a * d : ℕ) : ℤ) • r := by
    rw [hp,hr,← mul_smul,Nat.cast_mul]
  obtain ⟨l,f,parts,eq⟩ := (splittingFromLongestPartitions_aux_bound.mp h).2
    z hz r q (a*d) (Nat.mul_pos pos hd) hq prod
  choose w hw le step using eq
  have gain (U : Finset (Fin l)) :
      F *ᵥ (∑ i ∈ U, f i) = ((∑ i ∈ U, w i : ℕ) : ℤ) • r := by
    rw [mulVec_sum,Nat.cast_sum,sum_smul]
    exact sum_congr rfl fun i _ ↦ step i
  have count : ∑ i, w i = a*d := by
    have e := congrArg (fun v ↦ q ⬝ᵥ v) (gain univ)
    rw [parts.total,prod,dotProduct_smul,dotProduct_smul,hq,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one] at e
    exact_mod_cast e.symm
  have enough : B * B.factorial + d * B.factorial ≤ ∑ i, w i := by
    rw [count]
    have bd : B + d ≤ (B+1)*d := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right B hd) d
    calc
      _ = (B + d) * B.factorial := (Nat.add_mul ..).symm
      _ ≤ (B+1) * d * B.factorial := Nat.mul_le_mul_right _ bd
      _ = (B+1).factorial * d := by rw [Nat.factorial_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ large
  obtain ⟨U,_,size⟩ := Shared.Gain.lots univ w h.1 (fun i _ ↦ ⟨hw i,le i⟩) d enough
  refine ⟨_,Y.sum_mem (fun i _ ↦ parts.mem i),?_,parts.splittingFromLongestPartitions_aux_subsum U⟩
  rw [gain,size,hr,← mul_smul,Nat.cast_mul,mul_comm]

/-- A common factorial synchronizes the component levels, even when their
primitive directions have different contents. -/
private theorem leastModulusPricingForBoxProblem_aux_product
    {I : Type} {N K : I → ℕ} {B : ℕ}
    (e : (Σ i, Fin (N i)) ≃ Fin n) (f : (Σ i, Fin (K i)) ≃ Fin k)
    (Y : Submodule ℤ (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ)
    (Y' : ∀ i, Submodule ℤ (Fin (N i) → ℤ)) (F' : ∀ i, Matrix (Fin (K i)) (Fin (N i)) ℤ)
    (mem : ∀ z, z ∈ Y ↔ ∀ i, (fun j ↦ z (e ⟨i,j⟩)) ∈ Y' i)
    (blocks : ∀ z i j, (F *ᵥ z) (f ⟨i,j⟩) = (F' i *ᵥ (fun l ↦ z (e ⟨i,l⟩))) j)
    (split : ∀ i, SplittingBound (Y' i) (F' i) B) :
    SplittingBound Y F (B + 1).factorial := by
  refine splittingFromLongestPartitions_aux_bound.mpr
    ⟨Nat.factorial_pos _, LatticeCuts.splittingFromLongestPartitions_aux_splits ?_⟩
  intro z hz p q a _ gain large
  have cut (i : I) := leastModulusPricingForBoxProblem_aux_batch (split i) large.le
    (fun j ↦ z (e ⟨i,j⟩)) ((mem z).mp hz i) (fun j ↦ p (f ⟨i,j⟩)) (by
      ext j
      rw [← blocks,gain]
      rfl)
  choose y hy eq conf using cut
  let v : Fin n → ℤ := fun j ↦ y (e.symm j).1 (e.symm j).2
  have read (i : I) : (fun j ↦ v (e ⟨i,j⟩)) = y i :=
    funext fun j ↦ congrArg (fun w : Σ i, Fin (N i) ↦ y w.1 w.2) (e.symm_apply_apply ⟨i,j⟩)
  refine ⟨v,B.factorial,Nat.factorial_pos _,lt_of_le_of_lt (Nat.factorial_le (Nat.le_succ B)) large,
    (mem v).mpr (fun i ↦ (read i).symm ▸ hy i),?_,?_⟩
  · ext j
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective j
    rw [blocks,read,eq]
    rfl
  · intro j
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective j
    rw [show v (e ⟨i,j⟩) = y i j from congrFun (read i) j]
    exact conf i j

/-- The same affine search works on every product slice. Its input contains
the combined level rows and the narrowed bounds, and omits the splitting data. -/
theorem leastModulusPricingForBoxProblem_aux_search :
    ∃ (search : Program) (c : ℕ), ∀ k : ℕ, ∃ d e : ℕ, ∀ {n m B W K : ℕ}
      {G I : Type} [AddCommGroup G] [Fintype G] {N R : I → ℕ}
      (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
      (b : Fin m → ℤ) (t : Fin k → ℤ) (γ : (Fin n → ℤ) →+ G) (r : G)
      (p l u : Fin n → ℤ), l ≤ u → (∀ i, u i - l i ≤ (W : ℤ)) →
      (∀ i j, (F i j).natAbs ≤ K) →
      ∀ (x : (Σ i, Fin (N i)) ≃ Fin n) (y : (Σ i, Fin (R i)) ≃ Fin k)
        (Y : ∀ i, Submodule ℤ (Fin (N i) → ℤ)) (F' : ∀ i, Matrix (Fin (R i)) (Fin (N i)) ℤ),
        (∀ z, z ∈ kerZ T ↔ ∀ i, (fun j ↦ z (x ⟨i,j⟩)) ∈ Y i) →
        (∀ z i j, (F *ᵥ z) (y ⟨i,j⟩) = (F' i *ᵥ (fun h ↦ z (x ⟨i,h⟩))) j) →
        (∀ i, SplittingBound (Y i) (F' i) B) →
        let X := labelledBox T b γ r l u
        let M := 2 * (k+1) * scaledBound G (B+1).factorial
        let levels := (F.mulVec '' X).ncard
        levels ≤ (2 * (n * (K * W)) + 1)^k ∧ ∀ count : Bool,
          withOracle (fun query cost reply ↦ pricingOracle X F t count query cost reply ∧
            ∀ (j : ℕ) (c : Value), query = .pair (.bit true) (.pair (.idx j) c) → j ≤ M)
            search (start (sliceInput F t p l u)) fun cost out ↦
              ∃ (j : ℕ) (price answer : Value), out = .pair price answer ∧
                j ≤ M ∧ PriceReply X F t p l u j price ∧ MaxReply (exactSlice X F t) p answer ∧
                cost.calls ≤ (if count then levels + j else j) ∧
                (∀ ops, PricingOperations (fun query cost reply ↦
                  pricingOracle X F t count query cost reply ∧
                    ∀ (j : ℕ) (v : Value), query = .pair (.bit true) (.pair (.idx j) v) → j ≤ M)
                    search (start (sliceInput F t p l u)) ops out →
                  ops ≤ (n + levels + j + k + 2)^(k + c)) ∧
                cost.time ≤ (n + levels + j + 2)^d ∧
                cost.bits ≤ (n + k + (start (sliceInput F t p l u)).width + j.size + 2)^e := by
  obtain ⟨search,c,e,spec⟩ := leastModulusForAffinePricing_aux_fixedRows
  refine ⟨search,c,fun k ↦ ?_⟩
  obtain ⟨d,go⟩ := spec k
  refine ⟨d,e,?_⟩
  intro n m B W K G I _ _ N R T F b t γ r p l u le width small x y Y F' mem diag split X M levels
  have bounded : X ⊆ Set.Icc l u := fun _ h ↦ ⟨h.1,h.2.1⟩
  have combined := leastModulusPricingForBoxProblem_aux_product x y (kerZ T) F Y F' mem diag split
  have mix : ExactMixtures X F t (refinedProfit p l u) M :=
    leastModulusPricingForBoxProblem_aux_mixtures T F _ combined γ r b t l u p
  have pos : 1 ≤ M := by
    have := Fintype.card_pos (α := G)
    unfold M scaledBound
    exact Nat.succ_le_of_lt (by positivity)
  exact ⟨leastModulusPricingForBoxProblem_aux_levels F small width X bounded,
    go F t p l u X M le bounded pos mix⟩

section Requests

variable {L H J : ℕ}

/-- Replacing calls leaves the optimization count unchanged. The time factor
covers the extra work of the solver, and J bounds its registers. -/
private def leastModulusPricingForBoxProblem_aux_cost (H J : ℕ) (a b : Cost) : Prop :=
  b.calls = a.calls ∧ b.time ≤ a.time * (H + 1) ∧ b.bits ≤ max a.bits J

local notation "Rel" => leastModulusPricingForBoxProblem_aux_cost

private theorem leastModulusPricingForBoxProblem_aux_refl (a : Cost) : Rel H J a a :=
  ⟨rfl, Nat.le_mul_of_pos_right _ (Nat.succ_pos _), le_max_left ..⟩

private theorem leastModulusPricingForBoxProblem_aux_join {a a' b b' : Cost}
    (ha : Rel H J a a') (hb : Rel H J b b') : Rel H J (a.join b) (a'.join b') := by
  unfold leastModulusPricingForBoxProblem_aux_cost at *
  simp only [Cost.join, add_mul, one_mul]
  exact ⟨by omega, by omega, by omega⟩

private theorem leastModulusPricingForBoxProblem_aux_pair {a a' b b' : Cost}
    (ha : Rel H J a a') (hb : Rel H J b b') (y z : Value) :
    Rel H J (.pair a b y z) (.pair a' b' y z) := by
  have h := leastModulusPricingForBoxProblem_aux_join ha hb
  have w : Rel H J (.formPair y z) (.formPair y z) := leastModulusPricingForBoxProblem_aux_refl _
  unfold leastModulusPricingForBoxProblem_aux_cost at *
  simp only [Cost.pair, add_mul]
  exact ⟨h.1, by omega, by omega⟩

private theorem leastModulusPricingForBoxProblem_aux_many {a b : Fin n → Cost}
    (h : ∀ i, Rel H J (a i) (b i)) : Rel H J (.many a) (.many b) := by
  simp only [leastModulusPricingForBoxProblem_aux_cost, Cost.many]
  refine ⟨sum_congr rfl fun i _ ↦ (h i).1, ?_, ?_⟩
  · simp only [add_mul, sum_mul]
    exact add_le_add (sum_le_sum fun i _ ↦ (h i).2.1)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · apply Finset.sup_le
    intro i hi
    exact (h i).2.2.trans (max_le_max (Finset.le_sup (f := fun j ↦ (a j).bits) hi) le_rfl)

/-- A successful request computation has an outcome, even before a particular
reply policy is fixed. This is used to propagate the width bound backwards
through a sequence of dependent requests. -/
private def leastModulusPricingForBoxProblem_aux_sim (L H J : ℕ) (f g : RunSpec) : Prop :=
  ∀ x P, f x P → (∃ a y, P a y) ∧ ∀ Q : Cost → Value → Prop,
    (∀ a y, P a y → a.bits ≤ L ∧ ∀ b, Rel H J a b → (x.width ≤ L → y.width ≤ L) → Q b y) → g x Q

local notation "Sim" => leastModulusPricingForBoxProblem_aux_sim

variable {p p' q q' r r' : RunSpec}

private theorem leastModulusPricingForBoxProblem_aux_sequence (hp : Sim L H J p p')
    (hq : Sim L H J q q') : Sim L H J (p.comp q) (p'.comp q') := by
  intro x P h
  obtain ⟨⟨a,y,u⟩,go⟩ := hp x _ h
  obtain ⟨b,z,v⟩ := (hq y _ u).1
  refine ⟨⟨_,_,v⟩,?_⟩
  intro Q post
  apply go
  intro a y u
  obtain ⟨⟨b,z,v⟩,step⟩ := hq y _ u
  refine ⟨(max_le_iff.mp (post _ _ v).1).1,?_⟩
  intro c hc wy
  apply step
  intro b z v
  exact ⟨(max_le_iff.mp (post _ _ v).1).2,fun d hd wz ↦
    (post _ _ v).2 _ (leastModulusPricingForBoxProblem_aux_join hc hd) (fun hx ↦ wz (wy hx))⟩

private theorem leastModulusPricingForBoxProblem_aux_both (hp : Sim L H J p p')
    (hq : Sim L H J q q') : Sim L H J (p.pair q) (p'.pair q') := by
  intro x P h
  obtain ⟨⟨a,y,u⟩,go⟩ := hp x _ h
  obtain ⟨b,z,v⟩ := (hq x _ u).1
  refine ⟨⟨_,_,v⟩,?_⟩
  intro Q post
  apply go
  intro a y u
  obtain ⟨⟨b,z,v⟩,step⟩ := hq x _ u
  refine ⟨(max_le_iff.mp (max_le_iff.mp (post _ _ v).1).1).1,?_⟩
  intro c hc wy
  apply step
  intro b z v
  exact ⟨(max_le_iff.mp (max_le_iff.mp (post _ _ v).1).1).2,fun d hd wz ↦
    (post _ _ v).2 _ (leastModulusPricingForBoxProblem_aux_pair hc hd y z)
      (fun hx ↦ max_le (wy hx) (wz hx))⟩

private theorem leastModulusPricingForBoxProblem_aux_branch (hp : Sim L H J p p')
    (hq : Sim L H J q q') (hr : Sim L H J r r') :
    Sim L H J (p.branch q r) (p'.branch q' r') := by
  intro x P h
  obtain ⟨⟨a,flag,u⟩,go⟩ := hp x _ h
  constructor
  · cases flag <;> try contradiction
    rename_i b
    cases b
    · obtain ⟨c,y,w⟩ := (hr x _ u).1
      exact ⟨_,_,w⟩
    · obtain ⟨c,y,w⟩ := (hq x _ u).1
      exact ⟨_,_,w⟩
  intro Q post
  apply go
  intro a flag u
  have step {s s' : RunSpec} (hs : Sim L H J s s')
      (v : s x fun b y ↦ P (a.join b) y) :
      a.bits ≤ L ∧ ∀ c, Rel H J a c → (x.width ≤ L → (Value.bit true).width ≤ L) → s' x fun d y ↦ Q (c.join d) y := by
    obtain ⟨⟨b,y,w⟩,run⟩ := hs x _ v
    refine ⟨(max_le_iff.mp (post _ _ w).1).1,?_⟩
    intro c hc _
    apply run
    intro b y w
    exact ⟨(max_le_iff.mp (post _ _ w).1).2,fun d hd wy ↦
      (post _ _ w).2 _ (leastModulusPricingForBoxProblem_aux_join hc hd) wy⟩
  cases flag <;> try contradiction
  rename_i b
  cases b
  · exact step hr u
  · exact step hq u

private theorem leastModulusPricingForBoxProblem_aux_entries (hq : Sim L H J q q') (x : Value)
    (n : ℕ) (P : (Fin n → Cost) → (Fin n → Value) → Prop)
    (h : tabRuns q x n P) :
    (∃ a y, P a y) ∧ ∀ Q : (Fin n → Cost) → (Fin n → Value) → Prop,
      (∀ a y, P a y → (∀ i, (a i).bits ≤ L) ∧
        ∀ b, (∀ i, Rel H J (a i) (b i)) → (x.width ≤ L → ∀ i, (y i).width ≤ L) → Q b y) → tabRuns q' x n Q := by
  induction n with
  | zero =>
    exact ⟨⟨_,_,h⟩,fun Q post ↦ (post _ _ h).2 _ (fun i ↦ Fin.elim0 i)
      (fun _ i ↦ Fin.elim0 i)⟩
  | succ n ih =>
    rw [tabRuns] at h
    obtain ⟨⟨a,y,u⟩,go⟩ := ih _ h
    obtain ⟨b,z,v⟩ := (hq _ _ u).1
    refine ⟨⟨_,_,v⟩,?_⟩
    intro Q post
    rw [tabRuns]
    apply go
    intro a y u
    obtain ⟨⟨b,z,v⟩,step⟩ := hq _ _ u
    refine ⟨fun i ↦ ?_,?_⟩
    · simpa only [Fin.snoc_castSucc] using (post _ _ v).1 i.castSucc
    intro c hc wy
    apply step
    intro b z v
    refine ⟨by simpa only [Fin.snoc_last] using (post _ _ v).1 (Fin.last _),?_⟩
    intro d hd wz
    apply (post _ _ v).2
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hd
      | cast i => simpa only [Fin.snoc_castSucc] using hc i
    intro hx i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact wz (max_le hx (Nat.zero_le _))
    | cast i => simpa only [Fin.snoc_castSucc] using wy hx i

private theorem leastModulusPricingForBoxProblem_aux_steps (hq : Sim L H J q q') (x z : Value)
    (n : ℕ) (P : (Fin n → Cost) → Value → Prop)
    (h : loopRuns q x z n P) :
    (∃ a y, P a y) ∧ ∀ Q : (Fin n → Cost) → Value → Prop,
      (∀ a y, P a y → (∀ i, (a i).bits ≤ L) ∧
        ∀ b, (∀ i, Rel H J (a i) (b i)) → (x.width ≤ L → z.width ≤ L → y.width ≤ L) → Q b y) → loopRuns q' x z n Q := by
  induction n with
  | zero =>
    exact ⟨⟨_,_,h⟩,fun Q post ↦ (post _ _ h).2 _ (fun i ↦ Fin.elim0 i) (fun _ h ↦ h)⟩
  | succ n ih =>
    rw [loopRuns] at h
    obtain ⟨⟨a,y,u⟩,go⟩ := ih _ h
    obtain ⟨b,w,v⟩ := (hq _ _ u).1
    refine ⟨⟨_,_,v⟩,?_⟩
    intro Q post
    rw [loopRuns]
    apply go
    intro a y u
    obtain ⟨⟨b,w,v⟩,step⟩ := hq _ _ u
    refine ⟨fun i ↦ ?_,?_⟩
    · simpa only [Fin.snoc_castSucc] using (post _ _ v).1 i.castSucc
    intro c hc wy
    apply step
    intro b w v
    refine ⟨by simpa only [Fin.snoc_last] using (post _ _ v).1 (Fin.last _),?_⟩
    intro d hd wz
    apply (post _ _ v).2
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hd
      | cast i => simpa only [Fin.snoc_castSucc] using hc i
    exact fun hx hz ↦ wz (max_le hx (max_le (Nat.zero_le _) (wy hx hz)))

private theorem leastModulusPricingForBoxProblem_aux_part {a : Fin n → Cost}
    (h : (Cost.many a).bits ≤ L) (i : Fin n) : (a i).bits ≤ L :=
  (Finset.le_sup (f := fun j ↦ (a j).bits) (mem_univ i)).trans h

private theorem leastModulusPricingForBoxProblem_aux_tab (hp : Sim L H J p p')
    (hq : Sim L H J q q') : Sim L H J (p.tab q) (p'.tab q') := by
  intro x P h
  obtain ⟨⟨a,len,u⟩,go⟩ := hp x _ h
  constructor
  · cases len <;> try contradiction
    obtain ⟨b,y,v⟩ := (leastModulusPricingForBoxProblem_aux_entries hq x _ _ u).1
    exact ⟨_,_,v⟩
  intro Q post
  apply go
  intro a len u
  cases len <;> try contradiction
  obtain ⟨⟨b,y,v⟩,step⟩ := leastModulusPricingForBoxProblem_aux_entries hq x _ _ u
  refine ⟨(max_le_iff.mp (post _ _ v).1).1,?_⟩
  intro c hc wy
  apply step
  intro b y v
  exact ⟨leastModulusPricingForBoxProblem_aux_part (max_le_iff.mp (post _ _ v).1).2,
    fun d hd bound ↦ (post _ _ v).2 _ (leastModulusPricingForBoxProblem_aux_join hc
      (leastModulusPricingForBoxProblem_aux_many hd)) (fun hx ↦ Finset.sup_le fun i _ ↦ bound hx i)⟩

private theorem leastModulusPricingForBoxProblem_aux_loop (hp : Sim L H J p p')
    (hq : Sim L H J q q') (hr : Sim L H J r r') :
    Sim L H J (p.loop q r) (p'.loop q' r') := by
  intro x P h
  obtain ⟨⟨a,len,u⟩,go⟩ := hp x _ h
  constructor
  · cases len <;> try contradiction
    obtain ⟨b,y,v⟩ := (hq x _ u).1
    obtain ⟨c,z,w⟩ := (leastModulusPricingForBoxProblem_aux_steps hr x y _ _ v).1
    exact ⟨_,_,w⟩
  intro Q post
  apply go
  intro a len u
  cases len <;> try contradiction
  obtain ⟨⟨b,y,v⟩,init⟩ := hq x _ u
  obtain ⟨c,z,w⟩ := (leastModulusPricingForBoxProblem_aux_steps hr x y _ _ v).1
  refine ⟨(max_le_iff.mp (post _ _ w).1).1,?_⟩
  intro d hd _
  apply init
  intro b y v
  obtain ⟨⟨c,z,w⟩,step⟩ := leastModulusPricingForBoxProblem_aux_steps hr x y _ _ v
  refine ⟨(max_le_iff.mp (max_le_iff.mp (post _ _ w).1).2).1,?_⟩
  intro e he wy
  apply step
  intro c z w
  exact ⟨leastModulusPricingForBoxProblem_aux_part (max_le_iff.mp
    (max_le_iff.mp (post _ _ w).1).2).2, fun f hf bound ↦
      (post _ _ w).2 _ (leastModulusPricingForBoxProblem_aux_join hd
        (leastModulusPricingForBoxProblem_aux_join he (leastModulusPricingForBoxProblem_aux_many hf)))
        (fun hx ↦ bound hx (wy hx))⟩

private theorem leastModulusPricingForBoxProblem_aux_repeat (hp : Sim L H J p p')
    (hq : Sim L H J q q') (fuel : ℕ) (x : Value)
    (P : (l : ℕ) → (Fin l → Cost) → Cost → Value → Prop) (h : loopRequests p q fuel x P) :
    (∃ l a b y, P l a b y) ∧
    ∀ Q : (l : ℕ) → (Fin l → Cost) → Cost → Value → Prop,
      (∀ l a b y, P l a b y → (∀ i, (a i).bits ≤ L) ∧ b.bits ≤ L ∧
        ∀ c d, (∀ i, Rel H J (a i) (c i)) → Rel H J b d → (x.width ≤ L → y.width ≤ L) → Q l c d y) →
      loopRequests p' q' fuel x Q := by
  induction fuel generalizing x P with
  | zero => exact False.elim h
  | succ fuel ih =>
    rw [loopRequests] at h
    obtain ⟨⟨a,flag,u⟩,go⟩ := hp x _ h
    constructor
    · cases flag <;> try contradiction
      rename_i bit
      cases bit
      · exact ⟨_,_,_,_,u⟩
      obtain ⟨b,y,v⟩ := (hq x _ u).1
      obtain ⟨l,c,d,z,w⟩ := (ih y _ v).1
      exact ⟨_,_,_,_,w⟩
    intro Q post
    rw [loopRequests]
    apply go
    intro a flag u
    cases flag <;> try contradiction
    rename_i bit
    cases bit
    · exact ⟨(post _ _ _ _ u).2.1,fun b hb _ ↦
        (post _ _ _ _ u).2.2 _ b (fun i ↦ Fin.elim0 i) hb id⟩
    obtain ⟨⟨b,y,v⟩,body⟩ := hq x _ u
    obtain ⟨l,c,d,z,w⟩ := (ih y _ v).1
    have lim : (a.join b).bits ≤ L := by
      simpa only [Fin.cons_zero] using (post _ _ _ _ w).1 0
    refine ⟨(max_le_iff.mp lim).1,?_⟩
    intro e he _
    apply body
    intro b y v
    obtain ⟨⟨l,c,d,z,w⟩,next⟩ := ih y _ v
    have lim : (a.join b).bits ≤ L := by
      simpa only [Fin.cons_zero] using (post _ _ _ _ w).1 0
    refine ⟨(max_le_iff.mp lim).2,?_⟩
    intro f hf wy
    apply next
    intro l c d z w
    obtain ⟨bounds,last,finish⟩ := post _ _ _ _ w
    refine ⟨fun i ↦ ?_,last,?_⟩
    · simpa only [Fin.cons_succ] using bounds i.succ
    intro c' d' hc hd wz
    refine finish _ _ ?_ hd (fun hx ↦ wz (wy hx))
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using leastModulusPricingForBoxProblem_aux_join he hf
    | succ i => simpa only [Fin.cons_succ] using hc i

variable {A B : Value → Cost → Value → Prop}

private theorem leastModulusPricingForBoxProblem_aux_code
    (ask : Sim L H J (WithRequests A .ask) (WithRequests B .ask)) (c : Code) :
    Sim L H J (WithRequests A c) (WithRequests B c) := by
  induction c with
  | prim op =>
    intro x P h
    obtain ⟨a,y,exec,ok⟩ := h
    refine ⟨⟨a,y,ok⟩,fun Q post ↦
      ⟨a,y,exec,(post _ _ ok).2 a (leastModulusPricingForBoxProblem_aux_refl a) ?_⟩⟩
    have lim := (post _ _ ok).1
    cases exec
    exact fun _ ↦ (max_le_iff.mp lim).2
  | ask => exact ask
  | pair _ _ a b => exact leastModulusPricingForBoxProblem_aux_both a b
  | comp _ _ a b => exact leastModulusPricingForBoxProblem_aux_sequence a b
  | branch _ _ _ a b c => exact leastModulusPricingForBoxProblem_aux_branch a b c
  | tab _ _ a b => exact leastModulusPricingForBoxProblem_aux_tab a b
  | loop _ _ _ a b c => exact leastModulusPricingForBoxProblem_aux_loop a b c

private theorem leastModulusPricingForBoxProblem_aux_integer
    (ask : Sim L H J (WithRequests A .ask) (WithRequests B .ask)) (c : ICode) :
    Sim L H J (IWithRequests A c) (IWithRequests B c) := by
  induction c with
  | rational p => exact leastModulusPricingForBoxProblem_aux_code ask p
  | divide =>
    intro x P h
    obtain ⟨a,y,exec,ok⟩ := h
    refine ⟨⟨a,y,ok⟩,fun Q post ↦
      ⟨a,y,exec,(post _ _ ok).2 a (leastModulusPricingForBoxProblem_aux_refl a) ?_⟩⟩
    have lim := (post _ _ ok).1
    cases exec
    exact fun _ ↦ (max_le_iff.mp lim).2
  | pair _ _ a b => exact leastModulusPricingForBoxProblem_aux_both a b
  | comp _ _ a b => exact leastModulusPricingForBoxProblem_aux_sequence a b
  | branch _ _ _ a b c => exact leastModulusPricingForBoxProblem_aux_branch a b c
  | tab _ _ a b => exact leastModulusPricingForBoxProblem_aux_tab a b
  | loop _ _ _ a b c => exact leastModulusPricingForBoxProblem_aux_loop a b c

private theorem leastModulusPricingForBoxProblem_aux_substitute
    (ask : Sim L H J (WithRequests A .ask) (WithRequests B .ask)) (p : Program) :
    Sim L H J (withOracle A p) (withOracle B p) := by
  induction p with
  | code p => exact leastModulusPricingForBoxProblem_aux_integer ask p
  | pair _ _ a b => exact leastModulusPricingForBoxProblem_aux_both a b
  | comp _ _ a b => exact leastModulusPricingForBoxProblem_aux_sequence a b
  | branch _ _ _ a b c => exact leastModulusPricingForBoxProblem_aux_branch a b c
  | tab _ _ a b => exact leastModulusPricingForBoxProblem_aux_tab a b
  | loop _ _ _ a b c => exact leastModulusPricingForBoxProblem_aux_loop a b c
  | whileLoop _ _ a b =>
    intro x P h
    obtain ⟨fuel,run⟩ := h
    obtain ⟨⟨l,c,d,z,w⟩,go⟩ := leastModulusPricingForBoxProblem_aux_repeat a b fuel x _ run
    refine ⟨⟨_,_,w⟩,?_⟩
    intro Q post
    refine ⟨fuel,go _ ?_⟩
    intro l c d z w
    obtain ⟨bounds,last⟩ := max_le_iff.mp (post _ _ w).1
    exact ⟨leastModulusPricingForBoxProblem_aux_part bounds,last,fun e f he hf wz ↦
      (post _ _ w).2 _ (leastModulusPricingForBoxProblem_aux_join
        (leastModulusPricingForBoxProblem_aux_many he) hf) wz⟩

/-- The promised maximum modulus is used only to justify implementing a call.
The implementation sees the query, its slice index and the prepared data. -/
def leastModulusPricingForBoxProblem_aux_service (S : Slices n)
    (B : Box n) (R : RationalSpace (Fin n)) (i : Fin S.count)
    (solve : Program) (M L H J : ℕ) : Prop :=
  ∀ query : Value, query.width ≤ L →
    (∀ j c, query = .pair (.bit true) (.pair (.idx j) c) → j ≤ M) →
    (∃ opt reply, PricingRequest (S.X B R i) S.F (S.t i) opt query reply) →
    (∃ a y, S.chargedRequest B R i solve query a y) ∧
    ∀ run y, solve.Exec (start (.pair S.output (.pair B.labels.input
      (.pair (.idx i.val) query)))) run y →
      let total := (S.argumentCost B i query).join run
      total.time + 1 ≤ H ∧ total.bits ≤ J

private theorem leastModulusPricingForBoxProblem_aux_ask {S : Slices n}
    {B : Box n} {R : RationalSpace (Fin n)} {i : Fin S.count} {solve : Program} {M : ℕ}
    (service : leastModulusPricingForBoxProblem_aux_service S B R i solve M L H J) :
    Sim L H J (WithRequests (fun query cost reply ↦
      pricingOracle (S.X B R i) S.F (S.t i) true query cost reply ∧
        ∀ j c, query = .pair (.bit true) (.pair (.idx j) c) → j ≤ M) .ask)
      (WithRequests (S.chargedRequest B R i solve) .ask) := by
  intro x P h
  obtain ⟨⟨a,y,⟨opt,ok,eq⟩,upper⟩,all⟩ := h
  have yes := all a y ⟨⟨opt,ok,eq⟩,upper⟩
  refine ⟨⟨a,y,yes⟩,?_⟩
  intro Q post
  have size := (post a y yes).1
  rw [eq] at size
  obtain ⟨legal,speed⟩ := service x (max_le_iff.mp size).1 upper ⟨opt,y,ok⟩
  refine ⟨legal,?_⟩
  rintro _ z ⟨choice,run,req,exec,calls,rfl⟩
  obtain ⟨time,bits⟩ := speed _ _ exec
  let t := { Cost.answer x z with calls := if choice then 1 else 0 }
  have accepted := all t z ⟨⟨choice,req,by simp [t]⟩,upper⟩
  obtain ⟨limit,finish⟩ := post _ _ accepted
  refine finish _ ⟨?_,?_,?_⟩ (fun _ ↦ (max_le_iff.mp limit).2)
  · change 0 + run.calls + t.calls = t.calls
    rw [calls,zero_add,zero_add]
  · change ((S.argumentCost B i x).join run).time + t.time + 1 ≤ t.time * (H + 1)
    have pos : 0 < t.time := by
      dsimp [t,Cost.answer,Cost.step]
      positivity
    have := Nat.le_mul_of_pos_left H pos
    rw [mul_add,mul_one]
    omega
  · exact max_le (bits.trans (le_max_right ..)) (le_max_left ..)

/-- Price projection is itself a charged primitive. Its operands have one
register per level row, at most one point, and a unary modulus index. -/
private theorem leastModulusPricingForBoxProblem_aux_output {X : Set (Fin n → ℤ)}
    {F : Matrix (Fin k) (Fin n) ℤ} {t : Fin k → ℤ} {p l u : Fin n → ℤ}
    {m M : ℕ} {price answer : Value}
    (le : m ≤ M) (hp : PriceReply X F t p l u m price)
    (ha : MaxReply (exactSlice X F t) p answer) :
    (Cost.step (.pair price answer) price).time ≤ (4 * (M + k + n + 5))^2 := by
  obtain ⟨z,q,rfl,_⟩ := hp
  rcases ha with ⟨_,rfl⟩|⟨x,_,rfl,_⟩ <;>
    apply Nat.pow_le_pow_left <;>
    simp [Value.words,Value.integerVector,Value.rats] <;> omega

theorem leastModulusPricingForBoxProblem_aux_install {S : Slices n}
    {B : Box n} {R : RationalSpace (Fin n)} {i : Fin S.count} {solve search : Program}
    {M m₀ d e T W degree : ℕ} (service : leastModulusPricingForBoxProblem_aux_service S B R i solve m₀ L H J)
    (size : (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)).width ≤ L)
    (cap : m₀ ≤ M)
    (budget : ∀ m ≤ m₀,
      ((n + (S.F.mulVec '' S.X B R i).ncard + m + 2)^d) * (H + 1) +
        (4 * (M + S.k + n + 5))^2 + 1 ≤ T ∧
      (n + S.k + (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)).width + m.size + 2)^e ≤ L)
    (space : max L J ≤ W)
    (run : withOracle (fun query cost reply ↦
      pricingOracle (S.X B R i) S.F (S.t i) true query cost reply ∧
        ∀ j c, query = .pair (.bit true) (.pair (.idx j) c) → j ≤ m₀)
      search (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)) fun cost out ↦
        ∃ (m : ℕ) (price answer : Value), out = .pair price answer ∧ m ≤ m₀ ∧
          PriceReply (S.X B R i) S.F (S.t i) S.p S.ℓ S.u m price ∧
          MaxReply (exactSlice (S.X B R i) S.F (S.t i)) S.p answer ∧
          cost.calls ≤ (S.F.mulVec '' S.X B R i).ncard + m ∧
          (∀ ops, PricingOperations (fun query cost reply ↦
            pricingOracle (S.X B R i) S.F (S.t i) true query cost reply ∧
              ∀ j c, query = .pair (.bit true) (.pair (.idx j) c) → j ≤ m₀)
              search (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)) ops out →
            ops ≤ (n + (S.F.mulVec '' S.X B R i).ncard + m + S.k + 2)^(S.k + degree)) ∧
          cost.time ≤ (n + (S.F.mulVec '' S.X B R i).ncard + m + 2)^d ∧
          cost.bits ≤ (n + S.k + (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)).width + m.size + 2)^e) :
    withOracle (S.chargedRequest B R i solve) (search.comp (.code (.rational (.prim .fst))))
      (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)) fun cost price ↦
        ∃ m ≤ M, PriceReply (S.X B R i) S.F (S.t i) S.p S.ℓ S.u m price ∧
          cost.calls ≤ (S.F.mulVec '' S.X B R i).ncard + m ∧
          cost.time ≤ T ∧ cost.bits ≤ W := by
  have sim := leastModulusPricingForBoxProblem_aux_substitute
    (leastModulusPricingForBoxProblem_aux_ask service) search
  rw [withOracle, RunSpec.comp]
  apply (sim _ _ run).2
  rintro a _ ⟨m,price,answer,rfl,le,hp,ha,calls,_,time,bits⟩
  obtain ⟨work,lim⟩ := budget m le
  have bound := bits.trans lim
  refine ⟨bound,?_⟩
  rintro b ⟨same,bt,bb⟩ fit
  have out := fit size
  have w : price.width ≤ L := (max_le_iff.mp out).1
  have speed := leastModulusPricingForBoxProblem_aux_output (le.trans cap) hp ha
  simp only [withOracle,IWithRequests,WithRequests]
  refine ⟨_,price,.prim rfl,m,le.trans cap,hp,?_,?_,?_⟩
  · simpa only [Cost.join,Cost.step,add_zero,same] using calls
  · apply le_trans _ work
    exact Nat.add_le_add_right (add_le_add
      (bt.trans (Nat.mul_le_mul_right _ time)) speed) _
  · apply le_trans _ space
    exact max_le (bb.trans (max_le_max bound le_rfl))
      ((max_le out w).trans (le_max_left ..))

end Requests

/-- The extra rows are taken from a lattice basis extension on each
nontrivial factor. There are no basis extension requirements at rank zero. -/
def leastModulusPricingForBoxProblem_aux_factor
    (K : ℕ) (S : TUBlocks n) (choice : Bool) (F : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  S.Independent ∧ S.linkGraph.PackingAtMost K ∧
    (1 ≤ k → ∃ (m : ℕ) (Z : RationalSpace (Fin n)) (T : Matrix (Fin m) (Fin n) ℤ),
      let R := S.space choice
      Z ≤ R ∧ finrank ℚ R - finrank ℚ Z ≤ K ∧ μ R ≤ K+1 ∧ μ Z ≤ K+1 ∧
        k ≤ K ∧ LatticeBasis Tᵀ (dual R) ∧ LatticeBasis (T.fromRows F)ᵀ (dual Z) ∧
        (∀ i j, (F i j).natAbs ≤ K + K * (K+1)) ∧ DeltaModular (T.fromRows F) (K+1))

theorem leastModulusPricingForBoxProblem_aux_splits (K : ℕ) :
    ∃ b : ℕ, ∀ {n k : ℕ} (S : TUBlocks n) (choice : Bool) (F : Matrix (Fin k) (Fin n) ℤ),
      S.System → leastModulusPricingForBoxProblem_aux_factor K S choice F →
      SplittingBound (lattice (S.space choice)) F b := by
  obtain ⟨b,go⟩ := splittingInTheoremC (K+1) K K (Nat.succ_pos _)
  refine ⟨b+1,?_⟩
  intro n k S choice F sys data
  refine ⟨Nat.succ_pos _,?_⟩
  intro z hz ζ prim a ha eq
  have hk : 1 ≤ k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    exact prim.1 (Subsingleton.elim ..)
  obtain ⟨m,Z,T,le,cod,_,cap',_,basis,extended,_,_⟩ := data.2.2 hk
  have split := go S choice Z T F sys data.1 data.2.1 le cod cap' hk basis extended
  obtain ⟨r,y,part,coeff⟩ := split.2 z hz ζ prim a ha eq
  refine ⟨r,y,part,?_⟩
  intro i
  obtain ⟨j,hj,eq⟩ := coeff i
  exact ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,Nat.le_succ_of_le (mem_Icc.mp hj).2⟩,eq⟩

def leastModulusPricingForBoxProblem_aux_upper (K g b : ℕ) :=
  let a := g * (b+1).factorial
  2 * (K+1) * (a * a.factorial)

theorem leastModulusPricingForBoxProblem_aux_cap (K g b : ℕ) (B : Box n)
    (order : B.labels.m ≤ g) (rank : k ≤ K) :
    2 * (k + 1) * scaledBound B.labels.G (b+1).factorial ≤
      leastModulusPricingForBoxProblem_aux_upper K g b := by
  have card : Fintype.card B.labels.G ≤ g := by
    rw [← Fintype.card_congr B.labels.e,Fintype.card_fin]
    exact order
  have mult := Nat.mul_le_mul_right (b+1).factorial card
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right rank 1))
    (Nat.mul_le_mul mult (Nat.factorial_le mult))

/-- Data used to call the pricing algorithm. The defining equations for the
translate are the same on every slice except for the right hand side. -/
def leastModulusPricingForBoxProblem_aux_equations
    (S : Slices n) (R : RationalSpace (Fin n)) (i : Fin S.count) (K : ℕ) : Prop :=
  ∃ (m : ℕ) (T : Matrix (Fin m) (Fin n) ℤ) (v : Fin m → ℤ)
    (r : Fin S.blocks.count → ℕ) (f : (Σ j, Fin (r j)) ≃ Fin S.k)
    (F : ∀ j, Matrix (Fin (r j)) (Fin (S.blocks.size j)) ℤ),
    (∀ z, intVec ℚ z - (S.v i).val ∈ R ↔ T *ᵥ z = v) ∧
    (∀ z, z ∈ kerZ T ↔ intVec ℚ z ∈ R) ∧
    (∀ z j k, (S.F *ᵥ z) (f ⟨j,k⟩) =
      (F j *ᵥ (fun l ↦ z (S.blocks.coord ⟨j,l⟩))) k) ∧
    ∀ j, leastModulusPricingForBoxProblem_aux_factor K (S.blocks.system j) (S.blocks.useKernel j) (F j)

def leastModulusPricingForBoxProblem_aux_label (B : Box n) :
    (Fin n → ℤ) →+ B.labels.G where
  toFun := label B.labels
  map_zero' := by simp [label,IP.evaluate]
  map_add' x y := by simp [label,IP.evaluate,add_smul,Finset.sum_add_distrib]

namespace leastModulusPricingForBoxProblem_aux_relaxation

open Shared GroupConstrainedIP.Certificates boxOptimizationOnWholeSpace_aux_program

section

variable {n k : ℕ}

/-- Pack the original target and all residues into one finite abelian group. -/
private def query (B : Box n) (l u c : Fin n → ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ) (j : ℕ) [NeZero j] : Box n :=
  { B with
    lower := some ∘ l
    upper := some ∘ u
    profit := c
    labels := Gain.FactorTable.adjoin B.labels
      (Gain.FactorTable.basis k j (Nat.pos_of_ne_zero (NeZero.ne j))) F t }

private def points (B : Box n) (L : RationalSpace (Fin n)) (l u : Fin n → ℤ) :=
  {x | intVec ℚ x - B.y₀.val ∈ L ∧ l ≤ x ∧ x ≤ u ∧ label B.labels x = B.labels.r}

private theorem atLevel (F : Matrix (Fin k) (Fin n) ℤ) (B : Box n) (l u c : Fin n → ℤ)
    (t : Fin k → ℤ) (j : ℕ) [NeZero j] (L : RationalSpace (Fin n)) (x : Fin n → ℤ) :
    (query B l u c F t j).Feasible L x ↔ x ∈ atModulus (points B L l u) F t j := by
  let H := (query B l u c F t j).labels
  let pos := Nat.pos_of_ne_zero (NeZero.ne j)
  have labels : H.γ = Gain.augmentedLabel j F B.labels.γ := by
    funext i
    change (B.labels.γ i, IP.evaluate (Gain.FactorTable.basis k j pos).γ (F.col i)) = _
    rw [Gain.FactorTable.evaluate]
    rfl
  have target : H.r = Gain.augmentedTarget j t B.labels.r := by
    change (B.labels.r, IP.evaluate (Gain.FactorTable.basis k j pos).γ t) = _
    rw [Gain.FactorTable.evaluate]
    rfl
  change (intVec ℚ x - B.y₀.val ∈ L ∧
      IP.Within (some ∘ l) (some ∘ u) x ∧
        Gain.label H.γ x = H.r) ↔
    (intVec ℚ x - B.y₀.val ∈ L ∧ l ≤ x ∧ x ≤ u ∧ Gain.label B.labels.γ x = B.labels.r) ∧
      ∃ z : Fin k → ℤ, F *ᵥ x = t + j • z
  rw [within,
    labels, target]
  erw [Gain.augmentedLabel_iff]
  simp only [natCast_zsmul]
  tauto

end

variable {Ω : Type 1} {E : Env Ω} {x : Ω → Value}

variable {n m k : Ω → ℕ}

private theorem optimize {g h q M : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ M)
    (S : ∀ i, TUBlocks (n i)) (b : Ω → Bool) (B : ∀ i, Box (n i))
    (F : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℤ) (t : ∀ i, Fin (k i) → ℤ)
    (l u c : ∀ i, Fin (n i) → ℤ) (j : Ω → ℕ)
    (sys : ∀ i, (S i).System) (pack : ∀ i, (S i).linkGraph.PackingAtMost q)
    (order : ∀ i, (B i).labels.m ≤ g) (rank : ∀ i, k i ≤ h)
    (pos : ∀ i, 1 ≤ j i) (cap : ∀ i, j i ≤ M)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (system : Fast E (fun i ↦ (S i).input)) (bit : Fast E (fun i ↦ .bit (b i)))
    (base : Fast E (fun i ↦ .fractions (B i).y₀))
    (labels : Fast E (fun i ↦ (B i).labels.input))
    (matrix : Fast E (fun i ↦ .integerMatrix (F i)))
    (target : Fast E (fun i ↦ .integerVector (t i)))
    (lo : Fast E (fun i ↦ .integerVector (l i))) (hi : Fast E (fun i ↦ .integerVector (u i)))
    (profit : Fast E (fun i ↦ .integerVector (c i))) (modulus : Fast E (fun i ↦ .idx (j i))) :
    Solves E (fun i ↦ MaxReply (atModulus
      (points (B i) ((S i).space (b i)) (l i) (u i)) (F i) (t i) (j i)) (c i)) := by
  let nz (i : Ω) : NeZero (j i) := ⟨Nat.ne_of_gt (pos i)⟩
  let A := fun i ↦ query (B i) (l i) (u i) (c i) (F i) (t i) (j i)
  have gb : ∀ i, (A i).labels.m ≤ g * M^h := fun i ↦
    Nat.mul_le_mul (order i) ((Nat.pow_le_pow_left (cap i) _).trans
      (Nat.pow_le_pow_right hm (rank i)))
  have lab : Fast E (fun i ↦ (A i).labels.input) := by
    refine Fast.isp unit (labels.pair (matrix.pair (target.pair modulus))) fun _ hs a ↦ ?_
    have code := Gain.FactorTable.basisCode h M rank pos cap a.snd.snd.fst.len a.snd.snd.snd
    exact Gain.FactorTable.adjoinCode hs a.fst code a.snd.fst a.snd.snd.fst
  obtain ⟨v,hv,ok⟩ := whole (Nat.mul_pos hg (pow_pos hm h)) S b A l u sys pack gb
    unit system bit base lo hi profit lab
  refine ⟨v,hv,fun i ↦ ?_⟩
  have eq : atModulus (points (B i) ((S i).space (b i)) (l i) (u i)) (F i) (t i) (j i) =
      {x | (A i).Feasible ((S i).space (b i)) x} :=
    Set.ext fun x ↦ (atLevel _ _ _ _ _ _ _ _ x).symm
  dsimp only
  rw [eq]
  exact ok i

end leastModulusPricingForBoxProblem_aux_relaxation

namespace leastModulusPricingForBoxProblem_aux_estimates

private theorem unique {p : Program} {x y : Value} {a : Cost} (h : p.Exec x a y) :
    ∀ {x' b z}, x = x' → p.Exec x' b z → a = b ∧ y = z := by
  induction h with
  | code h =>
    rintro _ _ _ rfl h'
    cases h' with
    | code g => exact h.deterministic g
  | pair _ _ ih jh =>
    rintro _ _ _ rfl h'
    cases h' with
    | pair k l =>
      obtain ⟨rfl, rfl⟩ := ih rfl k
      obtain ⟨rfl, rfl⟩ := jh rfl l
      exact ⟨rfl, rfl⟩
  | comp _ _ ih jh =>
    rintro _ _ _ rfl h'
    cases h' with
    | comp k l =>
      obtain ⟨rfl, rfl⟩ := ih rfl k
      obtain ⟨rfl, rfl⟩ := jh rfl l
      exact ⟨rfl, rfl⟩
  | branchT _ _ ih jh =>
    rintro _ _ _ rfl h'
    cases h' with
    | branchT k l =>
      obtain ⟨rfl, _⟩ := ih rfl k
      obtain ⟨rfl, rfl⟩ := jh rfl l
      exact ⟨rfl, rfl⟩
    | branchF k _ => cases (ih rfl k).2
  | branchF _ _ ih jh =>
    rintro _ _ _ rfl h'
    cases h' with
    | branchT k _ => cases (ih rfl k).2
    | branchF k l =>
      obtain ⟨rfl, _⟩ := ih rfl k
      obtain ⟨rfl, rfl⟩ := jh rfl l
      exact ⟨rfl, rfl⟩
  | tab _ _ ih jh =>
    rintro _ _ _ rfl h'
    cases h' with
    | tab k l =>
      obtain ⟨rfl, hn⟩ := ih rfl k
      cases hn
      cases funext fun i ↦ (jh i rfl (l i)).1
      cases funext fun i ↦ (jh i rfl (l i)).2
      exact ⟨rfl, rfl⟩
  | @loop p q r x a b n c y _ _ _ ih jh kh =>
    rintro _ _ _ rfl h'
    cases h' with
    | @loop _ _ _ _ _ _ m d w k l t =>
      obtain ⟨rfl, hn⟩ := ih rfl k
      cases hn
      obtain ⟨rfl, h0⟩ := jh rfl l
      have he : ∀ i ≤ n, y i = w i := by
        intro i hi
        induction i with
        | zero => exact h0
        | succ i si =>
          have hstep := t ⟨i, hi⟩
          simp only [← si (by omega)] at hstep
          exact (kh ⟨i, hi⟩ rfl hstep).2
      have hc : c = d := by
        funext i
        have hstep := t i
        rw [← he i i.isLt.le] at hstep
        exact (kh i rfl hstep).1
      rw [hc, he n le_rfl]
      exact ⟨rfl, rfl⟩

  | @whileLoop p q n u y a b _ _ _ ti bi endi =>
    intro x' c z eq h'
    cases h' with
    | @whileLoop _ _ m v w f g tests steps stop =>
      have he : ∀ i, i ≤ n → i ≤ m → y i = w i := by
        intro i
        induction i with
        | zero => exact fun _ _ ↦ eq
        | succ i ih =>
          intro hi hj
          exact (bi ⟨i,hi⟩ (ih (by omega) (by omega)) (steps ⟨i,hj⟩)).2
      have same : n = m := by
        rcases lt_trichotomy n m with lt|e|gt
        · cases (endi (he n le_rfl lt.le) (tests ⟨n,lt⟩)).2
        · exact e
        · cases (ti ⟨m,gt⟩ (he m gt.le le_rfl) stop).2
      subst m
      have ta : a = f := funext fun i ↦
        (ti i (he _ i.isLt.le i.isLt.le) (tests i)).1
      have tb : b = g := funext fun i ↦
        (bi i (he _ i.isLt.le i.isLt.le) (steps i)).1
      rw [ta,tb,(endi (he n le_rfl le_rfl) stop).1]
      exact ⟨rfl,he n le_rfl le_rfl⟩

def Service {r : ℕ} (_A : Presentation n r) (S : Slices n) (B : Box n)
    (R : RationalSpace (Fin n)) (i : Fin S.count) (solve : Program) (M d e : ℕ) :=
  ∀ (query : Value), (∀ j c, query = .pair (.bit true) (.pair (.idx j) c) → j ≤ M) →
    (∃ opt reply, PricingRequest (S.X B R i) S.F (S.t i) opt query reply) →
      let input := start (.pair S.output (.pair B.labels.input (.pair (.idx i.val) query)))
      ∃ a y, solve.Exec input a y ∧ a.calls = 0 ∧
        let total := (S.argumentCost B i query).join a
        total.time ≤ (n+r+2)^d ∧ total.bits ≤ (n+r+input.width+2)^e ∧
        ∃ opt, PricingRequest (S.X B R i) S.F (S.t i) opt query y

private def amount (f : ℕ → ℕ) (K : ℕ) := (range (K+1)).sup f

private theorem amount_ge {k K : ℕ} (f : ℕ → ℕ) (h : k ≤ K) : f k ≤ amount f K :=
  Finset.le_sup (f := f) (mem_range.mpr (Nat.lt_succ_of_le h))

def limit (K M e U : ℕ) (f : ℕ → ℕ) :=
  (U + K + (U+2)^e + M.size + 2)^(amount f K + 1)

theorem sizes {k K M e U w : ℕ} (f : ℕ → ℕ) (hw : w ≤ (U+2)^e) (hk : k ≤ K)
    (hn : n ≤ U) :
    w ≤ limit K M e U f ∧
      ∀ j ≤ M, (n+k+w+j.size+2)^(f k) ≤ limit K M e U f := by
  unfold limit
  constructor
  · exact le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  intro j hj
  have h := Nat.size_le_size hj
  have le := amount_ge f hk
  exact (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le le))

theorem bounds (D g K M d e : ℕ) (t w : ℕ → ℕ) :
    ∃ d' e' : ℕ, d ≤ d' ∧ e ≤ e' ∧
      (∀ N n k j : ℕ, n ≤ N → k ≤ K → j ≤ M →
        let levels := (2 * (n * (K * (2 * (n+g) * D))) + 1)^k
        (n+levels+j+2)^(t k) * ((N+2)^d + 1 + 1) +
          (4 * (M+k+n+5))^2 + 1 ≤ (N+2)^d') ∧
      ∀ U : ℕ, let L := limit K M e U w
        max L ((U + (U+2)^e + L + 2)^e) ≤ (U+2)^e' := by
  have x : Time (fun n : ℕ ↦ n) (fun n ↦ n) := Small.base
  have y := (x.add (.const 2)).pow d
  have z := (x.add (.const 2)).pow e
  have h := (Small.const 2).mul (x.add (.const g))
  have l := (((Small.const 2).mul
    (x.mul ((Small.const K).mul (h.mul (.const D))))).add (.const 1)).pow K
  have trials := (((x.add l).add (.const M)).add (.const 2)).pow (amount t K)
  have finish := ((Small.const 4).mul ((((Small.const M).add (.const K)).add x).add
    (.const 5))).pow 2
  obtain ⟨a,ha⟩ := Time.bound (((trials.mul ((y.add (.const 1)).add (.const 1))).add
    finish).add (.const 1))
  have len : Time (fun n : ℕ ↦ n) (fun n ↦ limit K M e n w) :=
    ((((x.add (.const K)).add z).add (.const M.size)).add (.const 2)).pow _
  obtain ⟨b,hb⟩ := Time.bound (len.max ((((x.add z).add len).add (.const 2)).pow e))
  refine ⟨max d a,max e b,le_max_left ..,le_max_left ..,?_,fun U ↦
    (hb U).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))⟩
  intro N n k j hn hk hj levels
  refine le_trans ?_ ((ha N).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  have kt := amount_ge t hk
  unfold levels
  gcongr <;> omega

theorem inputSize {r : ℕ} {A : Presentation n r} {S : Slices n} {B : Box n}
    (i : Fin S.count) :
    (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)).width ≤
      max (start (boxPricingInput A B)).width S.output.width := by
  have h := Finset.le_sup (f := fun j : Fin S.count ↦
    (Value.pair (.fractions (S.v j)) (.integerVector (S.t j))).width) (mem_univ i)
  simp only [start,Value.width,sliceInput,Slices.output] at h ⊢
  omega

theorem useService {r d e M m L : ℕ} {A : Presentation n r} {S : Slices n} {B : Box n}
    {R : RationalSpace (Fin n)} {i : Fin S.count} {solve : Program}
    (cap : m ≤ M) (good : Service A S B R i solve M d e)
    (out : S.output.width ≤ (n+r+(start (boxPricingInput A B)).width+2)^e) :
    let U := n+r+(start (boxPricingInput A B)).width
    leastModulusPricingForBoxProblem_aux_service S B R i solve m L ((n+r+2)^d+1)
      ((U + (U+2)^e + L + 2)^e) := by
  intro U query len upper admissible
  obtain ⟨a,y,run,calls,time,bits,opt,h⟩ := good query
    (fun j c eq ↦ (upper j c eq).trans cap) admissible
  refine ⟨⟨_,y,opt,a,h,run,calls,rfl⟩,?_⟩
  intro b z exec
  rw [← (unique run rfl exec).1]
  refine ⟨Nat.add_le_add_right time 1,bits.trans (Nat.pow_le_pow_left ?_ _)⟩
  have sub : (start (.pair S.output (.pair B.labels.input (.pair (.idx i.val) query)))).width ≤
      max (start (boxPricingInput A B)).width (max S.output.width query.width) := by
    have lab : B.labels.input.width ≤ (start (boxPricingInput A B)).width := by
      simp only [boxPricingInput,Box.problemInput,Box.input,start,Value.width]
      repeat' first | exact le_max_right .. | apply le_trans _ (le_max_right ..)
    have seed : (Seed.seed true).width ≤ (start (boxPricingInput A B)).width :=
      le_max_left ..
    exact max_le (seed.trans (le_max_left ..))
      (max_le ((le_max_left ..).trans (le_max_right ..))
        (max_le (lab.trans (le_max_left ..))
          (max_le (Nat.zero_le _) ((le_max_right ..).trans (le_max_right ..)))))
  unfold U
  omega

open GroupConstrainedIP.Certificates boxOptimizationOnWholeSpace_aux_program

structure Instance (D g : ℕ) where
  n : ℕ
  r : ℕ
  L : RationalSpace (Fin n)
  A : Presentation n r
  B : Box n
  desc : A.Describes L
  cap : μ L ≤ D
  order : B.labels.m ≤ g

namespace Instance

variable {D g : ℕ} (I : Instance D g)

def N := I.n + I.r

def src := start (boxPricingInput I.A I.B)

theorem words (hD : 1 ≤ D) (hg : 1 ≤ g) :
    Time (@N D g) fun i ↦ i.src.words := by
  obtain ⟨p,d,e,run⟩ := narrowBoxes D g hD hg
  refine (((Small.base.add (.const 2)).pow d) : Time (@N D g) _).mono fun i ↦ ?_
  obtain ⟨a,y,h,_,t,_⟩ := run i.L i.A i.B i.desc i.cap i.order
  exact (ProgramBounds.execSize h).1.trans t

private theorem entries (F : EdgeSum n) : Interface.inputSize F ≤ F.output.words := by
  let entry (i : Fin F.count) := Value.pair
    (.vec (F.size i) fun j ↦ .idx (F.coord ⟨i,j⟩).val)
    (.pair (.bit (F.useKernel i)) (F.system i).input)
  have le (i) : F.size i * (1 + (F.system i).m + (F.system i).v) +
      (F.system i).t * (1 + F.size i + (F.system i).v) ≤ (entry i).words := by
    simp [entry,TUBlocks.input,TerminalList.input,Value.words,Value.integerMatrix,Value.mask,
      Value.integerVector,Value.rats,mul_add,add_mul,mul_comm]
    omega
  refine le_trans (sum_le_sum (s := univ) fun i _ ↦ le i) ?_
  change _ ≤ (∑ i, (entry i).words) + F.count + 1
  omega

def Payload (h : ℕ) (out : Value) :=
  ∃ (z : Value) (R : RationalSpace (Fin I.n)) (F : EdgeSum I.n) (v : Value),
    out = .pair I.src (.pair z v) ∧
    I.B.Narrowed I.L (2 * (finrank ℚ I.L + g - 1) * D) z ∧
    dist I.L R ≤ h^2 ∧ μ R ≤ 2^h ∧ Interface.Output F R h v

/-- Narrow once for the original label. The same finite box and the same
description of the two factors are used for all translated slices. -/
theorem initial (D : ℕ) (hD : 1 ≤ D) :
    ∃ h, ∀ g (hg : 1 ≤ g),
      Solves (make (@N D g) src (words hD hg)) (fun i ↦ i.Payload h) := by
  obtain ⟨C,ha⟩ := boundedDistanceToRegularity D hD
  -- Theorem B supplies a single constant before the group size is fixed.
  obtain ⟨b,pos,hb⟩ := approximationByTUBlocks
  let h := b * (C + Nat.log 2 D)
  obtain ⟨near,d₁,e₁,hn⟩ := nearSignedBlocks D C b hD ha pos hb
  obtain ⟨join,c,d₂,e₂,hj⟩ := interface
  obtain ⟨basis,d₃,e₃,hb'⟩ := chartsAndSmallBases.2 D hD
  refine ⟨h,?_⟩
  intro g hg
  obtain ⟨clip,d,e,hc⟩ := narrowBoxes D g hD hg
  let E := make (@N D g) src (words hD hg)
  have input : Act E src := Act.arg E rfl
  have a := Fast.act input
  have seed : Act E fun _ ↦ Seed.seed true := input.fst
  have box : Act E (fun i ↦ i.B.input) := input.snd.snd.snd
  have prep : Act E (fun i ↦ start (.pair (.idx i.n) i.A.input)) :=
    seed.pair (box.fst.fst.len.pair input.snd.fst)
  obtain ⟨z,hz,ok⟩ := a.call (show Time E.N N from Small.base)
    (fun i ↦ hc i.L i.A i.B i.desc i.cap i.order)
  obtain ⟨m,hm,res⟩ := (Fast.act prep).call (show Time E.N N from Small.base)
    (fun i ↦ hb' i.L i.A i.desc i.cap)
  choose k r Φ Q eq good using res
  have arg := (Fast.act seed).pair (hm.congr eq).fst
  have dim : Time E.N fun i ↦ i.n + k i := by
    refine (Small.base.add Small.base).mono fun i ↦ ?_
    have hk := ((integralBasis_iff _ _).mp (good i).1).dim
    have lim : finrank ℚ i.L ≤ i.n := by simpa using i.L.finrank_le
    change _ ≤ i.n+i.r+(i.n+i.r)
    omega
  obtain ⟨u,hu,close⟩ := arg.call dim (fun i ↦ hn i.L (Φ i) (good i).1 i.cap)
  choose R F distBound _spec cap present pack output using close
  have lists : Fast E (fun i ↦ (F i).output) := hu.congr output
  have small : Time E.N fun i ↦ Interface.inputSize (F i) :=
    lists.fit.1.mono fun i ↦ entries (F i)
  obtain ⟨v,hv,endF⟩ := ((Fast.act seed).pair lists).call small
    (fun i ↦ hj (R i) (F i) h (cap i) (present i) (pack i))
  exact ⟨_,a.pair (hz.pair hv),fun i ↦
    ⟨z i,R i,F i,v i,rfl,ok i,distBound i,cap i,(endF i).2⟩⟩

end Instance

/-- Two descriptions of the same product, inside L and inside R.
The keys are the levels of the retained rows on L. -/
structure Translates (S : Slices n) (B : Box n) (L R : RationalSpace (Fin n))
    (K : ℕ) where
  inj : Function.Injective S.blocks.useKernel
  sys : ∀ i, (S.blocks.system i).System
  sum : ∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (S.blocks.coord ⟨i, j⟩)) ∈
    (S.blocks.system i).space (S.blocks.useKernel i)
  rank : S.k ≤ K
  bound : ∀ i j, (S.F i j).natAbs ≤ K
  rows : ℕ
  H : Matrix (Fin rows) (Fin n) ℤ
  eq : L ⊓ kernel H = R ⊓ kernel S.F
  base : ∀ i, (S.v i).val - B.y₀.val ∈ L
  target : ∀ i, overQ S.F *ᵥ (S.v i).val = intVec ℚ (S.t i)
  distinct : Function.Injective fun i ↦ overQ H *ᵥ (S.v i).val
  cover : ∀ y ∈ Set.Icc S.ℓ S.u, intVec ℚ y - B.y₀.val ∈ L →
    ∃ i, overQ H *ᵥ (S.v i).val = intVec ℚ (H *ᵥ y)

namespace Translates

variable {S : Slices n} {B : Box n} {L R : RationalSpace (Fin n)} {K : ℕ}

private theorem castVec (T : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℤ) :
    overQ T *ᵥ intVec ℚ y = intVec ℚ (T *ᵥ y) :=
  (funext ((Int.castRingHom ℚ).map_mulVec _ _)).symm

private theorem level (a : Translates S B L R K) (y : Fin n → ℤ) (i : Fin S.count) :
    (intVec ℚ y - (S.v i).val ∈ R ∧ S.F *ᵥ y = S.t i) ↔
      intVec ℚ y - B.y₀.val ∈ L ∧ overQ a.H *ᵥ (S.v i).val = intVec ℚ (a.H *ᵥ y) := by
  have base : intVec ℚ y - B.y₀.val ∈ L ↔ intVec ℚ y - (S.v i).val ∈ L := by
    constructor
    · intro h
      simpa only [sub_sub_sub_cancel_right] using L.sub_mem h (a.base i)
    intro h
    simpa only [sub_add_sub_cancel] using L.add_mem h (a.base i)
  have test : S.F *ᵥ y = S.t i ↔ intVec ℚ y - (S.v i).val ∈ kernel S.F := by
    change _ ↔ overQ S.F *ᵥ _ = 0
    rw [mulVec_sub,castVec,a.target,sub_eq_zero]
    simp [funext_iff,intVec]
  have other : overQ a.H *ᵥ (S.v i).val = intVec ℚ (a.H *ᵥ y) ↔
      intVec ℚ y - (S.v i).val ∈ kernel a.H := by
    change _ ↔ overQ a.H *ᵥ _ = 0
    rw [mulVec_sub,castVec,sub_eq_zero,eq_comm]
  rw [base,test,other]
  exact (congrArg (fun U : RationalSpace (Fin n) ↦ intVec ℚ y - (S.v i).val ∈ U)
    a.eq.symm).to_iff

theorem partition (a : Translates S B L R K) {W : ℕ} (box : S.Narrows B L W) :
    S.Partitions B L R K := by
  refine ⟨a.inj,a.sys,a.sum,a.rank,a.bound,a.base,?_,?_⟩
  · intro i j diff
    apply Set.disjoint_left.mpr
    rintro y ⟨⟨hi,_⟩,ti⟩ ⟨⟨hj,_⟩,tj⟩
    exact diff (a.distinct (((a.level y i).mp ⟨hi,ti⟩).2.trans
      ((a.level y j).mp ⟨hj,tj⟩).2.symm))
  ext y
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,⟨inR,lo,hi,label⟩,t⟩
    exact ⟨⟨((a.level y i).mp ⟨inR,t⟩).1,
      ⟨fun j b eq ↦ (box.2.1.1 j b eq).trans (lo j),
       fun j b eq ↦ (hi j).trans (box.2.2.1.2 j b eq)⟩,label⟩,lo,hi⟩
  rintro ⟨⟨mem,_,label⟩,lo,hi⟩
  obtain ⟨i,eq⟩ := a.cover y ⟨lo,hi⟩ mem
  obtain ⟨inR,t⟩ := (a.level y i).mpr ⟨mem,eq⟩
  exact ⟨i,⟨inR,lo,hi,label⟩,t⟩

end Translates
open Shared splittingInTheoremC_aux_data

variable {D : ℕ}

/-- The dual extension gives exactly the extra equations that are priced.
The determinant bound is for the entire stack including the old rows. -/
theorem extend {K : ℕ} (S : TUBlocks n) (b : Bool) (Z : RationalSpace (Fin n))
    (hi : S.Independent) (hp : S.linkGraph.PackingAtMost K)
    (hc : finrank ℚ (S.space b) - finrank ℚ Z ≤ K)
    (hz : Z ≤ S.space b) (hR : μ (S.space b) ≤ K+1) (hZ : μ Z ≤ K+1)
    (X : Matrix (Fin n) (Fin m) ℤ)
    (Y : Matrix (Fin n) (Fin (finrank ℚ (dual Z) - finrank ℚ (dual (S.space b)))) ℤ)
    (hT : LatticeBasis X (dual (S.space b))) (hY : SmallExtension (dual (S.space b)) (dual Z) Y) :
    leastModulusPricingForBoxProblem_aux_factor K S b Yᵀ ∧
    kernel Xᵀ = S.space b ∧ kernel (Xᵀ.fromRows Yᵀ) = Z := by
  let R := S.space b
  let k := finrank ℚ (dual Z) - finrank ℚ (dual R)
  have hk : k = finrank ℚ R - finrank ℚ Z := by
    have := Binary.finrank_add_finrank_dual Z
    have := Binary.finrank_add_finrank_dual R
    unfold k
    rw [dual_eq,dual_eq]
    omega
  have hkh : k ≤ K := hk.trans_le hc
  have hTF : LatticeBasis (Xᵀ.fromRows Yᵀ)ᵀ (dual Z) := by
    rw [transpose_fromRows,transpose_transpose,transpose_transpose]
    exact hY.2.1 X hT
  have low : μ (dual R) ≤ K+1 := (latticeBasesAndDuality R).2.2.1.trans_le hR
  have high : μ (dual Z) ≤ K+1 := (latticeBasesAndDuality Z).2.2.1.trans_le hZ
  have short : EntriesAtMost Yᵀ (K + K * (K+1)) := fun i j ↦
    (hY.1 j i).trans (Nat.add_le_add (show μ (dual R) - 1 ≤ K by omega)
      (Nat.mul_le_mul hkh high))
  have eqT := (splittingInTheoremC_aux_minors Xᵀ R hT hR).1
  obtain ⟨eqTF,minors⟩ := splittingInTheoremC_aux_minors _ Z hTF hZ
  exact ⟨⟨hi,hp,fun _ ↦ ⟨m,Z,Xᵀ,hz,hc,hR,hZ,hkh,hT,hTF,short,minors⟩⟩,eqT,eqTF⟩

/-- Prepared translates, their equations and the distinct keys used for the partition. -/
def Compiled (g K d : ℕ) (I : Instance D g) (out : Value) :=
  (out = .bit false ∧ I.B.Correct I.L .infeasible) ∨
  ∃ (S : Slices I.n) (R : RationalSpace (Fin I.n)), out = .pair (.bit true) S.output ∧
    S.Narrows I.B I.L (2 * (I.n+g) * D) ∧ dist I.L R ≤ K ∧
    Nonempty (Translates S I.B I.L R K) ∧ S.count ≤ (I.n+2)^d ∧
    ∀ i, leastModulusPricingForBoxProblem_aux_equations S R i K

def Finish (D g h K d : ℕ) :=
  ∀ (E : Env (Instance D g)), E.N = Instance.N → ∀ x, Fast E x →
    (∀ i : Instance D g, i.Payload h (x i)) → Solves E (Compiled g K d)

theorem raiseService {r d d' e e' M : ℕ} {A : Presentation n r} {S : Slices n}
    {B : Box n} {R : RationalSpace (Fin n)} {i : Fin S.count} {p : Program}
    (hd : d ≤ d') (he : e ≤ e') (run : Service A S B R i p M d e) :
    Service A S B R i p M d' e' := by
  intro q cap ok
  obtain ⟨a,y,exec,calls,time,bits,result⟩ := run q cap ok
  exact ⟨a,y,exec,calls,time.trans (Nat.pow_le_pow_right (by omega) hd),
    bits.trans (Nat.pow_le_pow_right (by omega) he),result⟩

namespace Split

open leastModulusPricingForBoxProblem_aux_relaxation

variable (S : Slices n) (B : Box n) (i : Fin S.count)

private def restrict {A : Type} (x : Fin n → A) (j : Fin S.blocks.count) :=
  fun l : Fin (S.blocks.size j) ↦ x (S.blocks.coord ⟨j,l⟩)

private def join (x : ∀ j, Fin (S.blocks.size j) → ℤ) (k : Fin n) :=
  let p := S.blocks.coord.symm k
  x p.1 p.2

private theorem restrict_join (x : ∀ j, Fin (S.blocks.size j) → ℤ) (j : Fin S.blocks.count) :
    restrict S (join S x) j = x j := by
  funext l
  exact congrArg (fun p : Σ j, Fin (S.blocks.size j) ↦ x p.1 p.2)
    (S.blocks.coord.symm_apply_apply ⟨j,l⟩)

private def localLabel (x : Fin n → ℤ) (j : Fin S.blocks.count) : B.labels.G :=
  IP.evaluate (restrict S B.labels.γ j) (restrict S x j)

private theorem total (x : Fin n → ℤ) : ∑ j, localLabel S B x j = label B.labels x := by
  unfold localLabel label IP.evaluate
  rw [← Equiv.sum_comp S.blocks.coord, Fintype.sum_sigma]
  rfl

private theorem value (c x : Fin n → ℤ) :
    ∑ j, restrict S c j ⬝ᵥ restrict S x j = c ⬝ᵥ x := by
  unfold dotProduct
  rw [← Equiv.sum_comp S.blocks.coord, Fintype.sum_sigma]
  rfl

private def box (j : Fin S.blocks.count) (r : B.labels.G) : Box (S.blocks.size j) where
  y₀ := ⟨restrict S (S.v i).num j,restrict S (S.v i).den j,fun _ ↦ (S.v i).pos _⟩
  lower := some ∘ restrict S S.ℓ j
  upper := some ∘ restrict S S.u j
  profit := restrict S S.p j
  labels := ⟨B.labels.m,B.labels.G,B.labels.add,B.labels.e,restrict S B.labels.γ j,r⟩

variable {S} {r : Fin S.blocks.count → ℕ} (f : (Σ j, Fin (r j)) ≃ Fin S.k)
    (F : ∀ j, Matrix (Fin (r j)) (Fin (S.blocks.size j)) ℤ)

private def target (i : Fin S.count) (j : Fin S.blocks.count) :=
  fun k ↦ S.t i (f ⟨j,k⟩)

private def localPoints (B : Box n) (i : Fin S.count) (m : ℕ)
    (a : Fin S.blocks.count → B.labels.G) (j : Fin S.blocks.count) :=
  atModulus (points (box S B i j (a j)) ((S.blocks.system j).space (S.blocks.useKernel j))
    (restrict S S.ℓ j) (restrict S S.u j)) (F j) (target f i j) m

private theorem congruences (i : Fin S.count) (m : ℕ) (x : Fin n → ℤ)
    (diag : ∀ j k, (S.F *ᵥ x) (f ⟨j,k⟩) = (F j *ᵥ restrict S x j) k) :
    S.F *ᵥ x ∈ residue (S.t i) m ↔
      ∀ j, F j *ᵥ restrict S x j ∈ residue (target f i j) m := by
  constructor
  · rintro ⟨w,eq⟩ j
    refine ⟨fun k ↦ w (f ⟨j,k⟩),?_⟩
    funext k
    rw [← diag,eq]
    rfl
  intro h
  choose w hw using h
  refine ⟨fun k ↦ w (f.symm k).1 (f.symm k).2,?_⟩
  funext l
  obtain ⟨⟨j,k⟩,rfl⟩ := f.surjective l
  rw [diag,hw]
  simp only [target, Pi.add_apply, Pi.smul_apply]
  exact congrArg (fun p : Σ j, Fin (r j) ↦ S.t i (f ⟨j,k⟩) + m • w p.1 p.2)
    (f.symm_apply_apply ⟨j,k⟩).symm

/-- The original label is split over the two nonempty factors only.
All congruence targets are fixed before trying the split. -/
private theorem feasible (i : Fin S.count) (R : RationalSpace (Fin n)) (m : ℕ)
    (x : Fin n → ℤ) (sum : ∀ y, y ∈ R ↔ ∀ j, restrict S y j ∈
      (S.blocks.system j).space (S.blocks.useKernel j))
    (diag : ∀ j k, (S.F *ᵥ x) (f ⟨j,k⟩) = (F j *ᵥ restrict S x j) k) :
    x ∈ atModulus (S.X B R i) S.F (S.t i) m ↔
      ∃ a : Fin S.blocks.count → B.labels.G, ∑ j, a j = B.labels.r ∧
        ∀ j, restrict S x j ∈ localPoints f F B i m a j := by
  constructor
  · rintro ⟨⟨inR,lo,hi,lab⟩,cong⟩
    refine ⟨localLabel S B x,(total S B x).trans lab,fun j ↦
      ⟨⟨(sum _).mp inR j,fun _ ↦ lo _,fun _ ↦ hi _,rfl⟩,?_⟩⟩
    exact (congruences f F i m x diag).mp cong j
  rintro ⟨a,eq,ok⟩
  have levels : localLabel S B x = a := funext fun j ↦ (ok j).1.2.2.2
  refine ⟨⟨(sum _).mpr (fun j ↦ (ok j).1.1),?_,?_,(total S B x).symm.trans
    (levels.symm ▸ eq)⟩,(congruences f F i m x diag).mpr (fun j ↦ (ok j).2)⟩
  · intro k
    obtain ⟨⟨j,l⟩,rfl⟩ := S.blocks.coord.surjective k
    exact (ok j).1.2.1 l
  · intro k
    obtain ⟨⟨j,l⟩,rfl⟩ := S.blocks.coord.surjective k
    exact (ok j).1.2.2.1 l

/-- Keep the common row numbering for both restricted problems. Outside a
factor all its local rows are zero, and they receive a zero target. -/
private def columns (S : Slices n) (j : Fin S.blocks.count) :=
  S.F.submatrix id (fun l ↦ S.blocks.coord ⟨j,l⟩)

private def demand (S : Slices n) (i : Fin S.count) (j : Fin S.blocks.count) :=
  fun k ↦ if ∀ l, columns S j k l = 0 then 0 else S.t i k

private theorem own (j : Fin S.blocks.count) (k : Fin (r j))
    (diag : ∀ z, (S.F *ᵥ z) (f ⟨j,k⟩) = (F j *ᵥ restrict S z j) k) (l) :
    columns S j (f ⟨j,k⟩) l = F j k l := by
  have he : restrict S (Pi.single (S.blocks.coord ⟨j,l⟩) (1 : ℤ)) j = Pi.single l 1 := by
    ext a
    simp [restrict,Pi.single_apply]
  have h := diag (Pi.single (S.blocks.coord ⟨j,l⟩) 1)
  simp only [he,mulVec_single,MulOpposite.op_one,one_smul] at h
  exact h

private theorem other (j : Fin S.blocks.count) (k : Fin (r j))
    (diag : ∀ z, (S.F *ᵥ z) (f ⟨j,k⟩) = (F j *ᵥ restrict S z j) k)
    (j' : Fin S.blocks.count) (ne : j ≠ j') (l) :
    columns S j' (f ⟨j,k⟩) l = 0 := by
  have he : restrict S (Pi.single (S.blocks.coord ⟨j',l⟩) (1 : ℤ)) j = 0 := by
    ext a
    simp [restrict,ne]
  have h := diag (Pi.single (S.blocks.coord ⟨j',l⟩) 1)
  simp only [he,mulVec_zero,mulVec_single,MulOpposite.op_one,one_smul] at h
  exact h

private theorem padded (i : Fin S.count) (m : ℕ) (j : Fin S.blocks.count)
    (x : Fin (S.blocks.size j) → ℤ)
    (diag : ∀ z j k, (S.F *ᵥ z) (f ⟨j,k⟩) = (F j *ᵥ restrict S z j) k)
    (ht : overQ S.F *ᵥ (S.v i).val = intVec ℚ (S.t i)) :
    columns S j *ᵥ x ∈ residue (demand S i j) m ↔
      F j *ᵥ x ∈ residue (target f i j) m := by
  have zero (k) (h : ∀ l, columns S j k l = 0) :
      (columns S j *ᵥ x) k = 0 ∧ demand S i j k = 0 := by
    simp [demand,h,mulVec,dotProduct]
  have equal (k : Fin (r j)) : (columns S j *ᵥ x) (f ⟨j,k⟩) = (F j *ᵥ x) k ∧
      demand S i j (f ⟨j,k⟩) = target f i j k := by
    have eq := own f F j k (fun z ↦ diag z j k)
    constructor
    · exact congrArg (fun v ↦ v ⬝ᵥ x) (funext eq)
    unfold demand target
    split
    · rename_i h
      have hz : ∀ l, S.F (f ⟨j,k⟩) l = 0 := by
        intro l
        obtain ⟨⟨a,b⟩,rfl⟩ := S.blocks.coord.surjective l
        by_cases e : j = a
        · subst a; exact h b
        exact other f F j k (fun z ↦ diag z j k) a e b
      apply Int.cast_injective (α := ℚ)
      have t := congrFun ht (f ⟨j,k⟩)
      simpa [intVec,overQ,mulVec,dotProduct,hz] using t
    · rfl
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨fun k ↦ w (f ⟨j,k⟩),funext fun k ↦ ?_⟩
    rw [← (equal k).1, hw]
    simp only [Pi.add_apply,Pi.smul_apply,(equal k).2]
  rintro ⟨w,hw⟩
  let v : (Σ a, Fin (r a)) → ℤ := fun ⟨a,b⟩ ↦ if h : a = j then w (h ▸ b) else 0
  refine ⟨v ∘ f.symm,funext fun l ↦ ?_⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := f.surjective l
  simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,Equiv.symm_apply_apply]
  by_cases e : a = j
  · subst a
    rw [(equal b).1,(equal b).2,hw]
    simp [v]
  obtain ⟨left,right⟩ := zero _ (other f F a b (fun z ↦ diag z a b) j e)
  simp [left,right,v,e]

/-- A congruence problem on the original coordinates. The two local
matrices are obtained by reading columns in the returned coordinate order. -/
private structure Trial (g K M : ℕ) where
  n : ℕ
  S : Slices n
  i : Fin S.count
  B : Box n
  R : RationalSpace (Fin n)
  m : ℕ
  c : Fin n → ℤ
  order : B.labels.m ≤ g
  rank : S.k ≤ K
  pos : 1 ≤ m
  cap : m ≤ M
  inj : Function.Injective S.blocks.useKernel
  sys : ∀ j, (S.blocks.system j).System
  sum : ∀ y, y ∈ R ↔ ∀ j, restrict S y j ∈ (S.blocks.system j).space (S.blocks.useKernel j)
  ht : overQ S.F *ᵥ (S.v i).val = intVec ℚ (S.t i)
  data : leastModulusPricingForBoxProblem_aux_equations S R i K

namespace Trial

variable {g K M : ℕ} (J : Trial g K M)

private def src : Value :=
  start (.pair J.S.output (.pair J.B.labels.input
    (.pair (.idx J.i.val) (.pair (.idx J.m) (.integerVector J.c)))))

private def a (b : Fin J.B.labels.m) (j : Fin J.S.blocks.count) : J.B.labels.G :=
  if J.S.blocks.useKernel j then J.B.labels.r - J.B.labels.e b else J.B.labels.e b

private def part (b : Fin J.B.labels.m) (j : Fin J.S.blocks.count) :=
  box J.S J.B J.i j (J.a b j)

private def X (b : Fin J.B.labels.m) (j : Fin J.S.blocks.count) :=
  atModulus (points (J.part b j) ((J.S.blocks.system j).space (J.S.blocks.useKernel j))
    (restrict J.S J.S.ℓ j) (restrict J.S J.S.u j))
    (columns J.S j) (demand J.S J.i j) J.m

private def Y := atModulus (J.S.X J.B J.R J.i) J.S.F (J.S.t J.i) J.m

private def piece (b : Fin J.B.labels.m) :=
  {y ∈ J.Y | localLabel J.S J.B y = J.a b}

private theorem product (b : Fin J.B.labels.m) (y : Fin J.n → ℤ) :
    y ∈ J.piece b ↔ label J.B.labels y = J.B.labels.r ∧
      ∀ j, restrict J.S y j ∈ J.X b j := by
  obtain ⟨_,_,_,r,f,F,_,_,diag,_⟩ := J.data
  constructor
  · rintro ⟨⟨⟨mem,lo,hi,label⟩,cong⟩,labels⟩
    refine ⟨label,fun j ↦ ⟨⟨(J.sum _).mp mem j,fun _ ↦ lo _,fun _ ↦ hi _,
      congrFun labels j⟩,?_⟩⟩
    exact (padded f F J.i J.m j _ diag J.ht).mpr
      ((congruences f F J.i J.m y (diag y)).mp cong j)
  rintro ⟨lab,h⟩
  have labels : localLabel J.S J.B y = J.a b := funext fun j ↦ (h j).1.2.2.2
  refine ⟨(feasible J.B f F J.i J.R J.m y J.sum (diag y)).mpr
    ⟨_,labels ▸ (total J.S J.B y).trans lab,fun j ↦ ⟨(h j).1,?_⟩⟩,labels⟩
  exact (padded f F J.i J.m j _ diag J.ht).mp (h j).2

private theorem covers (y) (hy : y ∈ J.Y) : ∃ b, y ∈ J.piece b := by
  let d := localLabel J.S J.B y
  have lab : ∑ j, d j = J.B.labels.r := (total J.S J.B y).trans hy.1.2.2.2
  let z := ∑ j, if J.S.blocks.useKernel j then 0 else d j
  refine ⟨J.B.labels.e.symm z,hy,funext fun j ↦ ?_⟩
  unfold a
  rw [Equiv.apply_symm_apply]
  change d j = _
  split
  · rename_i bit
    apply eq_sub_iff_add_eq.mpr
    rw [← lab]
    have one : ∑ l, (if J.S.blocks.useKernel l then d l else 0) = d j := by
      rw [sum_eq_single j]
      · simp [bit]
      · exact fun l _ ne ↦ ite_eq_right (fun h ↦ ne (J.inj (h.trans bit.symm)))
      · simp
    rw [← one]
    unfold z
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by cases J.S.blocks.useKernel l <;> simp
  · rename_i bit
    unfold z
    rw [sum_eq_single j]
    · simp [bit]
    · intro l _ ne
      have h : J.S.blocks.useKernel l = true := by
        by_contra hn
        exact ne (J.inj ((Bool.eq_false_iff.mpr hn).trans (Bool.eq_false_iff.mpr bit).symm))
      simp [h]
    · simp

private theorem pack (j) : (J.S.blocks.system j).linkGraph.PackingAtMost K := by
  obtain ⟨_,_,_,_,_,_,_,_,_,factors⟩ := J.data
  exact (factors j).2.1

variable {Ω : Type 1} {E : Env Ω} {T : Ω → Trial g K M}
  {b : ∀ i, Fin (T i).B.labels.m} {j : ∀ i, Fin (T i).S.blocks.count}

private theorem read {n m : Ω → ℕ} {x : ∀ i, Fin (n i) → Value}
    {f : ∀ i, Fin (m i) → Fin (n i)}
    (map : SP E (fun i ↦ .vec (m i) fun l ↦ .idx (f i l).val))
    (vec : SP E (fun i ↦ .vec (n i) (x i))) :
    SP E (fun i ↦ .vec (m i) fun l ↦ x i (f i l)) :=
  map.len.vec fun _ r l ↦ (vec.pull r).get (i := fun i ↦ f i.1 i.2)
    ((map.pull r).get (i := fun i ↦ i.2) l)

private theorem rhs (mat : SP E (fun i ↦ .integerMatrix (columns (T i).S (j i))))
    (t : SP E (fun i ↦ .integerVector ((T i).S.t (T i).i))) :
    SP E (fun i ↦ .integerVector (demand (T i).S (T i).i (j i))) := by
  refine t.len.vec fun D r k ↦ ?_
  have row := (mat.pull r).get (i := fun i ↦ i.2) k
  have test := row.len.all (R := fun i l ↦ columns (T i.1).S (j i.1) i.2 l = 0)
    fun F s l ↦ (((row.pull s).entry l).eqQ (Run.zeroQ F)).iff fun _ ↦ Int.cast_eq_zero
  exact (test.ite (Run.zeroQ D) ((t.pull r).entry k)).congr fun i ↦ by
    change (if ∀ l, columns (T i.1).S (j i.1) i.2 l = 0 then Value.rat 0 else
      .rat ((T i.1).S.t (T i.1).i i.2)) = .rat (demand (T i.1).S (T i.1).i (j i.1) i.2)
    unfold demand
    split <;> simp

private theorem targetCode (labels : SP E (fun i ↦ (T i).B.labels.input))
    (bit : SP E (fun i ↦ .bit ((T i).S.blocks.useKernel (j i))))
    (idx : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .groupIndex (T i).B.labels.e ((T i).a (b i) (j i))) := by
  have x : SP E (fun i ↦ .element (T i).B.labels.e ((T i).B.labels.e (b i))) :=
    idx.congr fun _ ↦ by simp [Value.element]
  have y := labels.labellingGroup.groupSub labels.snd.snd x
  have test : SP E (fun i ↦ .bit (decide ((T i).S.blocks.useKernel (j i) = true))) :=
    bit.congr fun _ ↦ by simp
  exact (test.ite y x).congr fun i ↦ by unfold a; split <;> rfl

private theorem localRun (hg : 1 ≤ g) (hm : 1 ≤ M)
    (input : Fast E (fun i ↦ (T i).src))
    (idx : Fast E (fun i ↦ .idx (b i).val)) (num : Fast E (fun i ↦ .idx (j i).val)) :
    Solves E (fun i ↦ MaxReply ((T i).X (b i) (j i))
      (restrict (T i).S (T i).c (j i))) := by
  have seed := input.fst
  have S := input.snd.fst
  have rest := input.snd.snd
  have block := Fast.sp seed (S.snd.snd.fst.snd.pair num)
    fun _ a ↦ a.fst.get (i := j) a.snd
  have item := Fast.sp seed (S.snd.snd.snd.snd.pair rest.snd.fst)
    fun _ a ↦ a.fst.get (i := fun i ↦ (T i).i) a.snd
  have lab : Fast E (fun i ↦ ((T i).part (b i) (j i)).labels.input) := by
    refine Fast.sp seed (rest.fst.pair (block.pair idx)) fun _ a ↦ ?_
    exact a.fst.fst.both ((read a.snd.fst.fst a.fst.snd.fst).both
      (targetCode (T := T) (j := j) (b := b) a.fst a.snd.fst.snd.fst a.snd.snd))
  have mat : Fast E (fun i ↦ .integerMatrix (columns (T i).S (j i))) := by
    refine Fast.sp seed (block.fst.pair S.snd.snd.snd.fst) fun _ a ↦ ?_
    exact a.snd.len.vec fun _ r l ↦ read (a.fst.pull r)
      ((a.snd.pull r).get (i := fun i ↦ i.2) l)
  have target := Fast.sp seed (mat.pair item.snd) fun _ a ↦
    rhs (T := T) (j := j) a.fst a.snd
  have sub {x : ∀ i, Fin (T i).n → ℤ} (hx : Fast E fun i ↦ .integerVector (x i)) :
      Fast E (fun i ↦ .integerVector (restrict (T i).S (x i) (j i))) :=
    Fast.sp seed (block.fst.pair hx) fun _ a ↦ read a.fst a.snd
  have base : Fast E (fun i ↦ .fractions ((T i).part (b i) (j i)).y₀) :=
    Fast.sp seed (block.fst.pair item.fst) fun _ a ↦
      (read a.fst a.snd.fst).both (read a.fst a.snd.snd)
  exact optimize hg hm (fun i ↦ (T i).S.blocks.system (j i))
    (fun i ↦ (T i).S.blocks.useKernel (j i)) (fun i ↦ (T i).part (b i) (j i))
    (fun i ↦ columns (T i).S (j i)) (fun i ↦ demand (T i).S (T i).i (j i))
    _ _ _ (fun i ↦ (T i).m) (fun i ↦ (T i).sys _) (fun i ↦ (T i).pack _)
    (fun i ↦ (T i).order) (fun i ↦ (T i).rank) (fun i ↦ (T i).pos) (fun i ↦ (T i).cap)
    seed block.snd.snd block.snd.fst base lab mat target (sub S.fst.fst) (sub S.fst.snd)
    (sub rest.snd.snd.snd) rest.snd.snd.fst

private theorem tabulate (hg : 1 ≤ g) (hm : 1 ≤ M)
    (input : Fast E (fun i ↦ (T i).src)) (idx : Fast E (fun i ↦ .idx (b i).val)) :
    ∃ v : ∀ i, Fin (T i).S.blocks.count → Value,
      Fast E (fun i ↦ .vec _ (v i)) ∧ ∀ i j,
        MaxReply ((T i).X (b i) j) (restrict (T i).S (T i).c j) (v i j) := by
  have count := Fast.sp input.fst input.snd.fst.snd.snd.fst.snd fun _ a ↦ a.len
  exact count.tab fun _ pull num ↦
    localRun (Ω := Steps (fun i ↦ (T i).S.blocks.count)) (T := fun i ↦ T i.1) (b := fun i ↦ b i.1) (j := fun i ↦ i.2) hg hm
      (pull input) (pull idx) num

private theorem joined (S : Slices n)
    (x : ∀ j, Fin (S.blocks.size j) → ℤ) (l : Fin n) :
    (∑ j, ∑ k, if S.blocks.coord ⟨j,k⟩ = l then (x j k : ℚ) else 0) =
      (join S x l : ℚ) := by
  let v := fun p : Σ j, Fin (S.blocks.size j) ↦
    if S.blocks.coord p = l then (x p.1 p.2 : ℚ) else 0
  change (∑ j, ∑ k, v ⟨j,k⟩) = _
  rw [← Fintype.sum_sigma, sum_eq_single (S.blocks.coord.symm l)]
  · simp [v,join]
  · intro p _ h
    exact ite_eq_right (mt (S.blocks.coord.eq_symm_apply.mpr) h)
  · simp

set_option maxHeartbeats 600000 in
private theorem joinCode
    {x : ∀ i, ∀ k, Fin ((T i).S.blocks.size k) → ℤ}
    (input : SP E (fun i ↦ (T i).src))
    (vec : SP E (fun i ↦ .vec (T i).S.blocks.count fun k ↦
      .pair (.bit true) (.integerVector (x i k)))) :
    SP E (fun i ↦ .integerVector (join (T i).S (x i))) := by
  have blocks := input.snd.fst.snd.snd.fst.snd
  refine input.snd.fst.fst.fst.len.vec fun _ r l ↦ ?_
  refine ((vec.len.pull r).sumQ (x := fun i j ↦ ∑ k,
    if (T i.1).S.blocks.coord ⟨j,k⟩ = i.2 then (x i.1 j k : ℚ) else 0) ?_).congr
    fun i ↦ congrArg Value.rat (joined (T i.1).S (x i.1) i.2)
  intro _ s j
  have vals := ((vec.pull (s.trans r)).get (i := fun i ↦ i.2) j).snd
  have cols := ((blocks.pull (s.trans r)).get (i := fun i ↦ i.2) j).fst
  refine vals.len.sumQ fun D u k ↦ ?_
  have a := (cols.pull u).get (i := fun i ↦ i.2) k
  exact (a.eqFin (l.pull (u.trans s))).iteQ ((vals.pull u).entry k) (Run.zeroQ D)

private theorem payload {Y : Set (Fin n → ℤ)} {c : Fin n → ℤ} {v : Value}
    (h : MaxReply Y c v) : ∃ w, v = .pair (.bit (decide Y.Nonempty)) w := by
  rcases h with ⟨rfl,rfl⟩|⟨x,hx,rfl,_⟩
  · exact ⟨.bit false, by simp⟩
  · have ne : Y.Nonempty := ⟨x,hx⟩
    exact ⟨.integerVector x,by simp [ne]⟩

private theorem point {Y : Set (Fin n → ℤ)} {c : Fin n → ℤ} {v : Value}
    (h : MaxReply Y c v) (ne : Y.Nonempty) :
    ∃ x ∈ Y, v = .pair (.bit true) (.integerVector x) ∧ ∀ y ∈ Y, c ⬝ᵥ y ≤ c ⬝ᵥ x :=
  h.resolve_left fun a ↦ ne.ne_empty a.1

private theorem merge (b : Fin J.B.labels.m)
    (x : ∀ j, Fin (J.S.blocks.size j) → ℤ) (hx : ∀ j, x j ∈ J.X b j)
    (best : ∀ j y, y ∈ J.X b j →
      restrict J.S J.c j ⬝ᵥ y ≤ restrict J.S J.c j ⬝ᵥ x j) :
    let z := join J.S x
    MaxReply (J.piece b) J.c (if label J.B.labels z = J.B.labels.r then
      .pair (.bit true) (.integerVector z) else .pair (.bit false) (.bit false)) := by
  intro z
  have loc (j) : restrict J.S z j ∈ J.X b j := by unfold z; rw [restrict_join]; exact hx j
  split
  · rename_i lab
    refine .inr ⟨z,(J.product b z).mpr ⟨lab,loc⟩,rfl,fun y hy ↦ ?_⟩
    rw [← value J.S J.c y,← value J.S J.c z]
    exact sum_le_sum fun j _ ↦ by
      unfold z
      rw [restrict_join]
      exact best j _ (((J.product b y).mp hy).2 j)
  rename_i bad
  refine .inl ⟨Set.eq_empty_of_forall_notMem fun y hy ↦ bad ?_,rfl⟩
  have eq : localLabel J.S J.B z = J.a b := funext fun j ↦ (loc j).1.2.2.2
  rw [← total J.S J.B z,eq,← hy.2,total]
  exact hy.1.1.2.2.2

private theorem one (hg : 1 ≤ g) (hm : 1 ≤ M)
    (input : Fast E (fun i ↦ (T i).src)) (idx : Fast E (fun i ↦ .idx (b i).val)) :
    Solves E (fun i ↦ MaxReply ((T i).piece (b i)) (T i).c) := by
  obtain ⟨v,hv,good⟩ := tabulate (T := T) (b := b) hg hm input idx
  choose w eq using fun i j ↦ payload (good i j)
  let C := fun i ↦ ∀ j, ((T i).X (b i) j).Nonempty
  have test : Fast E (fun i ↦ .bit (decide (C i))) := by
    have table := hv.congr (fun i ↦ congrArg (Value.vec _) (funext (eq i)))
    exact Fast.sp input.fst table fun _ a ↦ a.len.all
      (R := fun i j ↦ ((T i).X (b i) j).Nonempty) fun _ r j ↦
        ((a.pull r).get (i := fun i ↦ i.2) j).fst
  refine Solves.branch test ?_ ?_
  · choose x hx he best using fun (i : Subtype C) j ↦ point (good i.1 j) (i.2 j)
    have table := (hv.on C).congr fun i ↦ congrArg (Value.vec _) (funext (he i))
    let z := fun i : Subtype C ↦ join (T i.1).S (x i)
    have ans : Fast (E.on C) (fun i ↦ .integerVector (z i)) :=
      Fast.sp (input.fst.on C) ((input.on C).pair table) fun _ a ↦
        joinCode (Ω := Subtype C) (T := fun i ↦ T i.1) a.fst a.snd
    have ok : Fast (E.on C)
        (fun i ↦ .bit (decide (label (T i.1).B.labels (z i) = (T i.1).B.labels.r))) := by
      refine Fast.isp (input.fst.on C) ((input.snd.snd.fst.on C).pair ans) fun _ hs a ↦ ?_
      refine (a.fst.evaluateZ a.snd hs).share hs fun _ r val ↦ ?_
      exact (val.elementEq (a.fst.snd.snd.pull r)).integer (r.silent hs)
    exact ⟨_,Fast.sp (input.fst.on C) (ok.pair ans) (fun D a ↦
      a.fst.ite ((Run.yes D).both a.snd) ((Run.no D).both (Run.no D))),
      fun i ↦ (T i.1).merge (b i.1) (x i) (hx i) (best i)⟩
  · have no := Fast.sp input.fst input fun D _ ↦ Run.no D
    refine ⟨_,(no.pair no).on _,fun i ↦ .inl ⟨Set.eq_empty_of_forall_notMem
      (fun y hy ↦ i.2 ?_),rfl⟩⟩
    exact fun j ↦ ⟨_,(((T i.1).product (b i.1) y).mp hy).2 j⟩

private theorem encode {Y : Set (Fin n → ℤ)} {c : Fin n → ℤ} {v : Value}
    (h : MaxReply Y c v) :
    ∃ x, (Y.Nonempty → x ∈ Y ∧ ∀ y ∈ Y, c ⬝ᵥ y ≤ c ⬝ᵥ x) ∧
      v = .pair (.bit (decide Y.Nonempty)) (if Y.Nonempty then .integerVector x else .bit false) := by
  rcases h with ⟨rfl,rfl⟩|⟨x,hx,rfl,best⟩
  · exact ⟨0,by simp⟩
  have ne : Y.Nonempty := ⟨x,hx⟩
  exact ⟨x,fun _ ↦ ⟨hx,best⟩,by simp [ne]⟩

private theorem fill {n : Ω → ℕ} {x : ∀ i, Fin (n i) → ℤ}
    {C : Ω → Prop} [DecidablePred C] (N : SP E (fun i ↦ .idx (n i)))
    (arg : SP E (fun i ↦ .pair (.bit (decide (C i)))
      (if C i then .integerVector (x i) else .bit false))) :
    SP E (fun i ↦ .integerVector (if C i then x i else 0)) := by
  refine arg.fst.branch ?_ ?_
  · exact (arg.snd.pull (E.on_lift C)).congr fun i ↦ by simp [i.2]
  · exact ((N.pull (E.on_lift (fun i ↦ ¬ C i))).vec (x := fun _ _ ↦ .rat 0)
      (fun D _ _ ↦ Run.zeroQ D)).congr fun i ↦ by
        simp [i.2,Value.integerVector,Value.rats]

private theorem select {n m : Ω → ℕ} {x : ∀ i, Fin (m i) → Fin (n i) → ℤ}
    {c : ∀ i, Fin (n i) → ℤ} {C : ∀ i, Fin (m i) → Prop}
    [∀ i, DecidablePred (C i)] (hc : SP E (fun i ↦ .integerVector (c i)))
    (arg : SP E (fun i ↦ .vec (m i) fun j ↦ .pair (.bit (decide (C i j)))
      (if C i j then .integerVector (x i j) else .bit false)))
    (ex : ∀ i, ∃ j, C i j) :
    ∃ b : ∀ i, Fin (m i), SP E (fun i ↦ .idx (b i).val) ∧
      ∀ i, C i (b i) ∧ ∀ j, C i j → c i ⬝ᵥ x i j ≤ c i ⬝ᵥ x i (b i) := by
  let z := fun i j ↦ if C i j then x i j else 0
  let R := fun i b ↦ C i b ∧ ∀ j, C i j → c i ⬝ᵥ z i j ≤ c i ⬝ᵥ z i b
  have good (i) : ∃ b, R i b := by
    obtain ⟨j,hj⟩ := ex i
    obtain ⟨b,hb,max⟩ := exists_max_image (univ.filter (C i)) (fun l ↦ c i ⬝ᵥ z i l)
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact ⟨b,(mem_filter.mp hb).2,fun l hl ↦ max l (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩
  refine ⟨_,arg.len.selectIndex (R := R) good ?_,fun i ↦ ?_⟩
  · intro D r b
    have row := (arg.pull r).get (i := fun i ↦ i.2) b
    have s := fill (hc.len.pull r) row
    refine row.fst.conj ((arg.len.pull r).all
      (R := fun i j ↦ C i.1 j → c i.1 ⬝ᵥ z i.1 j ≤ c i.1 ⬝ᵥ z i.1 i.2) ?_)
    intro _ u j
    have other := (arg.pull (u.trans r)).get (i := fun i ↦ i.2) j
    have objective := hc.pull (u.trans r)
    have p := fill objective.len other
    refine other.fst.imp (((objective.dot p).leQ (objective.dot (s.pull u))).iff fun i ↦ ?_)
    rw [← Int.cast_le (R := ℚ)]
    simp [dotProduct,z]
  · obtain ⟨yes,ok⟩ := GroupSFM.Machine.pick_spec (good i)
    exact ⟨yes,fun j h ↦ by simpa [z,yes,h] using ok j h⟩

private theorem liftChoice {x : Ω → Value} {P : Ω → Value → Prop}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (hx : Fast E x)
    (body : ∀ D : Env Ω, SP D x → ∃ y, SP D y ∧ ∀ i, P i (y i)) : Solves E P := by
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,hx.fit.1,hx.fit.2⟩
  obtain ⟨y,h,ok⟩ := body D (Run.arg D)
  obtain ⟨p,a,exec,ht,hb⟩ := Seed.Integral.simulated (h.integer fun _ ↦ rfl)
  exact ⟨y,(unit.pair hx).comp (fun i ↦ .code (exec i))
    (fun i ↦ (Seed.Integral.noCalls (exec i)).1) ht hb,ok⟩

private theorem compare (input : Fast E (fun i ↦ (T i).src))
    {v : ∀ i, Fin (T i).B.labels.m → Value}
    (vec : Fast E (fun i ↦ .vec _ (v i)))
    (ok : ∀ i j, MaxReply ((T i).piece j) (T i).c (v i j))
    (ex : ∀ i, ∃ j, ((T i).piece j).Nonempty) :
    Solves E (fun i ↦ MaxReply (T i).Y (T i).c) := by
  choose x prop eq using fun i j ↦ encode (ok i j)
  have table := vec.congr fun i ↦ congrArg (Value.vec _) (funext (eq i))
  refine liftChoice input.fst (input.snd.snd.snd.snd.snd.pair table) fun D a ↦ ?_
  obtain ⟨b,hb,best⟩ := select a.fst a.snd ex
  refine ⟨_,a.snd.get (i := b) hb,fun i ↦ ?_⟩
  have yes := (best i).1
  obtain ⟨mem,high⟩ := prop i (b i) yes
  refine .inr ⟨_,mem.1,by simp [yes],fun y hy ↦ ?_⟩
  obtain ⟨j,hj⟩ := (T i).covers y hy
  have ne : ((T i).piece j).Nonempty := ⟨y,hj⟩
  exact ((prop i j ne).2 y hj).trans ((best i).2 j ne)

/-- Try one allocation per original label, evaluate the two local problems,
and take the best feasible combined point. -/
private theorem run (hg : 1 ≤ g) (hm : 1 ≤ M)
    (input : Fast E (fun i ↦ (T i).src)) :
    Solves E (fun i ↦ MaxReply (T i).Y (T i).c) := by
  have count := Fast.sp input.fst input.snd.snd.fst.fst fun _ a ↦ a.len
  let m := fun i ↦ (T i).B.labels.m
  obtain ⟨v,vec,ok⟩ := count.tab (P := fun i j ↦ MaxReply ((T i).piece j) (T i).c)
    fun _ pull num ↦ one (Ω := Steps m) (T := fun i ↦ T i.1) (b := fun i ↦ i.2)
      hg hm (pull input) num
  let C := fun i ↦ ∃ j, ((T i).piece j).Nonempty
  choose w eq using fun i j ↦ payload (ok i j)
  have table := vec.congr fun i ↦ congrArg (Value.vec _) (funext (eq i))
  have test : Fast E (fun i ↦ .bit (decide (C i))) :=
    Fast.sp input.fst table fun _ a ↦ a.len.any (R := fun i j ↦ ((T i).piece j).Nonempty)
      fun _ r j ↦ ((a.pull r).get (i := fun i ↦ i.2) j).fst
  refine Solves.branch test ?_ ?_
  · exact compare (T := T ∘ Subtype.val) (input.on C) (vec.on C)
      (fun i ↦ ok i.1) (fun i ↦ i.2)
  have no := Fast.sp input.fst input fun D _ ↦ Run.no D
  refine ⟨_,(no.pair no).on _,fun i ↦ .inl ⟨Set.eq_empty_of_forall_notMem fun y hy ↦ ?_,rfl⟩⟩
  obtain ⟨b,hb⟩ := (T i.1).covers y hy
  exact i.2 ⟨b,y,hb⟩

end Trial
open private StarCode.appendRow StarCode.rank_test from GroupOptimization.DeltaModularIP.Shared.StarCode.StarMachine

variable {Ω : Type 1} {E : Env Ω}

private theorem inRows {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} {y : ∀ i, Fin (n i) → ℚ}
    (data : SP E (fun i ↦ .mat (A i))) (test : SP E (fun i ↦ .rats (y i))) :
    SP E (fun i ↦ .bit (decide (y i ∈ Submodule.span ℚ (Set.range (A i).row)))) := by
  have last : SP E (fun i ↦ .vec 1 fun _ ↦ .rats (y i)) :=
    (Run.one E).vec fun _ l _ ↦ test.pull l
  have aug : SP E (fun i ↦ .mat (StarCode.appendRow (A i) (y i))) :=
    Run.concat (U := fun i ↦ Fin (n i) → ℚ) (encode := fun _ ↦ Value.rats)
      (x := fun i ↦ (A i).row) (y := fun i (_ : Fin 1) ↦ y i) data last
  exact (data.matrixRank.eq aug.matrixRank).iff fun i ↦ StarCode.rank_test (A i) (y i)

private theorem inSpace {n : Ω → ℕ} {U : ∀ i, TUBlocks (n i)} {b : Ω → Bool}
    {y : ∀ i, Fin (n i) → ℚ}
    (sys : SP E (fun i ↦ (U i).input)) (bit : SP E (fun i ↦ .bit (b i)))
    (vec : SP E (fun i ↦ .rats (y i))) :
    SP E (fun i ↦ .bit (decide (y i ∈ (U i).space (b i)))) := by
  let A := fun i ↦ stack (U i).M (U i).P
  have mat : SP E (fun i ↦ .mat (overQ (A i))) :=
    stackProgram sys.snd.fst sys.snd.snd.fst
  have same (i) : row (A i) = row ((U i).M.fromRows (U i).P) := by
    let S := U i
    let e : Fin (S.m + S.v) ≃ Fin S.m ⊕ Fin S.v := finSumFinEquiv.symm
    have eq : A i = (S.M.fromRows S.P).submatrix e id := by
      ext j k
      obtain ⟨j,rfl⟩ := e.symm.surjective j
      rw [submatrix_apply,Equiv.apply_symm_apply]
      cases j with
      | inl j => exact congrFun (Fin.append_left S.M S.P j) k
      | inr j => exact congrFun (Fin.append_right S.M S.P j) k
    rw [eq]
    exact congrArg (Submodule.span ℚ)
      (e.surjective.range_comp (overQ (S.M.fromRows S.P)).row)
  refine bit.holds.branchOn ?_ ?_
  · intro D r
    have lhs := (mat.pull r).mulVec (vec.pull r)
    have zeros : SP D (fun i ↦ .rats (0 : Fin ((U i.1).m + (U i.1).v) → ℚ)) :=
      lhs.len.vec fun _ _ _ ↦ Run.zeroQ _
    refine (lhs.vectorEq zeros).iff fun i ↦ ?_
    rw [i.2]
    change y i.1 ∈ kernel (A i.1) ↔ y i.1 ∈ kernel ((U i.1).M.fromRows (U i.1).P)
    have e : dual (row (A i.1)) = kernel (A i.1) := Cap.dual_rowSpace _
    rw [← e,same,minorBoundOfSystem_aux_dual]
  · intro D r
    refine (inRows (mat.pull r) (vec.pull r)).iff fun i ↦ ?_
    rw [Bool.eq_false_iff.mpr i.2]
    exact Iff.of_eq (congrArg (fun R ↦ y i.1 ∈ R) (same i.1))

private theorem member {n : Ω → ℕ} {S : ∀ i, Slices (n i)}
    {B : ∀ i, Box (n i)} {R : ∀ i, RationalSpace (Fin (n i))}
    {j : ∀ i, Fin (S i).count} {x : ∀ i, Fin (n i) → ℤ}
    (sum : ∀ i y, y ∈ R i ↔ ∀ k, restrict (S i) y k ∈
      ((S i).blocks.system k).space ((S i).blocks.useKernel k))
    (arg : Fast E (fun i ↦ start (.pair (S i).output (.pair (B i).labels.input
        (.pair (.idx (j i).val) (.integerVector (x i))))))) :
    Fast E (fun i ↦ .bit (decide (x i ∈ (S i).X (B i) (R i) (j i)))) := by
  refine Fast.isp arg.fst arg.snd fun D hs a ↦ ?_
  have labels := a.snd.fst
  have blocks := a.fst.snd.snd.fst.snd
  have vec := a.snd.snd.snd
  have v := (a.fst.snd.snd.snd.snd.get (i := j) a.snd.snd.fst).fst.fractionValues
  have y : SP D (fun i ↦ .rats (intVec ℚ (x i) - ((S i).v (j i)).val)) :=
    vec.len.vector fun _ r l ↦ ((vec.pull r).entry l).subQ ((v.pull r).entry l)
  have test : SP D (fun i ↦ .bit (decide (intVec ℚ (x i) - ((S i).v (j i)).val ∈ R i))) := by
    refine Run.iff (blocks.len.all (R := fun i k ↦
      restrict (S i) (intVec ℚ (x i) - ((S i).v (j i)).val) k ∈
        ((S i).blocks.system k).space ((S i).blocks.useKernel k)) ?_) fun i ↦ (sum i _).symm
    intro F r k
    have data := (blocks.pull r).get (i := fun i ↦ i.2) k
    exact inSpace data.snd.snd data.snd.fst (Trial.read data.fst (y.pull r))
  have lo := leCode a.fst.fst.fst vec
  have hi := leCode vec a.fst.fst.snd
  refine (labels.evaluateZ vec hs).share hs fun _ r val ↦ ?_
  have target := val.elementEq (labels.snd.snd.pull r)
  exact (((test.pull r).conj ((lo.pull r).conj ((hi.pull r).conj target))).iff
    (B := fun i ↦ x i ∈ (S i).X (B i) (R i) (j i)) (fun _ ↦ Iff.rfl)).integer (r.silent hs)

/-- A request is charged for reading the entire prepared output. Its length
in words was bounded once, by the time of the preparation. -/
private structure Query (g K M s : ℕ) where
  n : ℕ
  r : ℕ
  S : Slices n
  B : Box n
  R : RationalSpace (Fin n)
  i : Fin S.count
  q : Value
  order : B.labels.m ≤ g
  short : S.output.words ≤ (n+r+2)^s
  rank : S.k ≤ K
  inj : Function.Injective S.blocks.useKernel
  sys : ∀ j, (S.blocks.system j).System
  sum : ∀ y, y ∈ R ↔ ∀ j, restrict S y j ∈ (S.blocks.system j).space (S.blocks.useKernel j)
  ht : overQ S.F *ᵥ (S.v i).val = intVec ℚ (S.t i)
  data : leastModulusPricingForBoxProblem_aux_equations S R i K
  cap : ∀ j c, q = .pair (.bit true) (.pair (.idx j) c) → j ≤ M
  ok : ∃ opt reply, PricingRequest (S.X B R i) S.F (S.t i) opt q reply

namespace Query

variable {g K M s : ℕ} (J : Query g K M s)

private def src := start (.pair J.S.output (.pair J.B.labels.input (.pair (.idx J.i.val) J.q)))

private def N := J.n + J.r

private def answer (y : Value) :=
  ∃ opt, PricingRequest (J.S.X J.B J.R J.i) J.S.F (J.S.t J.i) opt J.q y

private def Obj (v : Value) :=
  ∃ m c, v = .pair (.idx m) (.integerVector (n := J.n) c) ∧ 1 ≤ m ∧ m ≤ M ∧
    J.q = .pair (.bit true) v

private def Mem (v : Value) :=
  ∃ x : Fin J.n → ℤ, v = .integerVector x ∧ J.q = .pair (.bit false) v

private theorem shape :
    (∃ v, J.q = .pair (.bit true) v ∧ J.Obj v) ∨
      ∃ v, J.q = .pair (.bit false) v ∧ J.Mem v := by
  obtain ⟨opt,reply,ok⟩ := J.ok
  cases opt
  · obtain ⟨x,eq,_⟩ := ok
    exact .inr ⟨_,eq,x,rfl,eq⟩
  obtain ⟨m,c,pos,eq,_⟩ := ok
  exact .inl ⟨_,eq,m,c,rfl,pos,J.cap _ _ eq,eq⟩

private def trial (m : ℕ) (c : Fin J.n → ℤ) (pos : 1 ≤ m) (cap : m ≤ M) : Trial g K M :=
  ⟨J.n,J.S,J.i,J.B,J.R,m,c,J.order,J.rank,pos,cap,J.inj,J.sys,J.sum,J.ht,J.data⟩

private theorem solve (hg : 1 ≤ g) (hm : 1 ≤ M)
    {E : Env (Query g K M s)} (input : Fast E src) : Solves E answer := by
  have seed := input.fst
  have out := input.snd.fst
  have label := input.snd.snd.fst
  have idx := input.snd.snd.snd.fst
  have q := input.snd.snd.snd.snd
  refine tagged (A := Obj) (B := Mem) q shape ?_ ?_
  · intro C v hv h
    choose m c eq pos bound same using h
    let T := fun i : Subtype C ↦ i.1.trial (m i) (c i) (pos i) (bound i)
    have arg : Fast (E.on C) (fun i ↦ (T i).src) := (seed.on C).pair
      ((out.on C).pair ((label.on C).pair ((idx.on C).pair (hv.congr eq))))
    obtain ⟨y,hy,ok⟩ := Trial.run hg hm arg
    exact ⟨y,hy,fun i ↦ ⟨true,m i,c i,pos i,(same i).trans
      (congrArg (Value.pair (.bit true)) (eq i)),ok i⟩⟩
  · intro C v hv h
    choose x eq same using h
    have arg := (seed.on C).pair
      ((out.on C).pair ((label.on C).pair ((idx.on C).pair (hv.congr eq))))
    have test := member (Ω := Subtype C) (S := fun i ↦ i.1.S) (B := fun i ↦ i.1.B)
      (R := fun i ↦ i.1.R) (j := fun i ↦ i.1.i) (fun i ↦ i.1.sum) arg
    exact ⟨_,test,fun i ↦ ⟨false,x i,(same i).trans
      (congrArg (Value.pair (.bit false)) (eq i)),rfl⟩⟩

private theorem words : Time (@N g K M s) (fun i ↦ i.src.words) := by
  let size := @N g K M s
  have hn : Time size (fun i ↦ i.n) := Small.base.mono fun i ↦ Nat.le_add_right _ _
  have hg : Time size (fun i ↦ i.B.labels.m) := (Small.const g).mono fun i ↦ i.order
  have labels : Time size (fun i ↦ i.B.labels.input.words) := by
    refine WordCost.pair (WordCost.vec hg (WordCost.vec (hg.pull Sigma.fst) ?_))
      (WordCost.pair (WordCost.vec hn ?_) ?_)
    · exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
    · exact WordCost.index (hg.pull Sigma.fst)
    · exact WordCost.index hg
  have out : Time size (fun i ↦ i.S.output.words) :=
    ((Small.base.add (.const 2)).pow s).mono fun i ↦ i.short
  have idx : Time size (fun i ↦ (Value.idx i.i.val).words) := by
    refine out.mono fun i ↦ ?_
    have hi := i.i.isLt
    simp only [Slices.output,Value.words]
    omega
  have request : Time size (fun i ↦ i.q.words) := by
    refine (((hn.add hn).add (.const M)).add (.const 9)).mono fun i ↦ ?_
    rcases i.shape with ⟨_,_,m,c,rfl,_,le,h⟩|⟨_,_,x,rfl,h⟩
    · rw [h]
      simp [Value.words,Value.integerVector,Value.rats]
      omega
    rw [h]
    simp [Value.words,Value.integerVector,Value.rats]
    omega
  exact WordCost.pair (.const 4) (WordCost.pair out (WordCost.pair labels
    (WordCost.pair idx request)))

theorem service (s g K M : ℕ) (hg : 1 ≤ g) (hm : 1 ≤ M) :
    ∃ (d e : ℕ) (p : Program),
    ∀ {n r : ℕ} (A : Presentation n r) (S : Slices n) (B : Box n) (L R : RationalSpace (Fin n))
      (i : Fin S.count), B.labels.m ≤ g → S.output.words ≤ (n+r+2)^s →
      Translates S B L R K → leastModulusPricingForBoxProblem_aux_equations S R i K →
      Service A S B R i p M d e := by
  let E := make (@N g K M s) src words
  have input : Fast E src := Fast.arg E rfl
  obtain ⟨y,⟨p,a,exec,calls,time,e,bits⟩,ok⟩ := solve hg hm input
  have pack : Time (@N g K M s) (fun i ↦ (i.S.argumentCost i.B i.i i.q).time) := by
    have w := (words (g := g) (K := K) (M := M) (s := s))
    have pair := (((w.add w).add (.const 2)).pow 2)
    have two := (pair.add pair).add (.const 1)
    refine ((two.add two).add (.const 1)).mono fun j ↦ ?_
    simp only [Slices.argumentCost, Cost.join, Cost.formPair, src, start, Value.words]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.pow_le_pow_left ?_ 2) (Nat.pow_le_pow_left ?_ 2)) le_rfl)
      (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left ?_ 2)
        (Nat.pow_le_pow_left ?_ 2)) le_rfl)) le_rfl <;> omega
  obtain ⟨d,ht⟩ := Time.bound ((pack.add time).add (.const 1))
  refine ⟨d,e+1,p,?_⟩
  intro n r A S B L R i order short tr eq q cap good
  let j : Query g K M s := ⟨n,r,S,B,R,i,q,order,short,tr.rank,tr.inj,tr.sys,tr.sum,
    tr.target i,eq,cap,good⟩
  refine ⟨a j,y j,exec j,calls j,ht j,max_le ?_ ?_,ok j⟩
  · have packWidth : (S.argumentCost B i q).bits ≤ j.src.width := by
      simp only [Slices.argumentCost, Cost.join, Cost.formPair, src, start, Value.width, j]
      omega
    exact packWidth.trans ((show j.src.width ≤ j.N + j.src.width + 2 by omega).trans
      (Nat.le_self_pow (by omega : e + 1 ≠ 0) _))
  · exact (bits j j.src.width le_rfl).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ e))

end Query
end Split
end leastModulusPricingForBoxProblem_aux_estimates
end leastModulusPricingForBoxProblem_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end
