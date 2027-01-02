import Challenges.GroupConstrainedIP.GainGraphs
import GroupOptimization.DeltaModularIP.Shared.Flow.Cone
import GroupOptimization.DeltaModularIP.Shared.Replication.Read
import GroupOptimization.GroupConstrainedIP.ConfiningPackingGains
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables
import GroupOptimization.GroupConstrainedIP.Lemmas.PackingsAndVertexLengths
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-! # Disjoint sums of equation spaces on complementary column sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open Gain

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N))

def Separable : Prop := ∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 →
  realMatrix T *ᵥ (fun i ↦ if i ∈ B then x i else 0) = 0

def Parallel (P Q : Family) : Family := fun N X ↦
  ∃ h : ℕ, ∃ T : Matrix (Fin h) (Fin N) ℤ, Cap.rowSpace T = X ∧
    ∃ B : Finset (Fin N), Separable T B ∧ Fits P (restrictCols B T) ∧
      Fits Q (restrictCols (univ \ B) T)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Pulling a separating set back along any map of columns

To test a real kernel vector in the old coordinates, sum its entries
over each fiber. Keeping just the preimage of a block commutes with
these sums. No injectivity or surjectivity is required.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Gain

variable {N n h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}

private theorem read_mul (T : Matrix (Fin h) (Fin N) ℤ) (π : Fin n → Fin N)
    (x : Fin n → ℝ) :
    realMatrix (T.submatrix id π) *ᵥ x =
      realMatrix T *ᵥ (fun j ↦ ∑ i ∈ univ.filter (fun i ↦ π i = j), x i) := by
  funext r
  simp only [realMatrix, mulVec, dotProduct, Matrix.map_apply, submatrix_apply, id_eq]
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

theorem Separable.read (sep : Separable T B) (π : Fin n → Fin N) :
    Separable (T.submatrix id π) (univ.filter fun i ↦ π i ∈ B) := by
  intro x hx
  rw [read_mul] at hx ⊢
  refine Eq.trans (congrArg (realMatrix T *ᵥ ·) ?_) (sep _ hx)
  funext j
  by_cases hj : j ∈ B
  · rw [ite_eq_left hj]
    exact sum_congr rfl fun i hi ↦ by simp [(mem_filter.mp hi).2, hj]
  rw [ite_eq_right hj]
  exact sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2, hj]

theorem Separable.sign (sep : Separable T B) (s : Fin N → ℤ) :
    Separable (signedCols T s) B := by
  have mul (x : Fin N → ℝ) :
      realMatrix (signedCols T s) *ᵥ x = realMatrix T *ᵥ (realGain s * x) := by
    ext r
    simp [realMatrix, signedCols, realGain, mulVec, dotProduct, mul_assoc]
  intro x hx
  rw [mul] at hx ⊢
  refine Eq.trans (congrArg (realMatrix T *ᵥ ·) ?_) (sep _ hx)
  funext i
  by_cases hi : i ∈ B <;> simp [hi]

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Arbitrary gain rank with a private TU core, signed flows and signed potentials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open Gain

/-- All regular summands can be put into a private block without any
active sites. Both the private presentation and the center can have
redundant rows and empty index sets. -/
def WingFamily (s : ℕ) : Family := fun N X ↦
  ∃ (h r : ℕ) (I : Type) (_ : Fintype I) (M : Matrix (Fin h) (Fin N) ℤ)
    (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s ∧ X = Cap.rowSpace M ⊔ Cap.rowSpace P

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Column operations on a joint equation space

The two sets of equations need not be independent. Both signing
and copying act by a common linear map on the rational rows.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Matrix Cap Gain

variable {N n h k r : ℕ} {T : Matrix (Fin k) (Fin N) ℤ}
  {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}

theorem read_joint (eq : rowSpace T = rowSpace M ⊔ rowSpace P) (π : Fin n → Fin N) :
    rowSpace (T.submatrix id π) = rowSpace (M.submatrix id π) ⊔ rowSpace (P.submatrix id π) := by
  have read {l : ℕ} (U : Matrix (Fin l) (Fin N) ℤ) :
      rowSpace (U.submatrix id π) = Replication.copies (rowSpace U) π :=
    Replication.span_read _ _
  rw [read, read, read, eq]
  exact Submodule.map_sup _ _ _

theorem sign_joint (eq : rowSpace T = rowSpace M ⊔ rowSpace P) (σ : Fin N → ℤ) :
    rowSpace (signedCols T σ) = rowSpace (signedCols M σ) ⊔ rowSpace (signedCols P σ) := by
  let f : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := fun x i ↦ x i * σ i
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [mul_assoc] }
  have sign {l : ℕ} (U : Matrix (Fin l) (Fin N) ℤ) :
      rowSpace (signedCols U σ) = (rowSpace U).map f := by
    rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
    refine congrArg (Submodule.span ℚ) (congrArg Set.range ?_)
    funext i j
    exact Int.cast_mul _ _
  rw [sign, sign, sign, eq, Submodule.map_sup]

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Alternating pairing sums and boundary tests for a skew form -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {K V A : Type} [Field K]

/-- Signed deletion of one position, with the given weight. -/
def contract (f : V → K) (F : List V → K) : List V → K
  | [] => 0
  | x :: L => f x * F L - contract f (fun M ↦ F (x :: M)) L

/-- Expand at most n pairs, using the first remaining position at each step. -/
def expand (B : V → V → K) : ℕ → List V → K
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _+1, [] => 1
  | n+1, x :: L => contract (B x) (expand B n) L

def pf (B : V → V → K) (L : List V) := expand B L.length L

def Skew (B : V → V → K) := ∀ x y, B x y = -B y x

def Orthogonal (B : V → V → K) (L M : List V) :=
  ∀ x ∈ L, ∀ y ∈ M, B x y = 0

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Balanced tests of alternating response forms -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {K V J : Type} [Field K]

def Test (side : V → Bool) (L : List V) :=
  (L.filter side).length = (L.filter (fun x ↦ !(side x))).length

def Free (B : J → V → V → K) (L : List V) (x : V) :=
  ∀ i, ∀ y ∈ L, B i y x = 0

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Character filtering of an alternating pairing expansion -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {K V J G : Type} [Field K] [AddCommGroup G]

inductive Paired (r : V → V → G → Prop) : List V → G → Prop
  | nil : Paired r [] 0
  | pair {x y L M a b} : r x y a → Paired r (L ++ M) b →
      Paired r (x :: (L ++ y :: M)) (a+b)

structure Evaluation [Fintype J] (χ : J → G → K) (B : J → V → V → K)
    (r : V → V → G → Prop) : Prop where
  entry : ∀ x y (w : J → K), ∑ j, w j * B j x y ≠ 0 →
    ∃ g : G, r x y g ∧ ∑ j, w j * χ j g ≠ 0
  mul : ∀ j x y, χ j (x+y) = χ j x * χ j y
  one : ∀ j, χ j 0 = 1

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Laplace expansion for lists, including singular matrices -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {V K : Type} [Field K] {B : V → V → K} {n m : ℕ}

theorem contract_congr (f : V → K) {F G : List V → K} (L : List V)
    (eq : ∀ M : List V, M.length < L.length → M ⊆ L → F M = G M) :
    contract f F L = contract f G L := by
  induction L generalizing F G with
  | nil => rfl
  | cons x L ih =>
    rw [contract,contract,eq L (by simp) (List.subset_cons_self _ _)]
    exact congrArg (_ - ·) (ih fun M lt sub ↦
      eq _ (by simpa using lt) (List.cons_subset_cons _ sub))

theorem contract_right (f : V → K) (F G : List V → K) (c : K) (L : List V) :
    contract f (fun T ↦ c * F T - G T) L =
      c * contract f F L - contract f G L := by
  induction L generalizing F G with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [ih (fun T ↦ F (x :: T)) (fun T ↦ G (x :: T))]
    ring

theorem contract_left (f g : V → K) (F : List V → K) (c : K) (L : List V) :
    contract (fun x ↦ f x + c * g x) F L =
      contract f F L + c * contract g F L := by
  induction L generalizing F with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [ih]
    ring

theorem anticommute (f g : V → K) (F : List V → K) (L : List V) :
    contract f (contract g F) L + contract g (contract f F) L = 0 := by
  induction L generalizing F with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [contract_right,contract_right]
    linear_combination ih (fun M ↦ F (x :: M))

theorem stable {L : List V} (hn : L.length ≤ n) (hm : L.length ≤ m) :
    expand B n L = expand B m L := by
  induction n generalizing L m with
  | zero =>
    cases L <;> cases m <;> simp_all [expand]
  | succ n ih =>
    cases m with
    | zero => cases L <;> simp_all [expand]
    | succ m =>
      cases L with
      | nil => rfl
      | cons x L =>
        rw [expand,expand]
        apply contract_congr
        intro M lt _
        simp only [List.length_cons] at hn hm
        exact ih (by omega) (by omega)

@[simp] theorem pf_nil (B : V → V → K) : pf B [] = 1 := rfl

theorem pf_cons (B : V → V → K) (x : V) (L : List V) :
    pf B (x :: L) = contract (B x) (pf B) L := by
  rw [pf,List.length_cons,expand]
  exact contract_congr _ _ fun M lt _ ↦ stable lt.le le_rfl

theorem contract_zero (f : V → K) (F : List V → K) (L : List V)
    (zero : ∀ x ∈ L, f x = 0) : contract f F L = 0 := by
  induction L generalizing F with
  | nil => rfl
  | cons x L ih =>
    rw [contract,zero x (by simp),ih _ (fun y hy ↦ zero y (List.mem_cons_of_mem _ hy))]
    ring

private theorem factor (f : V → K) (F G : List V → K) (L M : List V) (c : K)
    (zero : ∀ x ∈ M, f x = 0)
    (eq : ∀ T : List V, T.length ≤ L.length → T ⊆ L → F (T ++ M) = G T * c) :
    contract f F (L ++ M) = contract f G L * c := by
  induction L generalizing F G with
  | nil => simp [contract_zero f F M zero,contract]
  | cons x L ih =>
    rw [List.cons_append,contract,contract,eq L (by simp) (List.subset_cons_self _ _)]
    rw [ih (fun T ↦ F (x :: T)) (fun T ↦ G (x :: T))
      (fun T le sub ↦ eq (x :: T) (by simpa using le) (List.cons_subset_cons _ sub))]
    ring

theorem wickProduct :
    ∀ {K V : Type} [Field K] (B : V → V → K) (L M : List V),
      Orthogonal B L M → pf B (L ++ M) = pf B L * pf B M := by
  intro K V _ B L M orth
  induction L using (measure List.length).wf.induction with
  | h L ih =>
    cases L with
    | nil => simp
    | cons x L =>
      rw [List.cons_append,pf_cons,pf_cons B x L]
      refine factor _ _ _ _ _ _ (orth x (by simp)) ?_
      intro T le sub
      exact ih T (show T.length < (x :: L).length by simpa using le)
        (fun y hy ↦ orth y (List.mem_cons_of_mem _ (sub hy)))

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Alternation and elementary changes of the test list -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {V K : Type} [Field K] {B : V → V → K}

private def Alternates (F : List V → K) : Prop :=
  ∀ (L : List V) (x y : V) (M : List V), F (L ++ x :: y :: M) = -F (L ++ y :: x :: M)

private theorem contract_neg (f : V → K) (F : List V → K) (L : List V) :
    contract f (fun T ↦ -F T) L = -contract f F L := by
  induction L generalizing F with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [ih (fun T ↦ F (x :: T))]
    ring

private theorem contracted (f : V → K) {F : List V → K} (alt : Alternates F) :
    Alternates (contract f F) := by
  intro L x y M
  induction L generalizing F with
  | nil =>
    have eq : (fun T ↦ F (x :: y :: T)) = (fun T ↦ -F (y :: x :: T)) :=
      funext fun T ↦ alt [] x y T
    simp only [List.nil_append,contract]
    rw [eq,contract_neg]
    ring
  | cons a L ih =>
    have next : Alternates (fun T ↦ F (a :: T)) := fun R ↦ alt (a :: R)
    simp only [List.cons_append,contract]
    rw [ih next,alt L x y M]
    ring

private theorem expand_swap (sk : Skew B) (n : ℕ) : Alternates (expand B n) := by
  induction n with
  | zero =>
    intro L x y M
    cases L <;> simp [expand]
  | succ n ih =>
    intro L x y M
    cases L with
    | cons a L => exact contracted (B a) ih L x y M
    | nil =>
      have pair : ∀ (u : V), (fun T ↦ expand B n (u :: T)) =
          (if n = 0 then fun _ ↦ 0 else contract (B u) (expand B (n-1))) := by
        intro u
        cases n <;> simp [expand]
      simp only [List.nil_append,expand,contract]
      rw [sk x y,pair y,pair x]
      split
      · have zero (f : V → K) : contract f (fun _ ↦ 0) M = 0 := by
          induction M with
          | nil => rfl
          | cons a M ih => rw [contract,ih]; ring
        rw [zero,zero]
        ring
      linear_combination -anticommute (B x) (B y) (expand B (n-1)) M

theorem swap (sk : Skew B) (L : List V) (x y : V) (M : List V) :
    pf B (L ++ x :: y :: M) = -pf B (L ++ y :: x :: M) := by
  unfold pf
  rw [expand_swap sk _ L x y M]
  simp

theorem shift (sk : Skew B) (x : V) (L M : List V) :
    pf B (L ++ x :: M) = (-1 : K)^L.length * pf B (x :: (L ++ M)) := by
  have go (N : List V) (x : V) (L M : List V) :
        pf B (N ++ L ++ x :: M) = (-1 : K)^L.length * pf B (N ++ x :: (L ++ M)) := by
    induction L generalizing N with
    | nil => simp
    | cons z L ih =>
      rw [show N ++ z :: L = (N ++ [z]) ++ L by simp,ih]
      simp only [List.append_assoc,List.singleton_append]
      rw [swap sk N z x _]
      simp [pow_succ]
  exact go [] _ L _

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Elimination along arbitrary Lagrange multipliers using the pairing expansion -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {V K : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K}

private abbrev form (B : V →ₗ[K] V →ₗ[K] K) := fun x y ↦ B x y

theorem repeat_zero (sk : Skew (form B)) (x : V) (L : List V) (hx : x ∈ L) :
    pf (form B) (x :: L) = 0 := by
  obtain ⟨M,N,rfl⟩ := List.append_of_mem hx
  have adj := swap sk M x x N
  have eq : pf (form B) (M ++ x :: x :: N) = 0 :=
    (mul_eq_zero.mp (show (2 : K) * pf (form B) (M ++ x :: x :: N) = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp adj)).resolve_left two_ne_zero
  rw [shift sk x M (x :: N)] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

omit [CharZero K] in
theorem linear (B : V →ₗ[K] V →ₗ[K] K) (x y : V) (c : K) (L : List V) :
    pf (form B) ((x+c • y) :: L) =
    pf (form B) (x :: L) + c * pf (form B) (y :: L) := by
  rw [pf_cons,pf_cons _ x,pf_cons _ y,← contract_left]
  congr 1
  funext v
  simp [form]

theorem kill_span (sk : Skew (form B)) {x : V} (L : List V)
    (mem : x ∈ Submodule.span K {y | y ∈ L}) : pf (form B) (x :: L) = 0 := by
  induction mem using Submodule.span_induction with
  | mem x hx => exact repeat_zero sk x L hx
  | zero =>
    rw [pf_cons]
    exact contract_zero _ _ _ fun y _ ↦ by simp [form]
  | add x y _ _ hx hy => simpa [hx,hy] using linear B x y 1 L
  | smul c x _ hx =>
    have zero : pf (form B) (0 :: L) = 0 := by
      rw [pf_cons]
      exact contract_zero _ _ _ fun y _ ↦ by simp [form]
    simpa [hx,zero] using linear B 0 x c L

theorem subtract_span (sk : Skew (form B)) (x y : V) (L M : List V)
    (mem : x - y ∈ Submodule.span K {z | z ∈ M}) :
    pf (form B) (L ++ x :: M) = pf (form B) (L ++ y :: M) := by
  have mem' : x - y ∈ Submodule.span K {z | z ∈ L ++ M} :=
    Submodule.span_mono (fun _ h ↦ List.mem_append_right _ h) mem
  have eq : pf (form B) (x :: (L ++ M)) = pf (form B) (y :: (L ++ M)) := by
    simpa [kill_span sk _ mem'] using linear B y (x-y) 1 (L ++ M)
  rw [shift sk,shift sk y,eq]

theorem wickSchur :
    ∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      (B : V →ₗ[K] V →ₗ[K] K), Skew (fun x y ↦ B x y) →
      ∀ (L : List V) (M : List (V × V)),
        (∀ p ∈ M, p.1 - p.2 ∈ Submodule.span K {x | x ∈ L}) →
        Orthogonal (fun x y ↦ B x y) (M.map Prod.snd) L →
        pf (fun x y ↦ B x y) (M.map Prod.fst ++ L) =
          pf (fun x y ↦ B x y) (M.map Prod.snd) * pf (fun x y ↦ B x y) L := by
  intro K V _ _ _ _ B sk L M sub orth
  rw [← wickProduct _ _ _ orth]
  have replace (U : List V) (M : List (V × V))
      (h : ∀ p ∈ M, p.1 - p.2 ∈ Submodule.span K {x | x ∈ L}) :
      pf (form B) (U ++ (M.map Prod.fst ++ L)) = pf (form B) (U ++ (M.map Prod.snd ++ L)) := by
    induction M generalizing U with
    | nil => rfl
    | cons p M ih =>
      simp only [List.map_cons,List.cons_append]
      rw [subtract_span sk p.1 p.2 U _ (Submodule.span_mono
        (fun _ hz ↦ List.mem_append_right _ hz) (h p (by simp)))]
      simpa using ih (U ++ [p.2]) (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
  exact replace [] M sub

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Eliminating one character by each orthogonal test -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

open Finset
open scoped Classical

variable {K V J : Type} [Field K] {side : V → Bool} {B : J → V → V → K}

private theorem Test.append {L M : List V} (l : Test side L) (m : Test side M) :
    Test side (L ++ M) := by
  unfold Test at *
  simp only [List.filter_append,List.length_append,l,m]

theorem eliminate (e : J) (S : Finset J) (w : J → K) (L : List V)
    (he : e ∉ S) (nz : w e ≠ 0)
    (eq : ∀ M, Test side M → M.length ≤ 4*S.card → (∀ x ∈ M, Free B L x) →
      ∑ j ∈ insert e S, w j * pf (B j) M = 0) :
    ∃ i ∈ S, ∃ U : List V, U.length ≤ L.length + 4*S.card ∧
      ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free B U x) →
        pf (B e) M = pf (B i) M := by
  induction S using Finset.induction_on generalizing L w with
  | empty =>
    have zero := eq [] rfl (by simp) (by simp)
    simp [nz] at zero
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at eq ⊢
    have small : e ∉ S := fun h ↦ he (mem_insert_of_mem h)
    by_cases same : ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free B L x) →
        pf (B e) M = pf (B i) M
    · exact ⟨i,mem_insert_self ..,L,by omega,same⟩
    push Not at same
    obtain ⟨A,test,short,free,diff⟩ := same
    let w' := fun j ↦ w j * (pf (B j) A - pf (B i) A)
    have nz' : w' e ≠ 0 := mul_ne_zero nz (sub_ne_zero.mpr diff)
    have next (M) (ok : Test side M) (len : M.length ≤ 4*S.card)
        (safe : ∀ x ∈ M, Free B (L ++ A) x) :
        ∑ j ∈ insert e S, w' j * pf (B j) M = 0 := by
      have clean : ∀ x ∈ M, Free B L x := fun x hx j y hy ↦
        safe x hx j y (List.mem_append_left _ hy)
      have zero := eq (A ++ M) (test.append ok) (by rw [List.length_append]; omega)
        (fun x h ↦ (List.mem_append.mp h).elim (free x) (clean x))
      have zero' := eq M ok (by omega) clean
      have prod (j) := wickProduct (B j) A M (fun y hy x hx ↦
        safe x hx j y (List.mem_append_right _ hy))
      have lt : i ∉ insert e S := by
        exact fun h ↦ (mem_insert.mp h).elim (fun h ↦ he (h ▸ mem_insert_self ..)) hi
      have extend : ∑ j ∈ insert e (insert i S), w' j * pf (B j) M =
          ∑ j ∈ insert e S, w' j * pf (B j) M := by
        rw [insert_comm,sum_insert lt]
        simp [w']
      rw [← extend]
      calc
        _ = ∑ j ∈ insert e (insert i S), (w j * pf (B j) (A ++ M) -
              pf (B i) A * (w j * pf (B j) M)) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [prod]
          unfold w'
          ring
        _ = 0 := by rw [sum_sub_distrib,← mul_sum,zero,zero',mul_zero,sub_zero]
    obtain ⟨j,hj,U,bound,dist⟩ := ih w' (L ++ A) small nz' next
    rw [List.length_append] at bound
    exact ⟨j,mem_insert_of_mem hj,U,by omega,dist⟩

/-- A character relation gives one nontrivial index indistinguishable
from the distinguished index by all balanced free pairs and quadruples. -/
theorem wickTest :
    ∀ {K V J : Type} [Field K] [Fintype J] (side : V → Bool) (B : J → V → V → K)
      (w : J → K) (e : J), w e ≠ 0 →
      (∀ L, Test side L → L.length ≤ 4*(Fintype.card J - 1) → ∑ i, w i * pf (B i) L = 0) →
      ∃ (i : J) (L : List V), i ≠ e ∧ L.length ≤ 4*(Fintype.card J - 1) ∧
        ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free B L x) →
          pf (B e) M = pf (B i) M := by
  intro K V J _ _ side B w e nz eq
  have card := card_erase_of_mem (mem_univ e)
  rw [card_univ] at card
  obtain ⟨i,hi,L,small,out⟩ := eliminate (side := side) (B := B) e (univ.erase e) w []
    (notMem_erase _ _) nz (fun M h k _ ↦ by
      rw [insert_erase (mem_univ _)]
      exact eq M h (card ▸ k))
  exact ⟨i,L,(mem_erase.mp hi).1,by simpa [card] using small,out⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Transport and polynomial specialization of pairing sums -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {U V K F : Type} [Field K] [Field F]

theorem pf_rel (R : K → F → Prop) (one : R 1 1) (zero : R 0 0)
    (mul : ∀ {a b c d}, R a b → R c d → R (a*c) (b*d))
    (sub : ∀ {a b c d}, R a b → R c d → R (a-c) (b-d))
    (f : U → V) (A : U → U → K) (B : V → V → F)
    (ent : ∀ x y, R (A x y) (B (f x) (f y))) (L : List U) :
    R (pf A L) (pf B (L.map f)) := by
  suffices h : ∀ (n : ℕ) (L : List U), R (expand A n L) (expand B n (L.map f)) by
    simpa only [pf,List.length_map] using h L.length L
  intro n
  induction n with
  | zero => intro L; cases L; exact one; exact zero
  | succ n ih =>
    have contract_rel (x : U) (T : List U) (P : List U → K) (Q : List V → F)
        (rel : ∀ M, R (P M) (Q (M.map f))) :
        R (contract (A x) P T) (contract (B (f x)) Q (T.map f)) := by
      induction T generalizing P Q with
      | nil => exact zero
      | cons y T rec =>
        exact sub (mul (ent x y) (rel T))
          (rec (fun M ↦ P (y :: M)) (fun M ↦ Q (f y :: M)) (fun M ↦ rel (y :: M)))
    intro L
    cases L with
    | nil => exact one
    | cons x L => exact contract_rel x L _ _ ih

theorem pf_map (f : U → V) (B : V → V → K) (L : List U) :
    pf B (L.map f) = pf (fun x y ↦ B (f x) (f y)) L :=
  (pf_rel Eq rfl rfl (fun e g ↦ congrArg₂ _ e g) (fun e g ↦ congrArg₂ _ e g)
    f (fun x y ↦ B (f x) (f y)) B (fun _ _ ↦ rfl) L).symm

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Extracting a pairing from a nonzero character sum -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

open Finset

variable {K V J : Type} [Field K] [Fintype J]

private theorem pick (w : J → K) (f : J → V → K) (F : J → List V → K) (L : List V)
    (nz : ∑ j, w j * contract (f j) (F j) L ≠ 0) :
    ∃ U y M, L = U ++ y :: M ∧ ∑ j, w j * (f j y * F j (U ++ M)) ≠ 0 := by
  induction L generalizing F with
  | nil => simp [contract] at nz
  | cons y L ih =>
    simp only [contract,mul_sub,sum_sub_distrib] at nz
    by_cases selected : ∑ j, w j * (f j y * F j L) ≠ 0
    · exact ⟨[],y,L,rfl,selected⟩
    obtain ⟨U,z,M,rfl,hit⟩ := ih (fun j T ↦ F j (y :: T)) (by
      intro bad
      exact nz (by rw [bad,sub_zero]; exact not_ne_iff.mp selected))
    exact ⟨y :: U,z,M,rfl,hit⟩

theorem filtered {G : Type} [AddCommGroup G] {χ : J → G → K}
    {B : J → V → V → K} {r : V → V → G → Prop} (data : Evaluation χ B r)
    (L : List V) (w : J → K)
    (nz : ∑ j, w j * pf (B j) L ≠ 0) :
    ∃ g, Paired r L g ∧ ∑ j, w j * χ j g ≠ 0 := by
  induction L using (measure List.length).wf.induction generalizing w with
  | h L ih =>
    cases L with
    | nil =>
      simp only [pf_nil,mul_one] at nz
      exact ⟨0,Paired.nil,by simpa only [data.one,mul_one]⟩
    | cons x L =>
      simp only [pf_cons] at nz
      obtain ⟨U,y,M,rfl,hit⟩ := pick w (fun j ↦ B j x)
        (fun j ↦ pf (B j)) L nz
      have test : ∑ j, (w j * pf (B j) (U ++ M)) * B j x y ≠ 0 := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hit
      obtain ⟨g,edge,entry⟩ := data.entry x y _ test
      have next : ∑ j, (w j * χ j g) * pf (B j) (U ++ M) ≠ 0 := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using entry
      have smaller : (measure List.length).rel (U ++ M) (x :: (U ++ y :: M)) := by
        change (U ++ M).length < (x :: (U ++ y :: M)).length
        simp
      obtain ⟨z,hz,nonzero⟩ := ih _ smaller _ next
      refine ⟨_,Paired.pair edge hz,?_⟩
      simpa only [data.mul,mul_assoc] using nonzero

theorem filterGain :
    ∀ {K V J G : Type} [Field K] [Fintype J] [AddCommGroup G]
      (χ : J → G → K) (B : J → V → V → K) (r : V → V → G → Prop),
      Evaluation χ B r → (∀ g, g ≠ 0 → ∑ j, χ j g = 0) →
      ∀ (L : List V) (a : G), ¬Paired r L a → ∑ j, χ j (-a) * pf (B j) L = 0 := by
  intro K V J G _ _ _ χ B r data zero L a missing
  by_contra bad
  obtain ⟨g,pair,nz⟩ := filtered data L (fun j ↦ χ j (-a)) bad
  simp_rw [← data.mul] at nz
  exact nz (zero _ (fun eq ↦ missing ((neg_add_eq_zero.mp eq).symm ▸ pair)))

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Character collisions on a subgroup of visible gains -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

open Finset
open scoped Classical

variable {K G U V J : Type} [Field K] [AddCommGroup G] [Fintype J]

private theorem entry_eq {χ : J → G → K} {B : J → U → U → K}
    {r : U → U → G → Prop} (data : Evaluation χ B r) (L : List U) (i e : J)
    (eq : ∀ g, Paired r L g → χ i g = χ e g) :
    pf (B i) L = pf (B e) L := by
  let w := fun j ↦ (if i = j then (1 : K) else 0) - (if e = j then 1 else 0)
  have lin (f : J → K) : ∑ j, w j * f j = f i - f e := by
    simp [w,sub_mul,sum_sub_distrib,ite_mul]
  by_contra bad
  obtain ⟨g,pair,nz⟩ := filtered data L w (by
    rw [lin (fun j ↦ pf (B j) L)]
    exact sub_ne_zero.mpr bad)
  exact nz (by rw [lin (fun j ↦ χ j g),eq g pair,sub_self])

theorem compare [CharZero K] {χ : J → G → K} {B : J → U → U → K}
    {r : U → U → G → Prop} (data : Evaluation χ B r)
    (zero : ∀ g, g ≠ 0 → ∑ j, χ j g = 0) (e : J) (one : ∀ g, χ e g = 1)
    (H : AddSubgroup G) (a : G) (ha : a ∈ H) (L : List U) (W : V → U)
    (A : J → V → V → K) (side : V → Bool) (h : ℕ) (size : Fintype.card J ≤ h)
    (base : pf (B e) L ≠ 0)
    (law : ∀ j M, pf (B j) (M.map W ++ L) = pf (A j) M * pf (B j) L)
    (support : ∀ M, Test side M → M.length ≤ 4*h →
      ∀ g, Paired r (M.map W ++ L) g → g ∈ H ∧ g ≠ a) :
    ∃ (i : J) (P : List V), (∃ g ∈ H, χ i g ≠ 1) ∧ P.length ≤ 4*h ∧
      ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free A P x) →
        pf (A e) M = pf (A i) M := by
  let S := univ.filter fun i ↦ ∃ g ∈ H, χ i g ≠ 1
  let C := univ \ S
  have small : S.card ≤ h := (card_le_univ _).trans size
  have he : e ∉ S := by simp [S,one]
  have card : C.card ≠ 0 := card_ne_zero.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,he⟩⟩
  let w := fun j ↦ if j = e then (C.card : K) * pf (B e) L else χ j (-a) * pf (B j) L
  have nz : w e ≠ 0 := by simpa [w] using And.intro card base
  have eq (M : List V) (test : Test side M) (len : M.length ≤ 4*S.card)
      (_ : ∀ x ∈ M, Free A [] x) : ∑ j ∈ insert e S, w j * pf (A j) M = 0 := by
    let D := M.map W ++ L
    have ok := support M test (len.trans (Nat.mul_le_mul_left _ small))
    have z := filterGain χ B r data zero D a (fun m ↦ (ok a m).2 rfl)
    rw [sum_insert he]
    rw [← sum_sdiff (subset_univ S)] at z
    refine Eq.trans ?_ z
    congr 1
    · have ht (i) (hi : i ∈ C) (g : G) (hg : g ∈ H) : χ i g = 1 := by
        by_contra diff
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,g,hg,diff⟩)
      have constant (i) (hi : i ∈ C) : χ i (-a) * pf (B i) D = pf (B e) D := by
        rw [ht i hi _ (H.neg_mem ha),one_mul]
        exact entry_eq data D i e fun g m ↦ (ht i hi g (ok g m).1).trans (one g).symm
      rw [sum_congr rfl constant,sum_const,nsmul_eq_mul]
      simp only [w,ite_true,D,law]
      ring
    · refine sum_congr rfl fun j hj ↦ ?_
      have ne : j ≠ e := fun t ↦ he (t ▸ hj)
      simp [w,ne,D,law]
      ring
  obtain ⟨i,hi,P,len,ok⟩ := eliminate (B := A) (side := side) e S w [] he nz eq
  exact ⟨i,P,(mem_filter.mp hi).2,by simp only [List.length_nil] at len; omega,ok⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Recovering the two reciprocal scales from quadruple tests -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Wick

variable {K V : Type} [Field K]

theorem pair (B : V → V → K) (x y : V) : pf B [x,y] = B x y := by
  simp [pf_cons,contract]

theorem four (B : V → V → K) (x y z w : V) :
    pf B [x,y,z,w] = B x y * B z w - B x z * B y w + B x w * B y z := by
  simp [pf_cons,contract]
  ring

/-- The two diagonal blocks of a failed test agree up to reciprocal factors
if both are visible on the surviving free directions. -/
theorem wickRatio :
    ∀ {K V : Type} [Field K] (side : V → Bool) (a b : V → V → K) (P : V → Prop),
      (∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, P x) → pf a M = pf b M) →
      (∀ d, ∃ x y, P x ∧ P y ∧ side x = d ∧ side y = d ∧ a x y ≠ 0) →
      ∃ s : K, s ≠ 0 ∧ ∀ x y, P x → P y →
        a x y = (if side x = side y then (if side x then s else s⁻¹) else 1) * b x y := by
  intro K V _ side a b P law live
  have cross (x y) (hx : P x) (hy : P y) (diff : side x ≠ side y) :
      a x y = b x y := by
    rw [← pair a x y,← pair b x y]
    apply law
    · cases ex : side x <;> cases ey : side y <;> simp [Test,ex,ey] at diff ⊢
    · simp
    simp [hx,hy]
  have prod (x y z w) (hx : P x) (hy : P y) (hz : P z) (hw : P w)
      (ex : side x = true) (ey : side y = true) (ez : side z = false) (ew : side w = false) :
      a x y * a z w = b x y * b z w := by
    have eq := law [x,y,z,w] (by simp [Test,ex,ey,ez,ew]) (by simp) (by simp [hx,hy,hz,hw])
    rw [four,four,cross x z hx hz (by simp [ex,ez]),cross x w hx hw (by simp [ex,ew]),
      cross y z hy hz (by simp [ey,ez]),cross y w hy hw (by simp [ey,ew])] at eq
    linear_combination eq
  obtain ⟨u,v,hu,hv,eu,ev,na⟩ := live true
  obtain ⟨z,w,hz,hw,ez,ew,nc⟩ := live false
  have eq := prod u v z w hu hv hz hw eu ev ez ew
  have nb : b u v ≠ 0 := left_ne_zero_of_mul (eq ▸ mul_ne_zero na nc)
  let s := a u v / b u v
  have ns : s ≠ 0 := div_ne_zero na nb
  have ratio : a u v = s * b u v := (div_mul_cancel₀ _ nb).symm
  have second (x y) (hx : P x) (hy : P y) (ex : side x = false) (ey : side y = false) :
      a x y = s⁻¹ * b x y := by
    have rel := prod u v x y hu hv hx hy eu ev ex ey
    rw [ratio,mul_comm s,mul_assoc] at rel
    rw [← mul_left_cancel₀ nb rel,inv_mul_cancel_left₀ ns]
  refine ⟨s,ns,fun x y hx hy ↦ ?_⟩
  by_cases same : side x = side y
  · rw [ite_eq_left same]
    cases ex : side x with
    | false => exact second x y hx hy ex (same.symm.trans ex)
    | true =>
      have rel := prod x y z w hx hy hz hw ex (same.symm.trans ex) ez ew
      have t := second z w hz hw ez ew
      have t' : b z w = s * a z w := by rw [t,mul_inv_cancel_left₀ ns]
      rw [t',← mul_assoc,mul_comm (b x y)] at rel
      exact mul_right_cancel₀ nc rel
  rw [ite_eq_right same,one_mul,cross x y hx hy same]

end GroupOptimization.DeltaModularIP.Shared.Flow.Wick

/-! # Charging every nonzero closed walk or surviving bounded vertex deletion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

variable {n e : ℕ} (tail head : Fin e → Fin n) (L : Labelling.{0} e)
    (w : Fin e → ℤ) (a : ℤ)

def network : GainMultidigraph (Fin n) (Fin e) L.G := ⟨⟨tail,head⟩,L.γ⟩

def Charges (B : ℕ) (y : Price n) : Prop :=
  (∀ v, 0 ≤ y.num v) ∧ (∑ v, y.num v) ≤ B * y.den ∧
    ∀ W : Walk (network tail head L), W.finish = W.start → W.gain ≠ 0 →
      a * y.den ≤ (W.arcs.map fun j ↦ w j * y.den + a * y.num (head j)).sum

def Robust (F c : ℕ) : Prop :=
  ∃ S : Finset (Fin e), (∑ j ∈ S, w j) ≤ F * a ∧
    ∀ X : Finset (Fin n), X.card ≤ c →
      ∃ C : SimpleCycle (network tail head L),
        C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S

end GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

end

/-! # The fixed-subgroup program at the trivial subgroup -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt TrimodularIP.Program TrimodularIP.Margin

variable {n e : ℕ} (tail head : Fin e → Fin n) (L : Labelling.{0} e)
    (w : Fin e → ℤ) (a : ℤ)

def priced : PricedGraph L.G n e := ⟨network tail head L,PriceLP.rhs w⟩

def scale : Fractions 1 := PriceLP.rhs (fun _ ↦ a)

theorem cost_val (j) : (priced tail head L w).price.val j = w j :=
  congrFun (PriceLP.rhs_val w) j

theorem scale_val : (scale a).val 0 = a := congrFun (PriceLP.rhs_val _) 0

theorem cost_nonneg (hw : ∀ j, 0 ≤ w j) : 0 ≤ (priced tail head L w).price.val := by
  intro i
  rw [cost_val,Pi.zero_apply]
  exact_mod_cast hw i

theorem scale_pos (ha : 0 < a) : 0 < (scale a).val 0 := by
  rw [scale_val]
  exact_mod_cast ha

variable (m κ : ℕ)

def query : Value :=
  packingInput m κ (.pair (.pricedGraph L.e (priced tail head L w))
    (.pair (.fractions (scale a)) (.pair (subgroupInput L.e ⊥) (subgroupInput L.e ⊥))))

def Reply (out : Value) :=
  (∃ y : Fractions n, out = .pair (.bit true) (.fractions y) ∧
    GroupConstrainedIP.Charges (priced tail head L w) ((scale a).val 0) ⊥ (Ξ₂ m κ) y.val) ∨
  ∃ U : CycleList (priced tail head L w).D, out = .pair (.bit false) (cyclesInput U) ∧
    Light (priced tail head L w) ⊥ ((scale a).val 0) (Ξ₂ m κ) U

/-- The LP in Paper II's fixed-subgroup test is valid for every subgroup.
Instantiate its internal program directly at the zero subgroup. -/
theorem test : ∃ (q : ICode) (d b : ℕ), ∀ {n e : ℕ}
    (tail head : Fin e → Fin n) (L : Labelling.{0} e) (w : Fin e → ℤ) (a : ℤ),
    (∀ j, 0 ≤ w j) → 0 < a →
    Runs q d b (n+e+L.m) (query tail head L w a m κ) (Reply tail head L w a m κ) := by
  obtain ⟨y,hy,ok⟩ := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_program
  obtain ⟨p,d,b,_,_,run⟩ := roundingCycles_aux_Bounds.roundingCycles_aux_finish
    (Computable.const 0) hy (accept := testForFixedSubgroup_aux_Test.Input.ok) ok
  refine ⟨p,d (m,κ),b (m,κ),?_⟩
  intro n e tail head L w a hw ha
  exact run ⟨m,κ,n,e,L.m,L.G,L.add,L.e,priced tail head L w,scale a,⊥,⊥,
    cost_nonneg _ _ _ _ hw, scale_pos _ ha⟩

theorem enlarged (h c : ℕ) :
    ∃ κ, c ≤ κ ∧ Wall.PackingGainsAfterDeletion.{0,0,0} (h+2) κ := by
  obtain ⟨k,_,_,hk⟩ := confiningPackingGains.{0,0,0}
  refine ⟨k (h+2) + c,Nat.le_add_left ..,?_⟩
  intro G add card lo hi V E fv fe D om
  obtain ⟨X,M,size,ok,all⟩ := hk (h+2) (by omega) G lo hi V E D om
  exact ⟨X,M,size.trans (Nat.le_add_right ..),ok,all⟩

theorem robust_of_light {c : ℕ} (hc : c ≤ κ)
    (hm : 2 ≤ m) (confine : Wall.PackingGainsAfterDeletion.{0,0,0} m κ)
    (hl : L.m ≤ m) (hw : ∀ j, 0 ≤ w j) (ha : 0 < a)
    (U : CycleList (priced tail head L w).D)
    (light : Light (priced tail head L w) ⊥ ((scale a).val 0) (Ξ₂ m κ) U) :
    Robust tail head L w a (Ξ₁ m κ) c := by
  obtain ⟨_,_,_,_,_,run⟩ := roundingCycles
  obtain ⟨_,_,_,_,_,_,S,_,bound,ok⟩ := run m κ hm confine L.G L.e (priced tail head L w)
    (scale a) U hl (cost_nonneg _ _ _ _ hw) (scale_pos _ ha) light
  refine ⟨S,?_,fun X hx ↦ ok X (hx.trans hc)⟩
  simp only [cost_val,scale_val] at bound
  exact_mod_cast bound

end GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

end

/-! # Clearing tolls and the walk inequalities with a common scale -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt TrimodularIP.Program TrimodularIP.Margin
variable {n e : ℕ} (tail head : Fin e → Fin n) (L : Labelling.{0} e)
    (w : Fin e → ℤ) (a : ℤ)

private theorem walk_eq (ha : 0 < (a : ℚ)) (y : Price n) (l : List (Fin e)) :
    ((l.map fun j ↦ w j * y.den + a * y.num (head j)).sum : ℤ) =
      (a : ℚ) * (y.den : ℚ) *
      (l.map (Toll.arcLength (network tail head L) (priced tail head L w).price.val
        ((scale a).val 0) y.val)).sum := by
  have hp : (0 : ℚ) < y.den := by exact_mod_cast y.pos
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,ih,mul_add]
    congr 1
    rw [Toll.arcLength,cost_val,scale_val,Price.val]
    change ((w j * y.den + a * y.num (head j) : ℤ) : ℚ) =
      (a : ℚ) * y.den * (w j / (a : ℚ) + y.num (head j) / (y.den : ℚ))
    push_cast
    field_simp

theorem clear {B : ℕ} (ha : 0 < a) (y : Price n)
    (h : GroupConstrainedIP.Charges (priced tail head L w) ((scale a).val 0) ⊥ B y.val) :
    Charges tail head L w a B y := by
  obtain ⟨⟨nn,budget⟩,ok⟩ := h
  have hp : (0 : ℚ) < y.den := by exact_mod_cast y.pos
  have pos : (0 : ℚ) < a := by exact_mod_cast ha
  refine ⟨fun v ↦ ?_,?_,?_⟩
  · have t := nn v
    rw [Price.val,le_div_iff₀ hp,zero_mul] at t
    exact_mod_cast t
  · unfold Price.val at budget
    rw [← Finset.sum_div,div_le_iff₀ hp] at budget
    exact_mod_cast budget
  intro W closed nz
  have length := ok W closed nz
  have le := le_mul_of_one_le_right (mul_pos pos hp).le length
  have final := le.trans_eq (walk_eq tail head L w a pos y W.arcs).symm
  exact_mod_cast final

variable {m κ c : ℕ}

theorem decode (hc : c ≤ κ) (hm : 2 ≤ m)
    (confine : Wall.PackingGainsAfterDeletion.{0,0,0} m κ)
    (hl : L.m ≤ m) (hw : ∀ j, 0 ≤ w j) (ha : 0 < a) {out : Value}
    (r : Reply tail head L w a m κ out) :
    ∃ (tag : Bool) (payload : Value) (y : Fractions n),
      out = .pair (.bit tag) payload ∧
      (tag = true → payload = .fractions y ∧
        Charges tail head L w a (Ξ₂ m κ) (PriceLP.price y)) ∧
      (tag = false → y = PriceLP.rhs 0 ∧ Robust tail head L w a (Ξ₁ m κ) c) := by
  rcases r with ⟨y,he,hy⟩ | ⟨U,he,hu⟩
  · refine ⟨true,_,y,he,fun _ ↦ ⟨rfl,clear _ _ _ _ _ ha _ ?_⟩,by simp⟩
    rwa [PriceLP.price_val]
  exact ⟨false,_,_,he,by simp,fun _ ↦ ⟨rfl,robust_of_light _ _ _ _ _ m κ hc hm confine hl hw ha U hu⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

end

/-! # Preparing the zero subgroup mask and the priced graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt Certificates TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℤ} {a : Ω → ℤ}

/-- An addition-table entry on the diagonal repeats its index exactly at zero. -/
private theorem zeroMask {E : Env Ω} (h : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ subgroupInput (L i).e ⊥) := by
  refine h.fst.len.vec fun _ l j ↦ ?_
  have row := (h.fst.pull l).get (i := fun i ↦ i.2) j
  have val := row.get (i := fun i ↦ i.2) j
  refine (val.eqFin j).iff fun i ↦ ?_
  simp [Toll.mask,Equiv.symm_apply_eq]

theorem prepare (m κ : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (num : Binary src (fun i ↦ .idx (n i)))
    (ht : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val))
    (hh : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val))
    (hl : Binary src (fun i ↦ (L i).input))
    (hw : Binary src (fun i ↦ .integerVector (w i)))
    (ha : Binary src (fun i ↦ .rat (a i))) :
    Binary src (fun i ↦ query (tail i) (head i) (L i) (w i) (a i) m κ) := by
  have bounds : Binary src (fun _ ↦ .pair (.idx m) (.idx κ)) :=
    Binary.map seed seed fun E _ ↦ (Run.const E m).both (Run.const E κ)
  have mask := Binary.map seed hl fun _ h ↦ zeroMask h
  have cost : Binary src (fun i ↦ .fractions (PriceLP.rhs (w i))) := PriceLP.rhsAct seed hw
  have graph : Binary src (fun i ↦ .pricedGraph (L i).e (priced (tail i) (head i) (L i) (w i))) :=
    num.pair ((ht.pair hh).pair (cost.pair (hl.fst.pair hl.snd.fst)))
  have one : Binary src (fun i ↦ .integerVector (fun _ : Fin 1 ↦ a i)) :=
    Binary.map seed ha fun D t ↦ (Run.one D).vector fun _ r _ ↦ t.pull r
  have scale : Binary src (fun i ↦ .fractions (scale (a i))) := PriceLP.rhsAct seed one
  exact bounds.pair (graph.pair (scale.pair (mask.pair mask)))

theorem invoke (m κ : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (num : Binary src (fun i ↦ .idx (n i)))
    (ht : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val))
    (hh : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val))
    (hl : Binary src (fun i ↦ (L i).input))
    (hw : Binary src (fun i ↦ .integerVector (w i)))
    (ha : Binary src (fun i ↦ .rat (a i)))
    (cost : ∀ i j, 0 ≤ w i j) (pos : ∀ i, 0 < a i) :
    ∃ out, Binary src out ∧ ∀ i, Reply (tail i) (head i) (L i) (w i) (a i) m κ (out i) := by
  obtain ⟨q,d,b,run⟩ := test m κ
  have arg := prepare (L := L) (tail := tail) (head := head) m κ seed num ht hh hl hw ha
  have size := ((indexBound num).add (indexBound (Act.len hw))).add
    (indexBound (Act.len (Act.fst hl)))
  exact subroutine arg size fun i ↦ run _ _ _ _ _ (cost i) (pos i)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

end

/-! # Vertex tolls or a cheap robust subgraph, including empty graphs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℤ} {a : Ω → ℤ}

private theorem readPrice {tag : Ω → Bool} {payload : Ω → Value} {y : ∀ i, Fractions (n i)}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (num : Binary src (fun i ↦ .idx (n i)))
    (data : Binary src (fun i ↦ .pair (.bit (tag i)) (payload i)))
    (yes : ∀ i, tag i = true → payload i = .fractions (y i))
    (no : ∀ i, tag i = false → y i = PriceLP.rhs 0) :
    Binary src (fun i ↦ (PriceLP.price (y i)).encode) := by
  refine PriceLP.priceAct seed ?_
  refine Binary.split (C := fun i ↦ tag i = true) (data.fst.congr fun _ ↦ by simp) ?_ ?_
  · exact (data.snd.pull Subtype.val).congr fun i ↦ yes _ i.property
  have zero : Binary src (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) :=
    Binary.map seed num fun _ len ↦ len.vector fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp
  have blank : Binary src (fun i ↦ .fractions (PriceLP.rhs (0 : Fin (n i) → ℤ))) :=
    PriceLP.rhsAct seed zero
  exact (blank.pull Subtype.val).congr fun i ↦ by rw [no _ (by simpa using i.property)]

theorem flowToll :
    ∀ h c : ℕ, ∃ F B : ℕ, 0 < F ∧ 0 < B ∧
    ∀ {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
      {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
      {w : ∀ i, Fin (e i) → ℤ} {a : Ω → ℤ},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ .idx (n i)) →
      BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val) →
      BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val) →
      BitData src (fun i ↦ (L i).input) →
      BitData src (fun i ↦ .integerVector (w i)) →
      BitData src (fun i ↦ .rat (a i)) →
      (∀ i, (L i).m ≤ h) → (∀ i j, 0 ≤ w i j) → (∀ i, 0 < a i) →
      ∃ (tag : Ω → Bool) (y : ∀ i, Price (n i)),
        BitData src (fun i ↦ .pair (.bit (tag i)) (y i).encode) ∧
        ∀ i, (tag i = true → Charges (tail i) (head i) (L i) (w i) (a i) B (y i)) ∧
          (tag i = false → Robust (tail i) (head i) (L i) (w i) (a i) F c) := by
  intro h c
  obtain ⟨κ,hc,confine⟩ := enlarged h c
  refine ⟨Ξ₁ (h+2) κ,Ξ₂ (h+2) κ,by unfold Ξ₁; omega,by unfold Ξ₂ batchSize; positivity,?_⟩
  intro Ω src n e tail head L w a hs hn ht hh hl hw ha small cost pos
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have num := bitData_iff.mp hn
  obtain ⟨out,code,reply⟩ := invoke (tail := tail) (head := head) (L := L) (h+2) κ
    seed num (bitData_iff.mp ht) (bitData_iff.mp hh) (bitData_iff.mp hl) (bitData_iff.mp hw)
    (bitData_iff.mp ha) cost pos
  choose tag payload y he yes no using fun i ↦ decode (tail i) (head i) (L i) (w i) (a i)
    hc (by omega) confine ((small i).trans (Nat.le_add_right ..)) (cost i) (pos i) (reply i)
  have data := code.congr he
  have prices := readPrice (y := y) seed num data
    (fun i h ↦ (yes i h).1) (fun i h ↦ (no i h).1)
  exact ⟨tag,fun i ↦ PriceLP.price (y i),(data.fst.pair prices).finish,
    fun i ↦ ⟨fun h ↦ (yes i h).2,fun h ↦ (no i h).2⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tolls

end

/-! # Orders with bounded crossings for hidden lists of short walks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Plan (n : ℕ) (G : Type) where
  count : ℕ
  state : Fin count → Finset (Fin n)
  close : Fin n → Finset (Fin n)
  tag : Fin n → Fin n → G

variable {n e : ℕ} {G : Type} (P : Plan n G)

def Plan.input {m : ℕ} (g : Fin m ≃ G) : Value :=
  .pair (.vec P.count fun i ↦ .mask (P.state i)) (.pair (.vec n fun i ↦ .mask (P.close i))
    (.vec n fun i ↦ .labels g (P.tag i)))

/-- An edge emits the difference. Strict inclusion gives acyclicity. -/
def Plan.Edge (A B : Finset (Fin n)) :=
  A ∈ Set.range P.state ∧ B ∈ Set.range P.state ∧ B ⊂ A ∧ ∃ u, A \ B ⊆ P.close u

variable (D : GainMultidigraph (Fin n) (Fin e) G) (w : Fin e → ℚ)

def crosses (A : Finset (Fin n)) (j : Fin e) := ¬ (D.tail j ∈ A ↔ D.head j ∈ A)

def hits (W : List (Walk D)) (A : Finset (Fin n)) :=
  ((W.flatMap Walk.arcs).filter fun j ↦ decide (crosses D A j)).length

def Plan.Covers (M B : ℕ) :=
  ∅ ∈ Set.range P.state ∧ univ ∈ Set.range P.state ∧
  ∀ W : List (Walk D), W.length ≤ M → ((W.flatMap Walk.arcs).map w).sum ≤ M →
    Relation.ReflTransGen (fun X Y ↦ P.Edge X Y ∧ hits D W X ≤ B) univ ∅

variable [AddCommGroup G]

def Plan.Routed :=
  ∀ u v, v ∈ P.close u → ∃ (p q : Walk D),
    p.start = u ∧ p.finish = v ∧ q.start = v ∧ q.finish = u ∧
    (p.arcs.map w).sum ≤ 1/4 ∧ (q.arcs.map w).sum ≤ 1/4 ∧ p.gain = P.tag u v

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Directed distance and bounded Boolean combinations of balls -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Space (n : ℕ) where
  dist : Fin n → Fin n → ℚ
  self : ∀ x, dist x x = 0
  nn : ∀ x y, 0 ≤ dist x y
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}

def near (d : Space n) (x : Fin n) :=
  univ.filter fun y ↦ d.dist x y ≤ 1/4 ∧ d.dist y x ≤ 1/4

def ball (d : Space n) (b : Bool) (x : Fin n) (r : ℚ) :=
  univ.filter fun y ↦ (if b then d.dist x y else d.dist y x) ≤ r

def below (x : Fin n) := univ.filter fun y ↦ y < x

inductive Form (d : Space n) : ℕ → Finset (Fin n) → Prop where
  | empty : Form d 0 ∅
  | full : Form d 0 univ
  | low (x) : Form d 0 (below x)
  | disk (b x r) : Form d 0 (ball d b x r)
  | union  {k : ℕ} {A B : Finset (Fin n)} : Form d k A → Form d k B → Form d (k+1) (A ∪ B)
  | inter  {k : ℕ} {A B : Finset (Fin n)} : Form d k A → Form d k B → Form d (k+1) (A ∩ B)
  | diff  {k : ℕ} {A B : Finset (Fin n)} : Form d k A → Form d k B → Form d (k+1) (A \ B)

theorem Form.up (h : Form d k A) (le : k ≤ l := by omega) : Form d l A := by
  induction le with
  | refl => exact h
  | step _ ih => simpa using ih.union ih

theorem Form.all : Form d k univ := Form.full.up (Nat.zero_le _)
theorem Form.none : Form d k ∅ := Form.empty.up (Nat.zero_le _)

theorem Form.join {I : Type} (s : Finset I) (a : I → Finset (Fin n))
    (h : ∀ i ∈ s, Form d k (a i)) : Form d (k+s.card) (s.biUnion a) := by
  induction s using Finset.induction_on with
  | empty => simp [Form.none]
  | @insert i s hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,← Nat.add_assoc]
    exact ((h i (by simp)).up (Nat.le_add_right ..)).union
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

def meet {I : Type} (s : Finset I) (a : I → Finset (Fin n)) :=
  univ.filter fun v ↦ ∀ i ∈ s, v ∈ a i

@[simp] theorem mem_meet {I : Type} {s : Finset I} {a : I → Finset (Fin n)} {v} :
    v ∈ meet s a ↔ ∀ i ∈ s, v ∈ a i := by simp [meet]

theorem Form.meetAll {I : Type} (s : Finset I) (a : I → Finset (Fin n))
    (h : ∀ i ∈ s, Form d k (a i)) : Form d (k+s.card) (meet s a) := by
  induction s using Finset.induction_on with
  | empty => simpa [meet] using (Form.all : Form d k univ)
  | @insert i s hi ih =>
    have eq : meet (insert i s) a = a i ∩ meet s a := by ext; simp
    rw [eq,card_insert_of_notMem hi,← Nat.add_assoc]
    exact ((h i (by simp)).up (Nat.le_add_right ..)).inter
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem near_form (u : Fin n) : Form d 1 (near d u) := by
  have eq : near d u = ball d true u (1/4) ∩ ball d false u (1/4) := by
    ext; simp [near,ball]
  rw [eq]
  exact (Form.disk ..).inter (Form.disk ..)

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Choosing a radius by a finite interval count -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {I : Type}

/-- Extend a common radius as long as the overlap pays for the extension. -/
theorem average (s : Finset I) (lo hi w : I → ℚ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ hi i - lo i ≤ w i)
    (bound : ∑ i ∈ s, w i < ((k:ℚ)+1)/16) :
    ∃ r : ℚ, 1/8 ≤ r ∧ r ≤ 3/16 ∧
      (s.filter fun i ↦ lo i ≤ r ∧ r < hi i).card ≤ k := by
  let spent (r : ℚ) (i : I) := max 0 (min r (hi i) - lo i)
  let feasible (r : ℚ) := ((k:ℚ)+1) * (r-1/8) ≤ ∑ i ∈ s, spent r i
  let R := (insert (1/8:ℚ) (s.image hi)).filter feasible
  have init : 1/8 ∈ R := by
    refine mem_filter.mpr ⟨mem_insert_self ..,?_⟩
    unfold feasible
    rw [sub_self,mul_zero]
    exact sum_nonneg fun i _ ↦ le_max_left ..
  let r := R.max' ⟨_,init⟩
  have hr : feasible r := (mem_filter.mp (R.max'_mem _)).2
  refine ⟨r,le_max' _ _ init,?_,?_⟩
  · have h : ∑ i ∈ s, spent r i ≤ ∑ i ∈ s, w i := by
      refine sum_le_sum fun i hi' ↦ max_le (hw i hi').1 ?_
      exact (sub_le_sub (min_le_right ..) le_rfl).trans (hw i hi').2
    unfold feasible at hr
    nlinarith [h,show 0 ≤ (k : ℚ) by positivity]
  let F := s.filter fun i ↦ lo i ≤ r ∧ r < hi i
  by_contra! bad
  change k < F.card at bad
  have big : (k:ℚ)+1 ≤ F.card := by exact_mod_cast Nat.succ_le_of_lt bad
  obtain ⟨i,hi',small⟩ := F.exists_min_image hi (card_pos.mp (by omega))
  have lt : r < hi i := (mem_filter.mp hi').2.2
  have step (j) (hj : j ∈ s) : (if j ∈ F then hi i - r else 0) ≤
      spent (hi i) j - spent r j := by
    split
    · rename_i h
      obtain ⟨a,b⟩ := (mem_filter.mp h).2
      simp only [spent,min_eq_left (small _ h),min_eq_left b.le]
      grind
    exact sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub (min_le_min lt.le le_rfl) le_rfl))
  have total := sum_le_sum step
  rw [← sum_filter,show s.filter (· ∈ F) = F from filter_mem_eq_inter .. |>.trans
    (inter_eq_right.mpr (filter_subset ..)),sum_const,nsmul_eq_mul,sum_sub_distrib] at total
  have mem : hi i ∈ R := by
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem hi (mem_filter.mp hi').1),?_⟩
    unfold feasible at *
    linarith [mul_le_mul_of_nonneg_right big (sub_nonneg.mpr lt.le)]
  exact lt.not_ge (le_max' _ _ mem)

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Timed visits and the short paths in a cell -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Trace {n : ℕ} (d : Space n) where
  x : ℕ → Fin n
  t : ℕ → ℚ
  last : ℕ
  start : t 0 = 0
  cost : ∀ i j, i ≤ j → d.dist (x i) (x j) ≤ t j - t i

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}

namespace Trace
variable (T : Trace d)

theorem mono : Monotone T.t := fun i j h ↦ sub_nonneg.mp ((d.nn ..).trans (T.cost i j h))

theorem nonneg (i) : 0 ≤ T.t i := T.start ▸ T.mono (Nat.zero_le i)

def block (i) := ⌊32*T.t i⌋₊

theorem monotone : Monotone T.block := fun _ _ h ↦
  Nat.floor_mono (mul_le_mul_of_nonneg_left (T.mono h) (by norm_num))

def stream (A : Finset (Fin n)) (i : ℕ) :=
  (range (T.last+1)).filter fun j ↦ T.x j ∈ A ∧ T.block j = i

def Small (A : Finset (Fin n)) (a : ℚ) :=
  ∀ i j, j ∈ T.stream A i → ∀ l ∈ T.stream A i, T.t l - T.t j ≤ a

def Suffix (A R : Finset (Fin n)) :=
  ∀ i j, j ∈ T.stream A i → ∀ l ∈ T.stream A i, j ≤ l → T.x j ∈ R → T.x l ∈ R

def Initial (s : Finset ℕ) (B : Finset (Fin n)) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≤ j → T.x j ∈ B → T.x i ∈ B

def span (s : Finset ℕ) (e : Finset (ℕ × ℕ)) :=
  (∀ p ∈ e, p.1 ≤ p.2) ∧ ∀ B, (∀ p ∈ e, T.x p.2 ∈ B → T.x p.1 ∈ B) → T.Initial s B

theorem links (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ e : Finset (ℕ × ℕ), T.span s e ∧
      (∑ p ∈ e, (T.t p.2 - T.t p.1)) ≤ T.t (s.max' hs) - T.t (s.min' hs) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let x := s.min' hs
    let u := s.erase x
    have hx := s.min'_mem hs
    have split (j) (hj : j ∈ s) : j = x ∨ j ∈ u :=
      (eq_or_ne j x).imp_right fun h ↦ mem_erase.mpr ⟨h,hj⟩
    by_cases h : u.Nonempty
    · obtain ⟨e,⟨ord,init⟩,sum⟩ := ih u (erase_ssubset hx) h
      let y := u.min' h
      have hy : y ∈ u := u.min'_mem _
      have sub : u ⊆ s := erase_subset ..
      have le : x ≤ y := min'_le _ _ (sub hy)
      refine ⟨insert (x,y) e,⟨?_,?_⟩,?_⟩
      · simp only [forall_mem_insert]
        exact ⟨le,ord⟩
      · intro B hb i hi j hj lij bj
        have bu := init B fun p hp ↦ hb p (mem_insert_of_mem hp)
        rcases split j hj with rfl|uj
        · rwa [show i = x from le_antisymm lij (min'_le _ _ hi)]
        rcases split i hi with rfl|ui
        · exact hb (x,y) (mem_insert_self ..) (bu y hy j uj (min'_le _ _ uj) bj)
        exact bu i ui j uj lij bj
      have max := T.mono (show u.max' h ≤ s.max' hs from le_max' _ _ (sub (u.max'_mem _)))
      by_cases ins : (x,y) ∈ e
      · rw [insert_eq_of_mem ins]
        have := T.mono le
        dsimp [x,y] at *
        linarith
      rw [sum_insert ins]
      dsimp [x,y]
      linarith
    refine ⟨∅,⟨by simp,?_⟩,?_⟩
    · intro B _ i hi j hj _ bj
      have one (l) (hl : l ∈ s) := (split _ hl).resolve_right (fun hh ↦ h ⟨l,hh⟩)
      rwa [(one i hi).trans (one j hj).symm]
    rw [sum_empty]
    exact sub_nonneg.mpr (T.mono (min'_le _ _ (max'_mem _ _)))

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Backward cuts which consume prefixes of all short streams -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def tip (u : Finset ℕ) := if h : u.Nonempty then u.min' h else 0

theorem tip_mem {u : Finset ℕ} (h : u.Nonempty) : tip u ∈ u := by
  rw [tip,dite_eq_left h]; exact min'_mem ..

theorem tip_le {u : Finset ℕ} {j : ℕ} (h : j ∈ u) : tip u ≤ j := by
  rw [tip,dite_eq_left (show u.Nonempty from ⟨j,h⟩)]; exact min'_le _ _ h

def active (k : ℕ) (s : ℕ → Finset ℕ) := (range k).filter fun i ↦ (s i).Nonempty

theorem active_size : (active k s).card ≤ k :=
  (card_filter_le ..).trans_eq (card_range _)

structure Short (T : Trace d) (k : ℕ) (a : ℚ) (s : ℕ → Finset ℕ) : Prop where
  pos : 0 < a
  mass : (k:ℚ) * (4*a) < 1/16
  tiny : a ≤ 1/16
  span : ∀ i ∈ active k s, ∀ j ∈ s i, ∀ l ∈ s i, T.t j - T.t l ≤ a

theorem Short.radius (h : T.Short k a s) (u : Fin n) :
    ∃ r : ℚ, 1/8 ≤ r ∧ r ≤ 3/16 ∧
      (∀ i ∈ active k s, T.Initial (s i) (ball d false u r)) ∧
      ∀ i ∈ active k s, d.dist (T.x (tip (s i))) u ≤ r →
        d.dist (T.x (tip (s i))) u + 3*a ≤ r := by
  let I := active k s
  have family (i) (hi : i ∈ I) : ∃ e : Finset (ℕ × ℕ), T.span (s i) e ∧
      (∑ p ∈ e, (T.t p.2 - T.t p.1)) ≤ a := by
    have g := (mem_filter.mp hi).2
    obtain ⟨e,b,z⟩ := T.links _ g
    exact ⟨e,b,z.trans (h.span i hi _ (max'_mem ..) _ (min'_mem ..))⟩
  choose! e good cap using family
  let y := fun j ↦ d.dist (T.x j) u
  let L : ℕ ⊕ (ℕ × ℕ × ℕ) → ℚ := Sum.elim (fun i ↦ y (tip (s i))) (fun p ↦ y p.2.2)
  let H : ℕ ⊕ (ℕ × ℕ × ℕ) → ℚ := Sum.elim (fun i ↦ y (tip (s i)) + 3*a)
    (fun p ↦ y p.2.1)
  let W : ℕ ⊕ (ℕ × ℕ × ℕ) → ℚ := Sum.elim (fun _ ↦ 3*a) (fun p ↦ T.t p.2.2 - T.t p.2.1)
  let E := I.disjSum (I.biUnion fun i ↦ (e i).image (fun p ↦ (i,p)))
  have hw (j) (hj : j ∈ E) : 0 ≤ W j ∧ H j - L j ≤ W j := by
    rcases j with i|⟨i,x,z⟩
    · simp [W,H,L,h.pos.le]
    have g : (x,z) ∈ e i ∧ i ∈ I := by simpa [E,and_comm] using hj
    have le := (good i g.2).1 _ g.1
    exact ⟨sub_nonneg.mpr (T.mono le),by
      simp only [H,L,W,Sum.elim_inr,y]
      linarith [d.tri (T.x x) (T.x z) u,T.cost x z le]⟩
  have bound : ∑ j ∈ E, W j < 1/16 := by
    have sum : ∑ j ∈ E, W j ≤ (I.card : ℚ) * (4*a) := by
      unfold E
      rw [sum_disjSum, sum_biUnion (by
        intro i _ j _ ne
        simp only [Function.onFun,disjoint_left,mem_image]
        rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
        exact ne (congrArg Prod.fst he.symm))]
      rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun i hi ↦ ?_
      rw [sum_image (by exact fun _ _ _ _ eq ↦ congrArg Prod.snd eq)]
      simp only [W,Sum.elim_inl,Sum.elim_inr]
      linarith [cap i hi]
    have mono := mul_le_mul_of_nonneg_right
      (show (I.card:ℚ) ≤ k by exact_mod_cast active_size (s := s) (k := k))
      (show 0 ≤ 4*a by linarith [h.pos])
    linarith [h.mass]
  obtain ⟨r,lo,hi,few⟩ := average E L H W 0 hw (by linarith)
  have skip (j) (hj : j ∈ E) (le : L j ≤ r) : H j ≤ r := by
    by_contra! bad
    exact (Nat.not_lt_of_ge few) (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,le,bad⟩⟩)
  refine ⟨r,lo,hi,?_,fun i hi ↦ skip (.inl i) (by simpa [E] using hi)⟩
  intro i hi
  apply (good i hi).2
  intro p hp
  simpa [ball,H,L,y] using skip (.inr (i,p)) (by simp [E,I,hi,hp])
end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Choosing the next center at a maximal membership profile -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

structure Gate (T : Trace d) (k : ℕ) (a : ℚ) (s : ℕ → Finset ℕ)
    (B : Finset (Fin n)) (u : Fin n) : Prop where
  form : Form d k B
  hit : ∃ i ∈ active k s, T.x (tip (s i)) ∈ B
  init : ∀ i ∈ active k s, T.Initial (s i) B
  close : ∀ i ∈ active k s, ∀ j ∈ s i, T.x j ∈ B → T.x j ∈ near d u
  slack : ∀ i ∈ active k s, T.x (tip (s i)) ∈ B →
    ∀ v, d.dist v (T.x (tip (s i))) ≤ 2*a → v ∈ B

theorem Short.gate (h : T.Short k a s) (non : (active k s).Nonempty) :
    ∃ B u, T.Gate k a s B u := by
  let v := fun i ↦ T.x (tip (s i))
  choose r lo hi initial slack using fun i ↦ h.radius (v i)
  let J := fun i ↦ (active k s).filter fun j ↦ d.dist (v i) (v j) ≤ r j
  have self (i) (hi : i ∈ active k s) : i ∈ J i :=
    mem_filter.mpr ⟨hi,by rw [d.self]; linarith [lo i]⟩
  obtain ⟨i,ai,max⟩ := (active k s).exists_max_image (fun i ↦ (J i).card) non
  let B := meet (J i) (fun j ↦ ball d false (v j) (r j))
  have eq (x) : x ∈ B ↔ ∀ j ∈ J i, d.dist x (v j) ≤ r j := by simp [B,ball]
  have init (l) (hl : l ∈ active k s) : T.Initial (s l) B := by
    intro p hp q hq le hq'
    exact mem_meet.mpr fun j hj ↦ initial j l hl p hp q hq le (mem_meet.mp hq' j hj)
  refine ⟨B,v i,⟨?_,⟨i,ai,(eq _).mpr fun j hj ↦ (mem_filter.mp hj).2⟩,init,?_,?_⟩⟩
  · refine (Form.meetAll (k := 0) (J i) _ (fun j _ ↦ Form.disk ..)).up ?_
    rw [zero_add]
    exact (card_filter_le ..).trans active_size
  · intro l hl p hp bp
    have bv := init l hl _ (tip_mem ⟨p,hp⟩) p hp (tip_le hp) bp
    have sub : J i ⊆ J l := fun j hj ↦ mem_filter.mpr
      ⟨(mem_filter.mp hj).1,(eq _).mp bv j hj⟩
    have ll : l ∈ J i := (eq_of_subset_of_card_le sub (max l hl)).symm ▸ self l hl
    have b := (mem_filter.mp ll).2
    have f : d.dist (v l) (T.x p) ≤ a :=
      (T.cost _ _ (tip_le hp)).trans (h.span l hl p hp _ (tip_mem ⟨p,hp⟩))
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · linarith [d.tri (v i) (v l) (T.x p),hi l,h.tiny]
    linarith [(eq _).mp bp i (self i ai),hi i]
  intro l hl bl x hx
  change d.dist x (v l) ≤ 2*a at hx
  refine (eq _).mpr fun j hj ↦ ?_
  have b : d.dist (v l) (v j) + 3*a ≤ r j := slack j l hl ((eq _).mp bl j hj)
  linarith [d.tri x (v l) (v j),h.pos]

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Forward budgets and remembered exclusions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def cap (T : Trace d) (a : ℚ) (A : Finset (Fin n)) (i : ℕ) :=
  T.t (tip (T.stream A i)) + a

def cone (T : Trace d) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ) (i : ℕ) :=
  ball d true (T.x (tip (s i))) (T.cap a A i - T.t (tip (s i)))

def covered (T : Trace d) (k : ℕ) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ) :=
  A ∩ (active k s).biUnion (T.cone a A s)

def view (T : Trace d) (k : ℕ) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ)
    (Z : ℕ → Finset (Fin n)) := T.covered k a A s \ (range k).biUnion Z

variable {Z : ℕ → Finset (Fin n)}

structure Frame (T : Trace d) (k : ℕ) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ)
    (Z : ℕ → Finset (Fin n)) : Prop where
  short : T.Short k a s
  sub : ∀ i < k, s i ⊆ T.stream A i
  live : ∀ i < k, ∀ j ∈ T.stream A i, j ∈ s i ↔ T.x j ∈ T.view k a A s Z
  suffix : T.Suffix A (T.view k a A s Z)
  exp : ∀ i < k, Form d (k+1) (Z i)
  guard : ∀ i ∈ active k s, ∀ v ∈ Z i, d.dist v (T.x (tip (s i))) ≤ a

theorem Frame.form (h : T.Frame k a A s Z) {l} (f : Form d l A) :
    Form d (l+2*k+4) (T.view k a A s Z) := by
  have cov : Form d (0+(active k s).card) ((active k s).biUnion (T.cone a A s)) :=
    Form.join _ _ fun i _ ↦ Form.disk ..
  have excl := Form.join (range k) Z (fun i hi ↦ h.exp i (mem_range.mp hi))
  have := active_size (k := k) (s := s)
  exact ((f.up (l := l+2*k+2)).inter cov.up).diff
    (excl.up (by rw [card_range]; omega))

theorem in_covered (small : T.Small A a)
    (sub : ∀ i < k, s i ⊆ T.stream A i)
    {i j : ℕ} (hi : i < k) (mem : j ∈ s i) : T.x j ∈ T.covered k a A s := by
  have g := sub i hi mem
  have b := small i _ (tip_mem ⟨j,g⟩) j g
  refine mem_inter.mpr ⟨(mem_filter.mp g).2.1,mem_biUnion.mpr ⟨i,
    mem_filter.mpr ⟨mem_range.mpr hi,j,mem⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  simp only [ite_true,cap]
  linarith [T.cost _ _ (tip_le mem)]

theorem covered_info (sub : ∀ i < k, s i ⊆ T.stream A i)
    {v : Fin n} (mem : v ∈ T.covered k a A s) :
    ∃ i ∈ active k s, d.dist (T.x (tip (s i))) v ≤ a ∧
      d.dist (T.x (tip (s i))) v ≤ T.cap a A i - T.t (tip (s i)) := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp (mem_inter.mp mem).2
  have hle := T.mono (tip_le (sub i (mem_range.mp (mem_filter.mp hi).1)
    (tip_mem (mem_filter.mp hi).2)))
  simp [cone,ball,cap] at h
  exact ⟨i,hi,by linarith,h⟩

theorem empty_frame (small : T.Small A a) (pos : 0 < a)
    (mass : (k:ℚ) * (4*a) < 1/16) (tiny : a ≤ 1/16)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    T.Frame k a A (T.stream A) (fun _ ↦ ∅) := by
  have mem (i j) (h : j ∈ T.stream A i) :
      T.x j ∈ T.view k a A (T.stream A) (fun _ ↦ ∅) := by
    have b := all j (by have := mem_range.mp (mem_filter.mp h).1; omega)
    rw [(mem_filter.mp h).2.2] at b
    exact mem_sdiff.mpr ⟨in_covered small (fun _ _ ↦ Subset.rfl) b h,by simp⟩
  exact ⟨⟨pos,mass,tiny,fun i _ j hj l hl ↦ small i l hl j hj⟩,fun _ _ ↦ Subset.rfl,
    fun i _ j h ↦ iff_of_true h (mem i j h),fun i _ _ j hj _ _ ↦ mem i j hj,
    fun _ _ ↦ Form.none,by simp⟩

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Advancing all streams that start inside the gate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def rest (T : Trace d) (B : Finset (Fin n)) (s : ℕ → Finset ℕ) (i : ℕ) :=
  (s i).filter fun j ↦ T.x j ∉ B

def update (T : Trace d) (B : Finset (Fin n)) (s : ℕ → Finset ℕ)
    (Z : ℕ → Finset (Fin n)) (a : ℚ) (i : ℕ) :=
  if (s i).Nonempty ∧ T.x (tip (s i)) ∈ B then
    if (T.rest B s i).Nonempty then B ∩ ball d false (T.x (tip (T.rest B s i))) a else B
  else Z i

variable {u : Fin n} {Z : ℕ → Finset (Fin n)}

theorem rest_sub (T : Trace d) (B : Finset (Fin n)) (s : ℕ → Finset ℕ) (i : ℕ) :
    T.rest B s i ⊆ s i := filter_subset ..

theorem rest_active (T : Trace d) (B : Finset (Fin n)) :
    active k (T.rest B s) ⊆ active k s := by
  intro i h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.mono (T.rest_sub ..)⟩

theorem Gate.drops (short : T.Short k a s) (g : T.Gate k a s B u) (i : ℕ) (hi : i ∈ active k s)
    (j : ℕ) (hj : j ∈ s i) (inside : T.x j ∈ B) :
    T.x j ∈ T.update B s Z a i := by
  have h := g.init i hi _ (tip_mem ⟨_,hj⟩) _ hj (tip_le hj) inside
  rw [update,ite_eq_left (And.intro (show (s i).Nonempty from ⟨_,hj⟩) h)]
  split
  · rename_i ne
    obtain ⟨hm,ho⟩ := mem_filter.mp (tip_mem ne)
    by_cases le : j ≤ tip (T.rest B s i)
    · refine mem_inter.mpr ⟨inside,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simp only [Bool.false_eq_true,ite_false]
      exact (T.cost j _ le).trans (short.span i hi _ hm j hj)
    exact (ho (g.init i hi _ hm j hj (le_of_not_ge le) inside)).elim
  exact inside

theorem Frame.substep (f : T.Frame k a A s Z) (g : T.Gate k a s B u) :
    T.view k a A (T.rest B s) (T.update B s Z a) ⊆ T.view k a A s Z := by
  intro v hv
  obtain ⟨c,exc⟩ := mem_sdiff.mp hv
  obtain ⟨j,hj,ha,hb⟩ := covered_info
    (fun i h ↦ (T.rest_sub B s i).trans (f.sub i h)) c
  have ne := (mem_filter.mp hj).2
  obtain ⟨p,out⟩ := mem_filter.mp (tip_mem ne)
  change tip (T.rest B s j) ∈ s j at p
  change T.x (tip (T.rest B s j)) ∉ B at out
  have old : v ∈ T.covered k a A s := by
    refine mem_inter.mpr ⟨(mem_inter.mp c).1,mem_biUnion.mpr
      ⟨j,T.rest_active B hj,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    simp only [ite_true]
    linarith [T.cost _ _ (tip_le p),d.tri (T.x (tip (s j))) (T.x (tip (T.rest B s j))) v]
  refine mem_sdiff.mpr ⟨old,?_⟩
  intro bad
  obtain ⟨i,hi,z⟩ := mem_biUnion.mp bad
  by_cases h : (s i).Nonempty ∧ T.x (tip (s i)) ∈ B
  · have ai : i ∈ active k s := mem_filter.mpr ⟨hi,h.1⟩
    exact out (g.slack i ai h.2 _ (by
      linarith [f.guard i ai v z,d.tri (T.x (tip (T.rest B s j))) v (T.x (tip (s i)))]))
  exact exc (mem_biUnion.mpr ⟨i,hi,by rwa [update,ite_eq_right h]⟩)

theorem Frame.advance (f : T.Frame k a A s Z) (g : T.Gate k a s B u)
    (small : T.Small A a) (all : ∀ j, j ≤ T.last → T.block j < k) :
    T.Frame k a A (T.rest B s) (T.update B s Z a) := by
  have sub (i) (hi : i < k) := (T.rest_sub B s i).trans (f.sub i hi)
  have live (i) (hi : i < k) (j) (hj : j ∈ T.stream A i) :
      j ∈ T.rest B s i ↔ T.x j ∈ T.view k a A (T.rest B s) (T.update B s Z a) := by
    constructor
    · intro h
      refine mem_sdiff.mpr ⟨in_covered small sub hi h,?_⟩
      obtain ⟨old,out⟩ := mem_filter.mp h
      have z := (mem_sdiff.mp ((f.live i hi j hj).mp old)).2
      intro bad
      obtain ⟨l,hl,u⟩ := mem_biUnion.mp bad
      unfold update at u
      split_ifs at u
      · exact out (mem_inter.mp u).1
      · exact out u
      exact z (mem_biUnion.mpr ⟨_,hl,u⟩)
    intro h
    have old := (f.live i hi j hj).mpr (f.substep g h)
    refine mem_filter.mpr ⟨old,fun b ↦ (mem_sdiff.mp h).2 ?_⟩
    have lt := mem_range.mpr hi
    exact mem_biUnion.mpr ⟨_,lt,g.drops f.short i (mem_filter.mpr ⟨lt,j,old⟩) j old b⟩
  refine ⟨⟨f.short.pos,f.short.mass,f.short.tiny,?_⟩,sub,live,?_,?_,?_⟩
  · intro i hi j hj l hl
    exact f.short.span i (T.rest_active B hi) j (T.rest_sub _ _ _ hj) l (T.rest_sub _ _ _ hl)
  · intro i j hj l hl le v
    have hi := all j (by have := mem_range.mp (mem_filter.mp hj).1; omega)
    rw [(mem_filter.mp hj).2.2] at hi
    obtain ⟨p,out⟩ := mem_filter.mp ((live i hi j hj).mpr v)
    have q := (f.live i hi l hl).mpr (f.suffix i j hj l hl le (f.substep g v))
    refine (live i hi l hl).mp (mem_filter.mpr ⟨q,?_⟩)
    exact fun inside ↦ out (g.init i (mem_filter.mpr ⟨mem_range.mpr hi,j,p⟩) _ p _ q le inside)
  · intro i hi
    unfold update
    split_ifs
    · exact g.form.inter ((Form.disk ..).up (Nat.zero_le _))
    · exact g.form.up
    exact f.exp i hi
  intro i hi v z
  have ne := (mem_filter.mp hi).2
  have ai := T.rest_active B hi
  unfold update at z
  rw [ite_eq_left ne] at z
  split at z
  · simpa [ball] using (mem_inter.mp z).2
  rename_i hn
  have same : T.rest B s i = s i := by
    refine filter_true_of_mem fun j hj b ↦ hn ⟨(mem_filter.mp ai).2,?_⟩
    exact g.init i ai _ (tip_mem ⟨j,hj⟩) j hj (tip_le hj) b
  rw [same]
  exact f.guard i ai v z

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Inserting singleton emissions without changing any visit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
variable {P Q : Finset (Fin n) → Prop}

def Chain (d : Space n) (k : ℕ) (P : Finset (Fin n) → Prop) :=
  Relation.ReflTransGen (fun A B ↦ Form d k A ∧ Form d k B ∧ P A ∧
    B ⊂ A ∧ ∃ u, A \ B ⊆ near d u)

theorem Chain.join (h : Chain d k P A B) (g : Chain d k P B C) : Chain d k P A C :=
  Relation.ReflTransGen.trans h g

theorem Chain.one (f : Form d k A) (g : Form d k B) (p : P A)
    (sub : B ⊆ A) (u : Fin n) (nearby : A \ B ⊆ near d u) : Chain d k P A B := by
  by_cases h : A ⊆ B
  · rw [Subset.antisymm h sub]
    exact .refl
  exact Relation.ReflTransGen.single ⟨f,g,p,⟨sub,h⟩,u,nearby⟩

theorem Chain.raise (h : Chain d k P A B) (le : k ≤ l) (imp : ∀ X, P X → Q X) :
    Chain d l Q A B := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨e.1.up le,e.2.1.up le,imp _ e.2.2.1,e.2.2.2⟩

theorem Chain.fill (f : Form d k A) (g : Form d k B)
    (h : ∀ X, B ⊆ X → X ⊆ A → P X) (sub : B ⊆ A) : Chain d (k+2) P A B := by
  let S (i : ℕ) := B ∪ A.filter fun x ↦ x.val < i
  have form (i) : Form d (k+2) (S i) := by
    by_cases hi : i < n
    · have eq : S i = B ∪ (A ∩ below ⟨i,hi⟩) := by ext; simp [S,below,Fin.lt_def]
      rw [eq]
      exact g.up.union (f.inter ((Form.low _).up (Nat.zero_le _)))
    have eq : S i = A := by
      unfold S
      rw [filter_true_of_mem (fun j _ ↦ by omega),union_eq_right.mpr sub]
    exact eq.symm ▸ f.up
  have go (i) (hi : i ≤ n) : Chain d (k+2) P (S i) B := by
    induction i with
    | zero =>
      rw [show S 0 = B by simp [S]]
      exact .refl
    | succ i ih =>
      refine Chain.join ?_ (ih (by omega))
      refine Chain.one (form _) (form _) (h _ subset_union_left
        (union_subset sub (filter_subset ..))) ?_ ⟨i,hi⟩ ?_
      · intro j hj
        simp [S] at *
        grind
      intro x hx
      obtain ⟨mem,out⟩ := mem_sdiff.mp hx
      simp [S] at mem out
      have eq : x = ⟨i,hi⟩ := Fin.ext (by simp; grind)
      simp [near,eq,d.self]
  simpa [S,union_eq_right.mpr sub] using go n le_rfl

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # A bounded description of successive suffixes in a small cell -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def Good (T : Trace d) (A X : Finset (Fin n)) := X ⊆ A ∧ T.Suffix A X

theorem bridge {X Y : Finset (Fin n)} (fx : Form d k X) (fy : Form d k Y)
    (sub : Y ⊆ X) (cell : X ⊆ A) (last : T.Suffix A Y)
    (unchanged : ∀ i j, j ∈ T.stream A i → T.x j ∈ X → T.x j ∈ Y) :
    Chain d (k+2) (T.Good A) X Y := by
  refine Chain.fill fx fy ?_ sub
  intro R lo hi
  exact ⟨hi.trans cell,fun i j hj l hl le r ↦ lo (last i j hj l hl le
    (unchanged i j hj (hi r)))⟩

theorem Frame.sweep {s : ℕ → Finset ℕ} {Z : ℕ → Finset (Fin n)}
    (f : T.Frame k a A s Z) (small : T.Small A a) (form : Form d l A)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    Chain d (l+2*k+8) (T.Good A) (T.view k a A s Z) ∅ := by
  by_cases h : (active k s).Nonempty
  · obtain ⟨B,u,g⟩ := f.short.gate h
    have adv := f.advance g small all
    let X := T.view k a A s Z
    let Y := T.view k a A (T.rest B s) (T.update B s Z a)
    have sub : Y ⊆ X := f.substep g
    have cell : X ⊆ A := fun _ h ↦ (mem_inter.mp (mem_sdiff.mp h).1).1
    have strict : Y.card < X.card := by
      obtain ⟨i,hi,b⟩ := g.hit
      have lt := mem_range.mp (mem_filter.mp hi).1
      have j := tip_mem (mem_filter.mp hi).2
      have old := f.sub _ lt j
      exact card_lt_card ⟨sub,fun incl ↦
        (mem_filter.mp ((adv.live i lt _ old).mpr (incl ((f.live i lt _ old).mp j)))).2 b⟩
    have endgame := adv.sweep small form all
    let R := Y ∪ (X \ near d u)
    have fx := f.form form
    have fy := adv.form form
    have fr : Form d (l+2*k+6) R := fy.up.union (fx.diff (near_form u).up)
    have sr : R ⊆ X := union_subset sub sdiff_subset
    refine Chain.join (B := R) (Chain.one fx.up fr.up ⟨cell,f.suffix⟩ sr u ?_) ?_
    · intro v hv
      exact by_contra fun notin ↦ (mem_sdiff.mp hv).2
        (mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,notin⟩))
    refine Chain.join (B := Y)
      (bridge fr fy.up subset_union_left (sr.trans cell) adv.suffix ?_) endgame
    intro i j hj hjr
    have lt := all j (by have := mem_range.mp (mem_filter.mp hj).1; omega)
    rw [(mem_filter.mp hj).2.2] at lt
    rcases mem_union.mp hjr with hy|r
    · exact hy
    have old := (f.live i lt j hj).mpr (mem_sdiff.mp r).1
    have ai : i ∈ active k s := mem_filter.mpr ⟨mem_range.mpr lt,j,old⟩
    exact (adv.live i lt _ hj).mp (mem_filter.mpr ⟨old,
      fun b ↦ (mem_sdiff.mp r).2 (g.close i ai j old b)⟩)
  rw [view,covered,not_nonempty_iff_eq_empty.mp h]
  simp
  exact .refl
termination_by (T.view k a A s Z).card

theorem sweep (small : T.Small A a) (form : Form d l A) (pos : 0 < a)
    (mass : (k:ℚ) * (4*a) < 1/16) (tiny : a ≤ 1/16)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    Chain d (l+2*k+8) (T.Good A) A ∅ := by
  have f := empty_frame small pos mass tiny all
  refine Chain.join (bridge (form.up (l := l+2*k+6)) (f.form form).up ?_
    Subset.rfl f.suffix ?_) (f.sweep small form all)
  · exact fun _ h ↦ (mem_inter.mp (mem_sdiff.mp h).1).1
  intro i j hj _
  have hi := all j (by have := mem_range.mp (mem_filter.mp hj).1; omega)
  rw [(mem_filter.mp hj).2.2] at hi
  exact (f.live i hi j hj).mp hj

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Counting changes of membership along a timed trace -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

variable (T)

def jump (S : Finset (Fin n)) (i : ℕ) : ℕ :=
  if T.x i ∈ S ↔ T.x (i+1) ∈ S then 0 else 1

def changes (S : Finset (Fin n)) := ∑ i ∈ range T.last, T.jump S i

theorem changes_union (A B : Finset (Fin n)) :
    T.changes (A ∪ B) ≤ T.changes A + T.changes B := by
  unfold changes
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [jump,mem_union]
  grind

theorem changes_cut (A B : Finset (Fin n)) :
    T.changes (A ∩ B) ≤ T.changes A + T.changes B ∧
    T.changes (A \ B) ≤ T.changes A + T.changes B := by
  unfold changes
  rw [← sum_add_distrib]
  constructor <;> refine sum_le_sum fun i _ ↦ ?_ <;>
    simp only [jump,mem_inter,mem_sdiff] <;> grind

theorem one_side (A : Finset (Fin n)) (b : Bool) (w : ℕ → ℕ)
    (le : ∀ i, i < T.last → (T.x i ∈ A ↔ b = true) →
      (T.x (i+1) ∈ A ↔ b ≠ true) → 1 ≤ w i) :
    T.changes A ≤ 2 * (∑ i ∈ range T.last, w i) + 1 := by
  let f (i) : ℕ := if T.x i ∈ A ↔ b = true then 1 else 0
  have h (j) (hj : j ≤ T.last) : (∑ i ∈ range j, T.jump A i) + f 0 ≤
      2 * (∑ i ∈ range j, w i) + f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,sum_range_succ]
      have step : T.jump A j + f j ≤ 2 * w j + f (j+1) := by
        have := le j hj
        unfold jump f
        grind
      have := ih (by omega)
      omega
  have hm : f T.last ≤ 1 := by unfold f; split <;> omega
  exact (Nat.le_add_right ..).trans ((h _ le_rfl).trans (Nat.add_le_add_left hm _))

theorem via_suffix (h : T.Suffix A B) (sub : B ⊆ A)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    T.changes B ≤ 2*(T.changes A + k) + 1 := by
  let w (i) := T.jump A i + (T.block (i+1) - T.block i)
  have total : (∑ i ∈ range T.last, w i) ≤ T.changes A + k := by
    have delta (j) : (∑ i ∈ range j, (T.block (i+1) - T.block i)) ≤ T.block j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ]
        have : T.block j ≤ T.block (j+1) := T.monotone (Nat.le_succ j)
        omega
    unfold w changes
    rw [sum_add_distrib]
    exact Nat.add_le_add_left ((delta _).trans (all _ le_rfl).le) _
  refine (T.one_side B true w ?_).trans (by omega)
  intro i hi a b
  simp at a b
  by_cases c : T.x (i+1) ∈ A
  · have lt : T.block i < T.block (i+1) := by
      refine lt_of_le_of_ne (T.monotone (Nat.le_succ _)) fun eq ↦ b ?_
      exact h (T.block i) i (mem_filter.mpr ⟨mem_range.mpr (by omega),sub a,rfl⟩)
        (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),c,eq.symm⟩) (Nat.le_succ _) a
    unfold w
    omega
  simp [w,jump,sub a,c]

structure Cut (T : Trace d) (k : ℕ) (A : Finset (Fin n)) : Prop where
  form : Form d 0 A
  few : T.changes A ≤ 2*k+1

theorem cut (bound : T.t T.last < (k:ℚ)/16) (b : Bool) (u : Fin n) :
    ∃ r : ℚ, 1/8 ≤ r ∧ r ≤ 3/16 ∧ T.Cut k (ball d b u r) := by
  let l i := if b then d.dist u (T.x i) else d.dist (T.x (i+1)) u
  let h i := if b then d.dist u (T.x (i+1)) else d.dist (T.x i) u
  let w i := T.t (i+1) - T.t i
  have le (i) (_ : i ∈ range T.last) : 0 ≤ w i ∧ h i - l i ≤ w i := by
    have e : d.dist (T.x i) (T.x (i+1)) ≤ w i := T.cost i (i+1) (by omega)
    refine ⟨(d.nn ..).trans e,?_⟩
    cases b <;> simp only [l,h,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith [d.tri u (T.x i) (T.x (i+1)),d.tri (T.x i) (T.x (i+1)) u]
  obtain ⟨r,lo,hi,hk⟩ := average (range T.last) l h w k le (by
    unfold w
    rw [sum_range_sub,T.start]
    linarith)
  refine ⟨r,lo,hi,Form.disk ..,?_⟩
  let err (i) : ℕ := if l i ≤ r ∧ r < h i then 1 else 0
  have total : (∑ i ∈ range T.last, err i) ≤ k := by simpa [err] using hk
  refine (T.one_side _ b err ?_).trans (by omega)
  intro i _ a c
  cases b <;> simp [ball,l,h,err] at * <;> grind

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Cutting at the first and last visit in each fine time interval

Inside one coarse block, a cell meeting two different fine intervals
is already contained in a single round-trip neighborhood. -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def Uniform (A : Finset (Fin n)) (S : Finset (Finset (Fin n))) :=
  ∀ B ∈ S, ∀ x ∈ A, x ∈ B → A ⊆ B

theorem cells (T : Trace d) (pos : 0 < a) (bound : T.t T.last < (k:ℚ)/16)
    (count : T.t T.last / a < (l:ℚ)) :
    ∃ S : Finset (Finset (Fin n)), S.card ≤ 2*l ∧ (∀ B ∈ S, T.Cut k B) ∧
      ∀ A, Uniform A S → T.Small A a ∨ ∃ u, A ⊆ near d u := by
  let fine (i) := ⌊T.t i / a⌋₊
  have mono : Monotone fine := fun i j le ↦ Nat.floor_mono
    (div_le_div_of_nonneg_right (T.mono le) pos.le)
  let group j := (range (T.last+1)).filter fun i ↦ fine i = j
  let x j := (group j).sup id
  let y j := tip (group j)
  choose r lo hi cut using T.cut bound
  let B j := ball d false (T.x (x j)) (r false (T.x (x j)))
  let F j := ball d true (T.x (y j)) (r true (T.x (y j)))
  let S := (range l).image B ∪ (range l).image F
  refine ⟨S,?_,?_,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by simp [two_mul]))
  · intro U h
    rcases mem_union.mp h with b|f
    · obtain ⟨j,_,rfl⟩ := mem_image.mp b
      exact cut _ _
    obtain ⟨j,_,rfl⟩ := mem_image.mp f
    exact cut _ _
  intro A uni
  by_cases sm : T.Small A a
  · exact Or.inl sm
  unfold Small at sm
  push Not at sm
  obtain ⟨b,i,bi,j,bj,gap⟩ := sm
  have le : i ≤ j := le_of_not_gt fun bad ↦ by linarith [T.mono bad.le]
  have span : T.t j - T.t i ≤ 1/32 := by
    have lb := Nat.floor_le (show 0 ≤ 32*T.t i by linarith [T.nonneg i])
    have ub := Nat.lt_floor_add_one (32*T.t j)
    have eq : (⌊32*T.t i⌋₊ : ℚ) = ↑⌊32*T.t j⌋₊ := congrArg Nat.cast
      ((mem_filter.mp bi).2.2.trans (mem_filter.mp bj).2.2.symm)
    linarith
  have lt : fine i < fine j := by
    by_contra! bad
    have lb : (fine i:ℚ) ≤ T.t i / a := Nat.floor_le (div_nonneg (T.nonneg _) pos.le)
    have ub : T.t j / a < (fine j:ℚ) + 1 := Nat.lt_floor_add_one _
    have e : (fine j:ℚ) ≤ fine i := by exact_mod_cast bad
    have diff : 1 < (T.t j - T.t i) / a := (one_lt_div pos).mpr gap
    rw [sub_div] at diff
    linarith
  have gi : i ∈ group (fine i) := mem_filter.mpr ⟨(mem_filter.mp bi).1,rfl⟩
  have gj : j ∈ group (fine j) := mem_filter.mpr ⟨(mem_filter.mp bj).1,rfl⟩
  have iX : i ≤ x (fine i) := le_sup (f := id) gi
  have Yj : y (fine j) ≤ j := tip_le gj
  have XY : x (fine i) ≤ y (fine j) := by
    apply Finset.sup_le
    intro q hq
    have hy := (mem_filter.mp (tip_mem (show (group (fine j)).Nonempty from ⟨_,gj⟩))).2
    change fine (y (fine j)) = _ at hy
    exact le_of_not_gt fun bad ↦ lt.not_ge
      (hy.symm.le.trans ((mono bad.le).trans (mem_filter.mp hq).2.le))
  have jl : fine j < l := by
    have jj : j ≤ T.last := by have := mem_range.mp (mem_filter.mp bj).1; omega
    exact (Nat.floor_lt (div_nonneg (T.nonneg j) pos.le)).mpr
      ((div_le_div_of_nonneg_right (T.mono jj) pos.le).trans_lt count)
  have back : A ⊆ B (fine i) := by
    refine uni _ (mem_union_left _ (mem_image_of_mem B (mem_range.mpr (lt.trans jl))))
      _ (mem_filter.mp bi).2.1 ?_
    simp only [B,ball,mem_filter,mem_univ,true_and,Bool.false_eq_true,ite_false]
    linarith [T.cost _ _ iX,T.mono (XY.trans Yj),lo false (T.x (x (fine i)))]
  have front : A ⊆ F (fine j) := by
    refine uni _ (mem_union_right _ (mem_image_of_mem F (mem_range.mpr jl)))
      _ (mem_filter.mp bj).2.1 ?_
    simp only [F,ball,mem_filter,mem_univ,true_and,ite_true]
    linarith [T.cost _ _ Yj,T.mono (iX.trans XY),lo true (T.x (y (fine j)))]
  refine Or.inr ⟨T.x (x (fine i)),fun v hv ↦ mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
  · have f := front hv
    simp [F,ball] at f
    change y (fine j) ≤ j at Yj
    linarith [T.cost _ _ XY,T.mono iX,T.mono Yj,
      d.tri (T.x (x (fine i))) (T.x (y (fine j))) v,hi true (T.x (y (fine j)))]
  have f := back hv
  simp [B,ball] at f
  linarith [hi false (T.x (x (fine i)))]

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Finite enumeration of bounded-depth formulas -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Menu (n : ℕ) where
  len : ℕ
  get : Fin len → Finset (Fin n)

namespace Menu

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}

def code (X : Menu n) : Value := .vec X.len fun i ↦ .mask (X.get i)

def has (X : Menu n) (B : Finset (Fin n)) := B ∈ Set.range X.get

def append (X Y : Menu n) : Menu n :=
  ⟨X.len+Y.len,Fin.append X.get Y.get⟩

@[simp] theorem has_append {X Y : Menu n} : (X.append Y).has A ↔ X.has A ∨ Y.has A := by
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left j => exact .inl ⟨j,(Fin.append_left ..).symm⟩
    | right j => exact .inr ⟨j,(Fin.append_right ..).symm⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨i.castAdd Y.len,Fin.append_left ..⟩
  exact ⟨i.natAdd X.len,Fin.append_right ..⟩

def one (A : Finset (Fin n)) : Menu n := ⟨1,fun _ ↦ A⟩

def grid (k : ℕ) (f : Fin k → Fin k → Finset (Fin n)) : Menu n :=
  ⟨k*k,fun i ↦ f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2⟩

theorem has_grid (f : Fin k → Fin k → Finset (Fin n)) (i j) : (grid k f).has (f i j) :=
  ⟨finProdFinEquiv (i,j),by simp [grid]⟩

def disks (d : Space n) (b : Bool) :=
  grid n fun x y ↦ ball d b x (if b then d.dist x y else d.dist y x)

def base (d : Space n) :=
  (one ∅).append ((one univ).append ((Menu.mk n below).append
    ((disks d false).append (disks d true))))

theorem has_disk (d : Space n) (b : Bool) (x : Fin n) (r : ℚ) :
    (base d).has (ball d b x r) := by
  let f := fun y ↦ if b then d.dist x y else d.dist y x
  by_cases h : (ball d b x r).Nonempty
  · obtain ⟨y,hy,max⟩ := exists_max_image _ f h
    have eq : ball d b x r = ball d b x (f y) := by
      ext z
      constructor
      · intro hz
        exact mem_filter.mpr ⟨mem_univ _,max z hz⟩
      exact fun hz ↦ mem_filter.mpr ⟨mem_univ _,
        le_trans (mem_filter.mp hz).2 (mem_filter.mp hy).2⟩
    have mem : (disks d b).has (ball d b x (f y)) := has_grid _ x y
    rw [eq]
    cases b <;> simp only [base,has_append] <;> tauto
  rw [not_nonempty_iff_eq_empty.mp h,base,has_append]
  exact .inl ⟨(0 : Fin 1),rfl⟩

def next (X : Menu n) :=
  (grid X.len fun i j ↦ X.get i ∪ X.get j).append
    ((grid X.len fun i j ↦ X.get i ∩ X.get j).append
      (grid X.len fun i j ↦ X.get i \ X.get j))

def formulas (d : Space n) : ℕ → Menu n
  | 0 => base d
  | l+1 => (formulas d l).next

theorem has_form (h : Form d k A) : (formulas d k).has A := by
  induction h with
  | empty => exact has_append.mpr (.inl ⟨(0 : Fin 1),rfl⟩)
  | full => exact has_append.mpr (.inr (has_append.mpr (.inl ⟨(0 : Fin 1),rfl⟩)))
  | low x =>
    simp only [formulas,base,has_append]
    exact .inr (.inr (.inl ⟨x,rfl⟩))
  | disk b x r => exact has_disk d b x r
  | union _ _ a b | inter _ _ a b | diff _ _ a b =>
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := b
    simp only [formulas,next,has_append]
    first | exact .inl (has_grid _ i j) | exact .inr (.inl (has_grid _ i j)) |
      exact .inr (.inr (has_grid _ i j))

end Menu
end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Truncated shortest distances and gains from Paper II -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open GroupConstrainedIP NetworkOpt WallAccess
open private coverByPairsOfBalls_aux_dist coverByPairsOfBalls_aux_distRun
  coverByPairsOfBalls_aux_attain coverByPairsOfBalls_aux_shorten coverByPairsOfBalls_aux_le
  partitionSubroutine_aux_forget cellSubroutine_aux_tag cellSubroutine_aux_route
  cellSubroutine_aux_tagRun from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

variable {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w)

def distance (x y : Fin n) :=
  coverByPairsOfBalls_aux_dist (partitionSubroutine_aux_forget D) w y n x

def gain (x y : Fin n) := cellSubroutine_aux_tag D w y n x

include h

omit [AddCommGroup G] in
theorem distance_le (x y) {l : List (Fin e)} (walk : Follows D x l y) :
    distance D w x y ≤ (l.map w).sum := by
  have f : Follows (partitionSubroutine_aux_forget D) x l y := by
    clear h
    induction l generalizing x with
    | nil => exact walk
    | cons i l ih => exact ⟨walk.1,ih _ walk.2⟩
  obtain ⟨r,hr,hn,hc⟩ := coverByPairsOfBalls_aux_shorten h f
  exact (coverByPairsOfBalls_aux_le hr _ (by simpa using hn.length_le_card)).trans hc

omit [AddCommGroup G] in
theorem distance_cap (x y) : distance D w x y ≤ 1 :=
  (coverByPairsOfBalls_aux_attain (D := partitionSubroutine_aux_forget D) h y n x).1

theorem route (x y) (lt : distance D w x y < 1) :
    ∃ p : Walk D, p.start = x ∧ p.finish = y ∧ (p.arcs.map w).sum ≤ distance D w x y ∧
      p.gain = gain D w x y := by
  obtain ⟨l,hf,hc,hg⟩ := cellSubroutine_aux_route D w y h n x lt
  exact ⟨⟨x,y,l,hf⟩,rfl,rfl,hc,hg⟩

theorem distance_nn (x y) : 0 ≤ distance D w x y := by
  by_cases b : distance D w x y < 1
  · obtain ⟨p,_,_,le,_⟩ := route D w h x y b
    exact (Toll.sum_nonneg (fun i ↦ h i) _).trans le
  linarith

def metric (h : 0 ≤ w) : Space n where
  dist := distance D w
  self x := le_antisymm (distance_le D w h x x (l := []) rfl) (distance_nn D w h x x)
  nn := distance_nn D w h
  tri x y z := by
    by_cases b : distance D w x y + distance D w y z < 1
    · have h₁ : distance D w x y < 1 := by linarith [distance_nn D w h y z]
      have h₂ : distance D w y z < 1 := by linarith [distance_nn D w h x y]
      obtain ⟨l,f,le,_⟩ := cellSubroutine_aux_route D w y h n x h₁
      obtain ⟨r,g,le',_⟩ := cellSubroutine_aux_route D w z h n y h₂
      refine (distance_le D w h _ _ (l := l ++ r)
        ((follows_append ..).mpr ⟨_,f,g⟩)).trans ?_
      rw [List.map_append,List.sum_append]
      exact add_le_add le le'
    exact (distance_cap D w h x z).trans (not_lt.mp b)
end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Processing the cells consecutively -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def Limited (T : Trace d) (A : Finset (Fin n)) (b : ℕ) (X : Finset (Fin n)) :=
  X ⊆ A ∧ T.changes X ≤ b

private theorem keep {X Y : Finset (Fin n)} {b : ℕ} (fc : Form d k C) (dis : Disjoint B C) (sub : B ⊆ A)
    (part : C ⊆ A) (bound : T.changes C ≤ l)
    (h : Chain d k (T.Limited B b) X Y) :
    Chain d (k+1) (T.Limited A (b+l)) (X ∪ C) (Y ∪ C) := by
  induction h with
  | refl => exact .refl
  | @tail U V _ e ih =>
    obtain ⟨f,g,⟨ub,c⟩,lt,u,nearby⟩ := e
    refine Relation.ReflTransGen.tail ih ⟨f.union fc,g.union fc,⟨?_,?_⟩,⟨?_,?_⟩,u,?_⟩
    · exact union_subset (ub.trans sub) part
    · exact (T.changes_union ..).trans (Nat.add_le_add c bound)
    · exact union_subset_union lt.1 Subset.rfl
    · intro bad
      exact lt.2 fun v hv ↦ (mem_union.mp (bad (mem_union_left _ hv))).resolve_right
        (disjoint_left.mp dis (ub hv))
    intro v hv
    simp only [mem_sdiff,mem_union] at hv
    exact nearby (mem_sdiff.mpr (by tauto))

private theorem assemble (step : ℕ) (b : ℕ) (j : ℕ) :
    ∀ l c : ℕ, ∃ K H : ℕ, ∀ {n : ℕ} {d : Space n} (T : Trace d)
      (A : Finset (Fin n)) (S : Finset (Finset (Fin n))),
      S.card ≤ j → Form d l A → T.changes A ≤ c →
      (∀ B ∈ S, T.Cut step B) →
      (∀ X ⊆ A, Uniform X S → Form d (l+j) X →
        Chain d (l+j+b) (T.Limited X (2*(T.changes X + step)+1)) X ∅) →
      Chain d K (T.Limited A H) A ∅ := by
  induction j with
  | zero =>
    intro l c
    refine ⟨l+b,2*(c+step)+1,?_⟩
    intro n d T A S sz form bound _ base
    have e : S = ∅ := card_eq_zero.mp (by omega)
    exact (base A Subset.rfl (by simp [e,Uniform]) form).raise le_rfl
      fun _ h ↦ ⟨h.1,by have := h.2; omega⟩
  | succ j ih =>
    intro l c
    obtain ⟨K,H,solve⟩ := ih (l+1) (c+(2*step+1))
    let M := K + (l+j+1+b)
    refine ⟨M+1,H+(c+(2*step+1))+2*(c+step)+1,?_⟩
    intro n d T A S sz form bound cuts base
    by_cases ne : S.Nonempty
    · obtain ⟨U,hu⟩ := ne
      let R := S.erase U
      have card : R.card ≤ j := by
        unfold R
        rw [card_erase_of_mem hu]; omega
      obtain ⟨fu,cu⟩ := cuts _ hu
      have recur (X : Finset (Fin n)) (sub : X ⊆ A) (uni : X ⊆ U ∨ Disjoint X U)
          (f : Form d (l+1) X) (cost : T.changes X ≤ T.changes A + T.changes U) :
          Chain d M (T.Limited X H) X ∅ := by
        refine (solve T X R card f (cost.trans (Nat.add_le_add bound cu))
          (fun _ h ↦ cuts _ (mem_erase.mp h).2) ?_).raise (Nat.le_add_right ..) fun _ h ↦ h
        intro Y y u fy
        have e : l+1+j = l+(j+1) := by omega
        rw [e] at fy ⊢
        refine base _ (y.trans sub) ?_ fy
        intro B hB v hv vb
        by_cases eq : B = U
        · subst B
          exact y.trans (uni.resolve_right (fun dis ↦ disjoint_left.mp dis (y hv) vb))
        exact u B (mem_erase.mpr ⟨eq,hB⟩) v hv vb
      have F := form.inter (fu.up (Nat.zero_le _))
      have G := form.diff (fu.up (Nat.zero_le _))
      have cf := T.changes_cut A U
      have x := recur _ inter_subset_left (.inl inter_subset_right) F cf.1
      have y := recur _ sdiff_subset (.inr (disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp h).2))) G cf.2
      have left := keep (C := A \ U) (G.up (l := M) (by unfold M; omega))
        (show Disjoint (A ∩ U) (A \ U) from disjoint_left.mpr (fun _ h g ↦
          (mem_sdiff.mp g).2 (mem_inter.mp h).2))
        inter_subset_left sdiff_subset (cf.2.trans (Nat.add_le_add bound cu)) x
      rw [show A ∩ U ∪ A \ U = A from by ext; simp,empty_union] at left
      refine Chain.join (left.raise le_rfl ?_) (y.raise (Nat.le_succ _) ?_)
      · exact fun _ h ↦ ⟨h.1,by have := h.2; omega⟩
      exact fun _ h ↦ ⟨h.1.trans sdiff_subset,by have := h.2; omega⟩
    exact (base A Subset.rfl (by simp [not_nonempty_iff_eq_empty.mp ne,Uniform]) form.up).raise
      (by unfold M; omega) (fun _ h ↦ ⟨h.1,by have := h.2; omega⟩)

theorem order (M : ℕ) : ∃ K H : ℕ, ∀ {n : ℕ} {d : Space n} (T : Trace d),
    T.t T.last ≤ M → Chain d K (fun X ↦ T.changes X ≤ H) univ ∅ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (32*(M:ℚ))
  let a : ℚ := 1/(128*(k+1:ℚ))
  have pos : 0 < a := by unfold a; positivity
  have tiny : a ≤ 1/16 := by unfold a; field_simp; linarith [(Nat.cast_nonneg (α := ℚ) k)]
  have mass : k * (4*a) < 1/16 := by unfold a; field_simp; linarith
  obtain ⟨l,hl⟩ := exists_nat_gt ((M:ℚ)/a)
  obtain ⟨K,H,solve⟩ := assemble k (2*k+8) (2*l) 0 0
  refine ⟨K,H,?_⟩
  intro n d T bound
  obtain ⟨S,card,cuts,base⟩ := T.cells pos (k := k)
    (by linarith [T.nonneg T.last])
    ((div_le_div_of_nonneg_right bound pos.le).trans_lt hl)
  have all (i) (h : i ≤ T.last) : T.block i < k := by
    refine (Nat.floor_lt (by linarith [T.nonneg i] : 0 ≤ 32*T.t i)).mpr ?_
    linarith [T.mono h]
  refine (solve T univ S card Form.full (by simp [changes,jump]) cuts ?_).raise
    le_rfl (fun _ h ↦ h.2)
  intro A _ uni form
  rcases base A uni with small|⟨u,nearby⟩
  · refine (sweep small form pos mass tiny all).raise (by omega) ?_
    exact fun _ h ↦ ⟨h.1,T.via_suffix h.2 h.1 all⟩
  exact Chain.one form.up Form.none ⟨Subset.rfl,by omega⟩ (empty_subset _) u
    (sdiff_subset.trans nearby)

end Trace

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Boolean combination tables in the integer program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open GroupConstrainedIP Certificates Graphic.Grid

namespace Menu
variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {X Y : ∀ i, Menu (n i)}
    {d : ∀ i, Space (n i)}

theorem appendCode (hx : SP E (fun i ↦ (X i).code)) (hy : SP E (fun i ↦ (Y i).code)) :
    SP E (fun i ↦ ((X i).append (Y i)).code) := by
  refine (hx.appendArray hy).congr fun u ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases with
  | left l => simp [append]
  | right r => simp [append]

theorem gridCode {f : ∀ i, Fin (k i) → Fin (k i) → Finset (Fin (n i))}
    (len : SP E (fun i ↦ .idx (k i)))
    (data : SP E (fun i ↦ .vec (k i) fun j ↦ .vec (k i) fun l ↦ .mask (f i j l))) :
    SP E (fun i ↦ (grid (k i) (f i)).code) :=
  data.gridBlock len

theorem nextCode (hx : SP E (fun i ↦ (X i).code)) :
    SP E (fun i ↦ (X i).next.code) := by
  refine appendCode (gridCode hx.len ?_)
    (appendCode (gridCode hx.len ?_) (gridCode hx.len ?_))
  all_goals
    refine hx.len.vec fun _ l j ↦ (hx.len.pull l).vec fun _ r v ↦ ?_
    have a := ((hx.pull l).get (i := fun i ↦ i.2) j).pull r
    have b := (hx.pull (r.trans l)).get (i := fun i ↦ i.2) v
    refine a.len.mask fun _ t k ↦ ?_
    have p := (a.pull t).mem k
    have q := (b.pull t).mem k
  · exact (p.disj q).iff fun _ ↦ mem_union.symm
  · exact (p.conj q).iff fun _ ↦ mem_inter.symm
  exact (p.conj q.neg).iff fun _ ↦ mem_sdiff.symm

def distances {n : ℕ} (d : Space n) : Value :=
  .vec n fun i ↦ .rats fun j ↦ d.dist i j

theorem entry {x y : ∀ i, Fin (n i)}
    (data : SP E (fun i ↦ distances (d i)))
    (hx : SP E (fun i ↦ .idx (x i).val)) (hy : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .rat ((d i).dist (x i) (y i))) :=
  (data.get hx).entry hy

theorem dir {x y : ∀ i, Fin (n i)} (b : Bool)
    (data : SP E (fun i ↦ distances (d i)))
    (hx : SP E (fun i ↦ .idx (x i).val)) (hy : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .rat (if b then (d i).dist (x i) (y i) else (d i).dist (y i) (x i))) := by
  cases b
  · exact entry data hy hx
  exact entry data hx hy

theorem diskCode (b : Bool) (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ (disks (d i) b).code) := by
  refine gridCode data.len (data.len.vec fun _ l x ↦ (data.len.pull l).vec fun _ r y ↦ ?_)
  have radius := dir b (data.pull (r.trans l)) (x.pull r) y
  refine (data.len.pull (r.trans l)).mask fun _ t z ↦ ?_
  have dist := dir b (data.pull (t.trans (r.trans l))) (x.pull (t.trans r)) z
  exact (dist.leQ (radius.pull t)).iff fun _ ↦ by simp [ball]

theorem baseCode (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ (base (d i)).code) := by
  refine appendCode ?_ (appendCode ?_ (appendCode ?_
    (appendCode (diskCode false data) (diskCode true data))))
  · exact (Run.one E).vec fun _ l _ ↦ (data.len.pull l).mask fun D _ _ ↦
      ((Run.oneQ D).eqQ (Run.zeroQ D)).congr fun _ ↦ by simp [one]
  · exact (Run.one E).vec fun _ l _ ↦ (data.len.pull l).mask fun D _ _ ↦
      ((Run.oneQ D).eqQ (Run.oneQ D)).congr fun _ ↦ by simp [one]
  refine data.len.vec fun _ l x ↦ (data.len.pull l).mask fun _ r y ↦ ?_
  exact (y.lt (x.pull r)).iff fun _ ↦ by simp [below]

theorem formulasCode (l : ℕ) (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ (formulas (d i) l).code) := by
  induction l with
  | zero => exact baseCode data
  | succ l ih => exact nextCode ih

theorem nearCode (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ .vec (n i) fun j ↦ .mask (near (d i) j)) := by
  refine data.len.vec fun _ l x ↦ (data.len.pull l).mask fun F r y ↦ ?_
  have a := entry (data.pull (r.trans l)) (x.pull r) y
  have b := entry (data.pull (r.trans l)) y (x.pull r)
  have ok {q : Steps (fun i : Steps n ↦ n i.1) → ℚ} (h : SP F (fun i ↦ .rat (q i))) :
      SP F (fun i ↦ .bit (decide (q i ≤ 1/4))) := by
    have t := h.addQ h
    exact ((t.addQ t).leQ (Run.oneQ F)).iff fun _ ↦ by constructor <;> intro <;> linarith
  exact ((ok a).conj (ok b)).iff fun _ ↦ by simp [near]

end Menu
end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Computing all masks, potential gains and round-trip tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open GroupConstrainedIP NetworkOpt
open private coverByPairsOfBalls_aux_dist coverByPairsOfBalls_aux_distRun
  coverByPairsOfBalls_aux_attain coverByPairsOfBalls_aux_shorten coverByPairsOfBalls_aux_le
  partitionSubroutine_aux_forget cellSubroutine_aux_tag cellSubroutine_aux_route
  cellSubroutine_aux_tagRun residualProblem_aux_group from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

def make {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w) (k : ℕ) : Plan n G where
  count := (Menu.formulas (metric D w h) k).len
  state := (Menu.formulas (metric D w h) k).get
  close := near (metric D w h)
  tag := gain D w

variable {Ω : Type} {E : Env Ω} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℚ}

theorem encode (k : ℕ) (h : ∀ i, 0 ≤ w i)
    (hn : SP E (fun i ↦ .idx (n i)))
    (ht : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val))
    (hh : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val))
    (hl : SP E (fun i ↦ (L i).input)) (hw : SP E (fun i ↦ .rats (w i))) :
    SP E (fun i ↦ (make (Tolls.network (tail i) (head i) (L i)) (w i) (h i) k).input
      (L i).e) := by
  let D := fun i ↦ Tolls.network (tail i) (head i) (L i)
  let d := fun i ↦ metric (D i) (w i) (h i)
  have g := residualProblem_aux_group (g := fun i ↦ (L i).e) hl.fst
  have arcs : SP E (fun i ↦ .vec (e i) fun j ↦ .endpoints ((D i).tail j,(D i).head j)) :=
    ht.len.vec fun _ l j ↦ ((ht.pull l).get (i := fun i ↦ i.2) j).both
      ((hh.pull l).get (i := fun i ↦ i.2) j)
  have data : SP E (fun i ↦ Menu.distances (d i)) := by
    refine hn.vec fun _ l u ↦ (hn.pull l).vec fun _ r v ↦ ?_
    have dst := coverByPairsOfBalls_aux_distRun
      (D := fun i : Steps (fun i : Steps n ↦ n i.1) ↦ partitionSubroutine_aux_forget (D i.1.1))
      (v := fun i ↦ i.2) (hn.pull (r.trans l)) (arcs.pull (r.trans l))
      (hw.pull (r.trans l)) (fun i ↦ h _) v
    exact dst.entry (j := fun i ↦ i.1.2) (u.pull r)
  have labels : SP E (fun i ↦ .vec (n i) fun j ↦ .labels (L i).e (gain (D i) (w i) j)) := by
    refine hn.vec fun _ l u ↦ (hn.pull l).vec fun _ r v ↦ ?_
    have tags := cellSubroutine_aux_tagRun
      (D := fun i : Steps (fun i : Steps n ↦ n i.1) ↦ D i.1.1)
      (v := fun i ↦ i.2) (g := fun i ↦ (L i.1.1).e)
      (g.pull (r.trans l)) (hn.pull (r.trans l)) (arcs.pull (r.trans l))
      (hl.snd.fst.pull (r.trans l)) (hw.pull (r.trans l)) (fun i ↦ h _) v
    exact tags.get (i := fun i ↦ i.1.2) (u.pull r)
  exact (Menu.formulasCode k data).both ((Menu.nearCode data).both labels)

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end
