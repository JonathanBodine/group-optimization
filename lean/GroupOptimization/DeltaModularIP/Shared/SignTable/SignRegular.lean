import GroupOptimization.DeltaModularIP.Shared.BinaryCode.BinaryDual
import GroupOptimization.DeltaModularIP.Shared.RankError.Reindex
import GroupOptimization.GroupConstrainedIP.TestingTotalUnimodularity
import TrimodularIP.SearchCode.BoxCode

/-! # Signing a new row by tests on pairs of its occupied columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def stack (B : Matrix (Fin r) (Fin n) ℤ) (x : Fin n → ℤ) :
    Matrix (Fin (r+1)) (Fin n) ℤ := Matrix.of (Fin.cons x B)

def allowed (S : Finset (Fin n)) (a b j : Fin n) := j ∉ S ∨ j = a ∨ j = b

def mask (S : Finset (Fin n)) (a b : Fin n) (B : Matrix (Fin r) (Fin n) ℤ) :=
  Matrix.of fun i j ↦ if allowed S a b j then B i j else 0

def Signs (S : Finset (Fin n)) (x : Fin n → ℤ) :=
  ∀ j, if j ∈ S then |x j| = 1 else x j = 0

def Local (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (x : Fin n → ℤ) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (mask S a b (stack B x)).IsTotallyUnimodular

def touch (B : Matrix (Fin r) (Fin n) ℤ) (a b : Fin n) := ∃ i, B i a ≠ 0 ∧ B i b ≠ 0

def tail (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) :=
  Relation.ReflTransGen (fun a b ↦ touch B a b ∧ b ∉ S)

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Encoding the admitted relative signs by binary equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def write (S : Finset (Fin n)) (v : Fin n → ZMod 2) (j : Fin n) : ℤ :=
  if j ∈ S then (if v j = 0 then 1 else -1) else 0

def trial (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (a b : Fin n) (t : ZMod 2) :=
  mask S a b (stack B (write S (Pi.single b t)))

def Test (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (a b : Fin n) (t : ZMod 2) :=
  (trial B S a b t).IsTotallyUnimodular

abbrev labels (n : ℕ) := Fin n → Fin n → ZMod 2 → Prop

def obligation (S : Finset (Fin n)) (T : labels n) (a b : Fin n) :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ (T a b 0 ∧ T a b 1)

def equation (S : Finset (Fin n)) (T : labels n) (a b : Fin n) : Fin (n+1) → ZMod 2 :=
  if obligation S T a b then
    Pi.single a.succ 1 + Pi.single b.succ 1 + Pi.single 0 (if T a b 0 then 0 else 1)
  else 0

def equations (S : Finset (Fin n)) (T : labels n) : Matrix (Fin (n*n)) (Fin (n+1)) (ZMod 2) :=
  Matrix.of fun i ↦ equation S T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def Admits (S : Finset (Fin n)) (T : labels n) (v : Fin n → ZMod 2) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → T a b (v a + v b)

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Equivalence between sign tests and the homogeneous binary system -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Matrix Finset
open scoped Classical

private theorem bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) z

private theorem test_iff (p : ZMod 2 → Prop) (some : ∃ z, p z) (unique : ¬ (p 0 ∧ p 1))
    (t : ZMod 2) : p t ↔ t + (if p 0 then 0 else 1) = 0 := by
  by_cases h : p 0
  · have h' : ¬ p 1 := fun h1 ↦ unique ⟨h, h1⟩
    rcases bit_cases t with rfl | rfl <;> simp [h, h']
  have h' : p 1 := by
    obtain ⟨z, hz⟩ := some
    rcases bit_cases z with rfl | rfl
    · exact (h hz).elim
    exact hz
  rcases bit_cases t with rfl | rfl <;> simp [h, h', show (1 : ZMod 2) + 1 = 0 by decide]

private theorem row_iff {n : ℕ} {S : Finset (Fin n)} {T : labels n}
    {x : Fin n → ZMod 2} (ok : Admits S T x) (v : Fin n → ZMod 2) (a b : Fin n) :
    equation S T a b ⬝ᵥ Fin.cons 1 v = 0 ↔
      (a ∈ S → b ∈ S → a ≠ b → T a b (v a + v b)) := by
  unfold equation
  split
  · next forced =>
    obtain ⟨ha, hb, ne, unique⟩ := forced
    simp only [add_dotProduct, single_dotProduct, one_mul, Fin.cons_zero, Fin.cons_succ,
      mul_one, ha, hb, show (a ≠ b) = True from eq_true ne, true_implies]
    exact (test_iff (T a b) ⟨_, ok a ha b hb ne⟩ unique _).symm
  next free =>
    rw [zero_dotProduct, eq_self, true_iff]
    intro ha hb ne
    have both : T a b 0 ∧ T a b 1 := by_contra fun h ↦ free ⟨ha, hb, ne, h⟩
    rcases bit_cases (v a + v b) with h | h
    · rw [h]; exact both.1
    rw [h]; exact both.2

theorem equations_ok :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {n : ℕ} (S : Finset (Fin n)) (T : labels n), (∃ x, Admits S T x) →
      ∀ v, Admits S T v ↔ equations S T *ᵥ (Fin.cons 1 v) = 0 := by
  rintro n S T ⟨x, ok⟩ v
  rw [funext_iff, finProdFinEquiv.surjective.forall, Prod.forall]
  simp only [mulVec, equations, of_apply, Equiv.symm_apply_apply, Pi.zero_apply, row_iff ok]
  exact ⟨fun h a b ha hb ne ↦ h a ha b hb ne, fun h a ha b hb ne ↦ h a b ha hb ne⟩

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Decoding the answers to the pair tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def reply (S : Finset (Fin n)) (T : labels n) :=
  write S (BinaryCode.solution (equations S T))

def choose (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) :=
  reply S (Test B S)

def results (T : labels n) :=
  Value.vec n fun a ↦ .vec n fun b ↦ .pair (.bit (decide (T a b 0))) (.bit (decide (T a b 1)))

def marks (S : Finset (Fin n)) := Value.vec n fun i ↦ .bit (decide (i ∈ S))

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Constructing a totally unimodular signing of a binary matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def fill (B : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (x : Fin n → ℤ) :=
  Matrix.of fun j ↦ if j = i then x else B j

def stage (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    ℕ → Matrix (Fin r) (Fin n) ℤ
  | 0 => 0
  | t+1 => let B := stage A t
           if h : t < r then
             fill B ⟨t,h⟩ (choose B (BinaryCode.nz (A ⟨t,h⟩)))
           else B

def signed (A : Matrix (Fin r) (Fin n) (ZMod 2)) := stage A r

def Matches (A : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Matrix (Fin r) (Fin n) ℤ) (t : ℕ) :=
  ∀ i, Signs (if i.val < t then BinaryCode.nz (A i) else ∅) (B i)

def Signable (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  ∃ B : Matrix (Fin r) (Fin n) ℤ,
    B.IsTotallyUnimodular ∧ B.map (Int.castRingHom (ZMod 2)) = A

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # An explicit signing program with a correctness bit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def source (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Value.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (BinaryCode.matrix A))

def output (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Value.pair (.bit (decide (Signable A))) (.integerMatrix (signed A))

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Recognizing a regular space from an arbitrary binary presentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open BinaryCode

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}

def witness (A : Matrix (Fin r) (Fin n) (ZMod 2)) := signed (basis A)

def Realizes (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (M : Matrix (Fin r) (Fin n) ℤ) :=
  M.IsTotallyUnimodular ∧ LinearIndependent ℚ (overQ M).row ∧ Binary.rowSpace M = V

def answer (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Value.pair (.bit (decide (Binary.Regular (space A)))) (.integerMatrix (witness A))

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Regularity recognition on the computed binary coordinate basis -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Matrix BinaryCode GroupConstrainedIP

variable {r n : ℕ}

theorem order_bijective (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Function.Bijective (fun x : space A ↦ x.val ∘ order A) := by
  obtain ⟨span,pivot,_⟩ := basisResult A
  have read (c : Fin (keys A).card → ZMod 2) : (c ᵥ* basis A) ∘ order A = c := by
    change c ᵥ* (basis A).submatrix id (order A) = c
    rw [pivot,vecMul_one]
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩
    rw [← span,mem_space_iff] at hx hy
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    change (c ᵥ* basis A) ∘ order A = (d ᵥ* basis A) ∘ order A → _
    rw [read,read]
    rintro rfl
    rfl
  intro c
  have hc : c ᵥ* basis A ∈ space A := by
    rw [← span,mem_space_iff]
    exact ⟨c,rfl⟩
  exact ⟨⟨_,hc⟩,read c⟩

theorem atBasis :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Binary.Regular (space A) ↔ Signable (basis A) := by
  intro r n A
  obtain ⟨span,pivot,_⟩ := basisResult A
  constructor
  · intro reg
    have bij := order_bijective A
    obtain ⟨T,tu,eye,rows⟩ := RankError.regular_chart (order A) reg bij
    refine ⟨T,tu,?_⟩
    let U := T.map (Int.castRingHom (ZMod 2))
    have rowU (i) : U.row i ∈ space A := by
      rw [← rows]
      exact Submodule.subset_span ⟨i,rfl⟩
    have rowB (i) : (basis A).row i ∈ space A := by
      rw [← span]
      exact Submodule.subset_span ⟨i,rfl⟩
    have same (i) : U.row i = (basis A).row i := by
      refine congrArg Subtype.val (bij.1 (a₁ := ⟨_,rowU i⟩) (a₂ := ⟨_,rowB i⟩) ?_)
      funext j
      change ((T.submatrix id (order A) i j : ℤ) : ZMod 2) =
        (basis A).submatrix id (order A) i j
      rw [eye,pivot]
      simp [Matrix.one_apply]
    exact Matrix.ext fun i j ↦ congrFun (same i) j
  rintro ⟨T,tu,eq⟩
  refine ⟨_,T,tu,?_⟩
  rw [Binary.rowSpace,eq]
  exact span

theorem witness_ok_of (s : (
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      (signed A).map (Int.castRingHom (ZMod 2)) = A ∧
      (∀ i j, |signed A i j| ≤ 1) ∧ (Signable A ↔ (signed A).IsTotallyUnimodular))) :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Binary.Regular (space A) ↔ Realizes (space A) (witness A) := by
  intro r n A
  constructor
  · intro reg
    obtain ⟨span,pivot,_⟩ := basisResult A
    obtain ⟨eq,_,tu⟩ := s (basis A)
    have odd : ¬ 2 ∣ Cap.magnitude (witness A) (order A) := by
      rw [Saturation.odd_magnitude_iff,witness,eq,pivot,det_one]
      exact one_ne_zero
    refine ⟨tu.mp ((atBasis A).mp reg),?_,?_⟩
    · refine (MinorBounds.independent_iff_square (overQ (witness A))ᵀ).mpr ⟨order A,?_⟩
      rw [← transpose_submatrix,det_transpose]
      have nz : Cap.magnitude (witness A) (order A) ≠ 0 := fun h ↦ odd (h.symm ▸ dvd_zero _)
      have cast : (((witness A).submatrix id (order A)).det : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp nz)
      rw [Int.cast_det] at cast
      exact cast
    rw [Binary.rowSpace,witness,eq]
    exact span
  exact fun h ↦ ⟨_,witness A,h.1,h.2.2⟩

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Masking coordinates and reversing a stacked row preserve total unimodularity -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Matrix
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ}

theorem maskColumns (h : B.IsTotallyUnimodular) (p : Fin n → Prop) [DecidablePred p] :
    (Matrix.of fun i j ↦ if p j then B i j else 0).IsTotallyUnimodular := by
  intro k f g hf hg
  by_cases keep : ∀ j, p (g j)
  · have eq : (Matrix.of fun i j ↦ if p j then B i j else 0).submatrix f g =
        B.submatrix f g := by
      ext i j
      simp [keep]
    rw [eq]
    exact h k f g hf hg
  obtain ⟨j, drop⟩ := not_forall.mp keep
  rw [det_eq_zero_of_column_eq_zero j (fun i ↦ by simp [drop])]
  exact ⟨0, rfl⟩

theorem maskRows (h : B.IsTotallyUnimodular) (p : Fin r → Prop) [DecidablePred p] :
    (Matrix.of fun i j ↦ if p i then B i j else 0).IsTotallyUnimodular :=
  (maskColumns h.transpose p).transpose

theorem masked :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ), B.IsTotallyUnimodular →
      ∀ S a b, (mask S a b B).IsTotallyUnimodular := by
  intro r n B h S a b
  exact maskColumns h (allowed S a b)

theorem stack_neg {x : Fin n → ℤ} (h : (stack B x).IsTotallyUnimodular) :
    (stack B (-x)).IsTotallyUnimodular := by
  let s : Fin (r+1) → ℤˣ := fun i ↦ if i = 0 then -1 else 1
  have eq : stack B (-x) = Matrix.of fun i j ↦
      (s i : ℤ) * stack B x i j * ((1 : ℤˣ) : ℤ) := by
    ext i j
    cases i using Fin.cases <;> simp [stack, s] <;> rfl
  rw [eq]
  exact Polyhedra.tu_signs h s (fun _ ↦ 1)

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Extending the pairwise sign ratios to row and column signs -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open scoped Classical

private theorem apply_signs {u v : ℤ} (hu : |u| = 1) (hv : |v| = 1) :
    v = u * ((if u * v = -1 then -1 else 1 : ℤˣ) : ℤ) := by
  have a : u = 1 ∨ u = -1 := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu
  have b : v = 1 ∨ v = -1 := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hv
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> decide

theorem pairSuffices_of (keep : (
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ), B.IsTotallyUnimodular →
      ∀ S a b, (mask S a b B).IsTotallyUnimodular)) (eq : (
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
      (x y : Fin n → ℤ), Signs S x → Signs S y → Local B S x → Local B S y →
      ∀ a ∈ S, ∀ b ∈ S, ∀ j, tail B S a j → touch B j b → x a * y a = x b * y b)) :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
      (x y : Fin n → ℤ), Signs S x → Signs S y → (stack B x).IsTotallyUnimodular →
      (Local B S y ↔ (stack B y).IsTotallyUnimodular) := by
  intro r n B S x y sx sy tu
  have lx : Local B S x := fun a _ b _ _ ↦ keep _ tu S a b
  refine ⟨?_,fun hy a _ b _ _ ↦ keep _ hy S a b⟩
  intro ly
  let mark (j : Fin n) := ∃ a ∈ S, x a * y a = -1 ∧ tail B S a j
  have marked (j) (hj : j ∈ S) : mark j ↔ x j * y j = -1 := by
    constructor
    · rintro ⟨a,_,neg,path⟩
      cases path with
      | refl => exact neg
      | tail _ h => exact (h.2 hj).elim
    exact fun neg ↦ ⟨j,hj,neg,.refl⟩
  have propagate (i j) (edge : touch B i j) (hi : mark i) : mark j := by
    obtain ⟨a,ha,neg,path⟩ := hi
    by_cases hj : j ∈ S
    · apply (marked j hj).mpr
      exact (eq B S x y sx sy lx ly a ha j hj i path edge).symm.trans neg
    exact ⟨a,ha,neg,Relation.ReflTransGen.tail path ⟨edge,hj⟩⟩
  let hit (i : Fin r) := ∃ j, B i j ≠ 0 ∧ mark j
  have at_entry (i j) (nz : B i j ≠ 0) : hit i ↔ mark j := by
    constructor
    · rintro ⟨k,hk,mk⟩
      exact propagate k j ⟨i,hk,nz⟩ mk
    exact fun mj ↦ ⟨j,nz,mj⟩
  let row : Fin (r+1) → ℤˣ := Fin.cons 1 (fun i ↦ if hit i then -1 else 1)
  let col := fun j ↦ if mark j then (-1 : ℤˣ) else 1
  have change : stack B y = Matrix.of fun i j ↦
      (row i : ℤ) * stack B x i j * (col j : ℤ) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      change y j = (row 0 : ℤ) * x j * (col j : ℤ)
      simp only [row,Fin.cons_zero,Units.val_one,one_mul]
      by_cases hj : j ∈ S
      · have hu : |x j| = 1 := by simpa [hj] using sx j
        have hv : |y j| = 1 := by simpa [hj] using sy j
        simpa only [col,marked j hj] using apply_signs hu hv
      have hu : x j = 0 := by simpa [hj] using sx j
      have hv : y j = 0 := by simpa [hj] using sy j
      simp [hu,hv]
    | succ i =>
      change B i j = (row i.succ : ℤ) * B i j * (col j : ℤ)
      simp only [row,Fin.cons_succ,col]
      by_cases zero : B i j = 0
      · simp [zero]
      simp only [at_entry i j zero]
      split <;> simp
  rw [change]
  exact Polyhedra.tu_signs tu row col

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Ratios of local signings along chains of unoccupied columns -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Matrix
open scoped Classical

variable {n : ℕ} {S : Finset (Fin n)} {x : Fin n → ℤ}

private theorem entry_zero (h : Signs S x) (i : Fin n) : x i = 0 ↔ i ∉ S := by
  have val := h i
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at val
    exact ⟨fun eq ↦ by simp [eq] at val,fun off ↦ (off hi).elim⟩
  rw [ite_eq_right hi] at val
  exact ⟨fun _ ↦ hi,fun _ ↦ val⟩

private theorem first {r : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (x : Fin n → ℤ) (j) :
    stack B x 0 j = x j := rfl

private theorem rest {r : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (x : Fin n → ℤ)
    (i : Fin r) (j) : stack B x i.succ j = B i j := rfl

private theorem scalar (v s t : ℤ) (ne : v ≠ 0) (eq : v = s * v * t) : s * t = 1 := by
  apply mul_left_cancel₀ ne
  rw [mul_one,← mul_assoc,mul_comm v s]
  exact eq.symm

theorem pairRatio :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
      (x y : Fin n → ℤ), Signs S x → Signs S y → Local B S x → Local B S y →
      ∀ a ∈ S, ∀ b ∈ S, ∀ j, tail B S a j → touch B j b → x a * y a = x b * y b := by
  intro r n B S x y sx sy lx ly a ha b hb j path last
  by_cases eq : a = b
  · rw [eq]
  have pat (i k) : mask S a b (stack B x) i k = 0 ↔ mask S a b (stack B y) i k = 0 := by
    cases i using Fin.cases with
    | zero =>
      by_cases hk : allowed S a b k <;> simp [mask,first,hk,entry_zero sx,entry_zero sy]
    | succ i => simp [mask,rest]
  obtain ⟨s,t,sign⟩ := Polyhedra.uniqueSigning _ _ _ _ (lx a ha b hb eq) (ly a ha b hb eq) pat
  have same {u v} (hu : allowed S a b u) (hv : allowed S a b v)
      (edge : touch B u v) : (t u : ℤ) = t v := by
    obtain ⟨i,left,right⟩ := edge
    have old (k) (hk : allowed S a b k) (nz : B i k ≠ 0) :
        (s i.succ : ℤ) * t k = 1 := by
      apply scalar (B i k) _ _ nz
      simpa [mask,rest,hk] using sign i.succ k
    exact mul_left_cancel₀ (s i.succ).ne_zero ((old u hu left).trans (old v hv right).symm)
  have start : allowed S a b a := Or.inr (Or.inl rfl)
  have stop : allowed S a b b := Or.inr (Or.inr rfl)
  have along (k) (p : tail B S a k) : allowed S a b k ∧ (t a : ℤ) = t k := by
    induction p with
    | refl => exact ⟨start,rfl⟩
    | tail _ edge ih =>
      exact ⟨Or.inl edge.2,ih.2.trans (same ih.1 (Or.inl edge.2) edge.1)⟩
  obtain ⟨ok,prev⟩ := along j path
  have finish := prev.trans (same ok stop last)
  have ratio (k) (hk : k ∈ S) (allowedK : allowed S a b k) :
      x k * y k = (s 0 : ℤ) * t k := by
    have top : y k = (s 0 : ℤ) * x k * t k := by
      simpa [first,mask,allowedK] using sign 0 k
    have abs := sx k
    rw [ite_eq_left hk] at abs
    rw [top]
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp abs with h|h <;> simp [h]
  rw [ratio a ha start,ratio b hb stop,finish]

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Relative signs on a masked pair of columns -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open scoped Classical

variable {n r : ℕ}

theorem signs_write (S : Finset (Fin n)) (v : Fin n → ZMod 2) : Signs S (write S v) := by
  intro j
  unfold write
  split_ifs <;> simp

theorem exists_write {S : Finset (Fin n)} {x : Fin n → ℤ} (h : Signs S x) :
    ∃ v, write S v = x := by
  refine ⟨fun j ↦ if x j = 1 then 0 else 1,?_⟩
  funext j
  by_cases hj : j ∈ S
  · have hx : |x j| = 1 := by simpa [hj] using h j
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hx with hp | hp <;> simp [write,hj,hp]
  have hx : x j = 0 := by simpa [hj] using h j
  simp [write,hj,hx]

private noncomputable def pairRow (S : Finset (Fin n)) (a b : Fin n) (v : Fin n → ZMod 2) :=
  fun j ↦ if allowed S a b j then write S v j else 0

private theorem mask_stack (S : Finset (Fin n)) (a b : Fin n)
    (B : Matrix (Fin r) (Fin n) ℤ) (v : Fin n → ZMod 2) :
    mask S a b (stack B (write S v)) = stack (mask S a b B) (pairRow S a b v) := by
  ext i j
  cases i using Fin.cases <;> rfl

private theorem pair_row (S : Finset (Fin n)) (a b : Fin n) (ne : a ≠ b)
    (v : Fin n → ZMod 2) :
    pairRow S a b (Pi.single b (v a + v b)) =
      if v a = 0 then pairRow S a b v else -pairRow S a b v := by
  have rule : ∀ u w : ZMod 2, (if u + w = 0 then (1 : ℤ) else -1) =
      if u = 0 then (if w = 0 then 1 else -1) else -(if w = 0 then 1 else -1) := by
    decide
  funext j
  rw [ite_apply]
  by_cases hj : j ∈ S
  · by_cases ja : j = a
    · subst j
      simp [pairRow,allowed,write,hj,ne]
      split <;> simp
    by_cases jb : j = b
    · subst j
      simpa [pairRow,allowed,write,hj] using rule (v a) (v b)
    simp [pairRow,allowed,hj,ja,jb]
  simp [pairRow,write,hj]

theorem relative :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
      (v : Fin n → ZMod 2), Local B S (write S v) ↔
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Test B S a b (v a + v b) := by
  intro r n B S v
  unfold Local Test trial
  refine forall_congr' fun a ↦ forall_congr' fun _ ↦ forall_congr' fun b ↦
    forall_congr' fun _ ↦ forall_congr' fun ne ↦ ?_
  rw [mask_stack,mask_stack,pair_row S a b ne]
  split
  · exact Iff.rfl
  exact ⟨stack_neg,fun h ↦ by simpa using stack_neg h⟩

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Assembling binary constraint rows from ordered sign tests -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open GroupSFM GroupSFM.Machine
open scoped Classical

private theorem entry_iff {n : ℕ} (S : Finset (Fin n)) (T : labels n)
    (a b : Fin n) (j : Fin (n+1)) :
    (obligation S T a b ∧ (j = a.succ ∨ j = b.succ ∨ j = 0 ∧ ¬ T a b 0)) ↔
      equation S T a b j ≠ 0 := by
  by_cases h : obligation S T a b
  · have ne := h.2.2.1
    cases j using Fin.cases with
    | zero => by_cases t : T a b 0 <;> simp [equation, h, t, eq_comm (a := (0 : Fin (n+1)))]
    | succ k =>
      by_cases ha : k = a
      · subst k
        simp [equation, h, ne]
      simp [equation, h, Pi.single_apply, ha]
  simp [equation, h]

private theorem rowCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {S : ∀ i, Finset (Fin (n i))} {T : ∀ i, labels (n i)} {a b : ∀ i, Fin (n i)}
    (mask : SP E (fun i ↦ .mask (S i))) (data : SP E (fun i ↦ results (T i)))
    (left : SP E (fun i ↦ .idx (a i).val)) (right : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ BinaryCode.vector (equation (S i) (T i) (a i) (b i))) := by
  have pair := (data.get left).get right
  have test := (pair.fst.conj pair.snd).neg
  have active := (mask.mem left).conj ((mask.mem right).conj ((left.eqFin right).neg.conj test))
  refine (mask.len.add (Run.one E)).vec fun D l j ↦ ?_
  have first := j.eqFin (j := fun i : Steps (fun w ↦ n w + 1) ↦ (a i.1).succ)
    ((left.pull l).add (Run.one D))
  have second := j.eqFin (j := fun i : Steps (fun w ↦ n w + 1) ↦ (b i.1).succ)
    ((right.pull l).add (Run.one D))
  have rhs := (j.eqFin (j := fun i : Steps (fun w ↦ n w + 1) ↦ (0 : Fin (n i.1 + 1)))
    (Run.zero D)).conj (pair.fst.neg.pull l)
  exact ((active.pull l).conj (first.disj (second.disj rhs))).iff fun i ↦
    entry_iff (S i.1) (T i.1) (a i.1) (b i.1) i.2

theorem equationsCode :
    open Finset Matrix Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Finset (Fin (n i))}
      {T : ∀ i, labels (n i)}, SP E (fun i ↦ marks (S i)) → SP E (fun i ↦ results (T i)) →
      SP E (fun i ↦ BinaryCode.matrix (equations (S i) (T i))) := by
  intro Ω E n S T mask data
  refine (mask.len.mul mask.len).vec fun _ l j ↦ ?_
  have width := mask.len.pull l
  exact rowCode (mask.pull l) (data.pull l) (width.unpackRow width j)
    (width.unpackVertex width j)

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Constructing the masked matrix for a relative sign test -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {S : ∀ i, Finset (Fin (n i))} {a b : ∀ i, Fin (n i)}

private theorem maskCode (data : SP E (fun i ↦ .integerMatrix (B i)))
    (support : SP E (fun i ↦ .mask (S i)))
    (left : SP E (fun i ↦ .idx (a i).val)) (right : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .integerMatrix (mask (S i) (a i) (b i) (B i))) := by
  refine data.len.vec fun _ l v ↦ (support.len.pull l).vector fun F k j ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) v
  have orig := (row.pull k).entry j
  have ok := ((support.pull (k.trans l)).mem j).neg.disj
    ((j.eqFin (left.pull (k.trans l))).disj (j.eqFin (right.pull (k.trans l))))
  refine (ok.ite orig (Run.zeroQ F)).congr fun i ↦ ?_
  simp only [mask,Matrix.of_apply,allowed]
  split <;> simp [*]

theorem trialCode :
    open Finset Matrix Module Function in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
      {S : ∀ i, Finset (Fin (n i))} {a b : ∀ i, Fin (n i)} (t : ZMod 2),
      SP E (fun i ↦ .integerMatrix (B i)) → SP E (fun i ↦ marks (S i)) →
      SP E (fun i ↦ .idx (a i).val) → SP E (fun i ↦ .idx (b i).val) →
      SP E (fun i ↦ .integerMatrix (trial (B i) (S i) (a i) (b i) t)) := by
  intro Ω E r n B S a b t data support left right
  change SP E (fun i ↦ .mask (S i)) at support
  have top : SP E (fun i ↦ .integerVector (write (S i) (Pi.single (b i) t))) := by
    refine support.len.vector fun F l j ↦ ?_
    have hit := (support.pull l).mem j
    have same := j.eqFin (right.pull l)
    by_cases hz : t = 0
    · refine (hit.ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
      by_cases h : i.2 ∈ S i.1 <;> simp [write,hz,h]
    refine (hit.ite (same.ite (Run.oneQ F).negQ (Run.oneQ F)) (Run.zeroQ F)).congr fun i ↦ ?_
    by_cases h : i.2 ∈ S i.1 <;> simp [write,h]
    by_cases g : i.2 = b i.1 <;> simp [g,hz]
  have stacked : SP E (fun i ↦ .integerMatrix (stack (B i) (write (S i) (Pi.single (b i) t)))) := by
    refine (data.prepend top).congr fun i ↦ congrArg (Value.vec _) ?_
    funext j
    cases j using Fin.cases <;> rfl
  exact maskCode stacked support left right

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Running the total unimodularity test from Paper II -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program

theorem testTU {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (width : Binary src (fun i ↦ .idx (n i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i))) :
    Binary src (fun i ↦ .bit (decide (A i).IsTotallyUnimodular)) := by
  obtain ⟨_,_,_,run⟩ := testingTotalUnimodularity
  have rows : Certificates.Act (binaryEnv src) (fun i ↦ .idx (r i)) :=
    Certificates.Act.len mat
  have bound := (indexBound rows).add (indexBound width)
  obtain ⟨z,code,hs⟩ := subroutine (width.pair mat) bound fun i ↦ run (A i)
  apply actCongr code
  intro i
  obtain ⟨b,hb,ok⟩ := hs i
  rw [hb]
  exact congrArg Value.bit (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact ok))

end GroupOptimization.DeltaModularIP.Shared.SignTable

end

/-! # Extending a partial signing by matching the signs of its earlier rows -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open Matrix
open scoped Classical

variable {r n : ℕ} {B C : Matrix (Fin r) (Fin n) ℤ}

private theorem row_signs (tu : C.IsTotallyUnimodular) (i : Fin r) :
    Signs (BinaryCode.nz ((C.map (Int.castRingHom (ZMod 2))) i)) (C i) := by
  intro j
  obtain ⟨s, hs⟩ := tu.apply i j
  have val : C i j = 0 ∨ C i j = 1 ∨ C i j = -1 := by
    rw [← hs]
    cases s <;> decide
  simp only [BinaryCode.nz, Matrix.map_apply]
  rcases val with h | h | h <;> simp [h]

private theorem same_zeros {S : Finset (Fin n)} {x : Fin n → ℤ}
    (h : Signs S x) (j : Fin n) : x j = 0 ↔ j ∉ S := by
  have entry := h j
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj] at entry
    exact ⟨fun hz ↦ by simp [hz] at entry, fun hn ↦ (hn hj).elim⟩
  rw [ite_eq_right hj] at entry
  exact ⟨fun _ ↦ hj, fun _ ↦ entry⟩

private def earlier (C : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) :=
  Matrix.of fun k j ↦ if k.val < i.val then C k j else 0

private theorem stack_earlier (tu : C.IsTotallyUnimodular) (i : Fin r) :
    (stack (earlier C i) (C i)).IsTotallyUnimodular := by
  let f : Fin (r+1) → Fin r := Fin.cons i id
  have eq : stack (earlier C i) (C i) =
      Matrix.of fun k j ↦ if k.val ≤ i.val then (C.submatrix f id) k j else 0 := by
    ext k j
    cases k using Fin.cases with
    | zero =>
      rw [Matrix.of_apply, Fin.val_zero, ite_eq_left (Nat.zero_le i.val)]
      rfl
    | succ k =>
      change (if k.val < i.val then C k j else 0) =
        (if k.val + 1 ≤ i.val then C k j else 0)
      rfl
  rw [eq]
  exact maskRows (tu.submatrix f id) (fun k ↦ k.val ≤ i.val)

theorem canExtend :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Matrix (Fin r) (Fin n) ℤ)
      (i : Fin r), Signable A → Matches A B i.val → B.IsTotallyUnimodular →
      ∃ x, Signs (BinaryCode.nz (A i)) x ∧ (stack B x).IsTotallyUnimodular := by
  rintro r n A B i ⟨C, tu, rfl⟩ fit good
  have pattern (k j) : earlier C i k j = 0 ↔ B k j = 0 := by
    rw [same_zeros (fit k) j]
    by_cases lt : k.val < i.val
    · simpa only [earlier, Matrix.of_apply, ite_eq_left lt] using same_zeros (row_signs tu k) j
    rw [earlier, Matrix.of_apply, ite_eq_right lt, ite_eq_right lt]
    simp
  have old : (earlier C i).IsTotallyUnimodular :=
    maskRows tu (fun k ↦ k.val < i.val)
  obtain ⟨s,t,sign⟩ := Polyhedra.uniqueSigning _ _ _ _ old good pattern
  let x := fun j ↦ C i j * (t j : ℤ)
  refine ⟨x, ?_, ?_⟩
  · intro j
    rcases Int.isUnit_iff.mp (t j).isUnit with eq | eq <;>
      simpa [x, eq] using row_signs tu i j
  let u : Fin (r+1) → ℤˣ := Fin.cons 1 s
  have eq : stack B x = Matrix.of fun k j ↦
      (u k : ℤ) * stack (earlier C i) (C i) k j * t j := by
    ext k j
    cases k using Fin.cases with
    | zero => exact (congrArg (fun a : ℤ ↦ a * t j) (one_mul (C i j))).symm
    | succ k => exact sign k j
  rw [eq]
  exact Polyhedra.tu_signs (stack_earlier tu i) u t

end GroupOptimization.DeltaModularIP.Shared.SignTable

/-! # Input and intermediate storage bounds for signing a binary matrix -/

namespace GroupOptimization.DeltaModularIP.Shared.SignTable

open GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {N r n : Ω → ℕ}

theorem ternaryTime {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (rows : Time N r) (cols : Time N n) (bound : ∀ i j k, |B i j k| ≤ 1) :
    Time N (fun i ↦ size (.integerMatrix (B i))) := by
  have row := (cols.add cols).add (.const 1)
  have words : Time N (fun i ↦ (Value.integerMatrix (B i)).words) := by
    simp only [Value.integerMatrix, Value.words, Value.integerVector, Value.rats_words,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((rows.mul row).add rows).add (.const 1)
  refine words.add ((Small.const 3).mono fun i ↦ ?_)
  refine Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ ?_
  obtain ⟨lo, hi⟩ := abs_le.mp (bound i j k)
  have val : B i j k = 0 ∨ B i j k = 1 ∨ B i j k = -1 := by omega
  rcases val with h | h | h <;> rw [h] <;> decide

theorem sourceTime {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    (rows : Time N r) (cols : Time N n) :
    Time N (fun i ↦ size (source (A i))) := by
  have row := (cols.add cols).add (.const 1)
  have words : Time N (fun i ↦ (BinaryCode.matrix (A i)).words) := by
    simp only [BinaryCode.matrix, BinaryCode.vector, Value.words, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact ((rows.mul row).add rows).add (.const 1)
  have mat : Time N (fun i ↦ size (BinaryCode.matrix (A i))) :=
    words.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
  have dim : Time N (fun i ↦ size (.idx (n i))) := (cols.add (.const 1)).add (.const 0)
  have data := (dim.add mat).add (.const 1)
  refine (((Small.const (size (.pair (.idx 1) (.rat 1)))).add data).add (.const 1)).mono fun i ↦ ?_
  exact (size_pair ..).trans (Nat.add_le_add_right (Nat.add_le_add_left (size_pair ..) _) _)

end GroupOptimization.DeltaModularIP.Shared.SignTable
