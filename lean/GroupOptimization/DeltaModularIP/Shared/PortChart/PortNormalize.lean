import GroupOptimization.DeltaModularIP.Shared.Mark.Bond
import GroupOptimization.DeltaModularIP.Shared.PortMap.PortReader
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignRegular

/-! # Binary charts on a private block with two padded channels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

variable {E : Type} {r : ℕ} {Q P : Submodule ℚ (E → ℚ)}

abbrev Bin := ZMod 2
abbrev Space (E : Type) := Submodule Bin (E → Bin)

structure Table (E : Type) (r : ℕ) (K : Type) where
  T : Matrix (Fin r) E K
  a : E → K
  b : E → K

namespace Table

variable {K : Type}

def mat (A : Table E r K) : Matrix (Fin (r+2)) E K :=
  Matrix.of (Fin.cons A.a (Fin.cons A.b A.T))

def extended [Zero K] [One K] (A : Table E r K) : Matrix (Fin (r+2)) (E ⊕ Fin 3) K :=
  A.mat.fromCols (Matrix.of (Fin.cons ![1,0,1] (Fin.cons ![0,1,1] (fun _ : Fin r ↦ 0))))

def valid (A : Table E r Bin) :=
  (∃ J : Fin r → E, A.T.submatrix id J = 1 ∧ (∀ i, A.a (J i) = 0) ∧ ∀ i, A.b (J i) = 0) ∧
    (A.a = 0 → A.b = 0) ∧ (A.a = A.b → A.b = 0)

def reduce (A : Table E r ℤ) : Table E r Bin :=
  ⟨A.T.map (Int.castRingHom Bin),fun j ↦ (A.a j : Bin),fun j ↦ (A.b j : Bin)⟩

def alter (A : Table E r ℤ) (X : Set E) : Table E r ℤ :=
  ⟨Matrix.of fun i j ↦ if j ∈ X then -A.T i j else A.T i j,
    fun j ↦ if j ∈ X then -A.a j else A.a j,
    fun j ↦ if j ∈ X then -A.b j else A.b j⟩

def spans (A : Table E r Bin) (U V : Space E) :=
  Submodule.span Bin (Set.range A.T.row) = U ∧ Submodule.span Bin (Set.range A.mat.row) = V

def lifts (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ)) :=
  Cap.rowSpace A.T = Q ∧ Cap.rowSpace A.mat = P

def proper [Fintype E] (A : Table E r ℤ) :=
  Given A.T A.a A.b (0 : Fin 0 → ℚ) 0 ∧ linked (dual (Cap.rowSpace A.T))

def signed (A : Table E r ℤ) := A.extended.IsTotallyUnimodular

end Table

variable [Fintype E]

def cleanPair (Q P : Submodule ℚ (E → ℚ)) :=
  Q ≤ P ∧ Cap.rho Q = 1 ∧ Cap.rho P = 1 ∧ linked (dual Q)

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! # Signing a binary table while fixing the triangular ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

variable {E : Type} {r : ℕ} {Q P : Submodule ℚ (E → ℚ)}

def supported (A : Table E r Bin) := Regular (Submodule.span Bin (Set.range A.extended.row))

/-- Normalize the two channel rows using their signs at the sum port.
The axis columns can then be flipped independently. -/
def normalize (T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ) : Table E r ℤ :=
  ⟨T.submatrix (fun i ↦ i.succ.succ) Sum.inl,
    fun j ↦ T 0 (.inr 2) * T 0 (.inl j),
    fun j ↦ T 1 (.inr 2) * T 1 (.inl j)⟩

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! # Fixing the signs of the three triangular port columns -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Matrix

variable {E : Type} {r : ℕ} {A : Table E r Bin}
    {T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ}

private theorem reduce_normalized (eq : T.map (Int.castRingHom Bin) = A.extended) :
    (normalize T).reduce = A := by
  have entry (i j) : (T i j : Bin) = A.extended i j := congrArg (fun M ↦ M i j) eq
  have first : (T 0 (.inr 2) : Bin) = 1 := entry 0 (.inr 2)
  have second : (T 1 (.inr 2) : Bin) = 1 := entry 1 (.inr 2)
  unfold Table.reduce
  conv_rhs => change Table.mk A.T A.a A.b
  congr 1
  · exact Matrix.ext fun i j ↦ entry i.succ.succ (.inl j)
  · funext j
    change ((T 0 (.inr 2) * T 0 (.inl j) : ℤ) : Bin) = _
    rw [Int.cast_mul,first,one_mul]
    exact entry 0 (.inl j)
  funext j
  change ((T 1 (.inr 2) * T 1 (.inl j) : ℤ) : Bin) = _
  rw [Int.cast_mul,second,one_mul]
  exact entry 1 (.inl j)

private theorem square (u : ℤˣ) : (u : ℤ) * u = 1 := by
  rcases Int.isUnit_iff.mp u.isUnit with h|h <;> rw [h] <;> decide

theorem normalize_ok :
    open Finset Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin)
      (T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ), T.IsTotallyUnimodular →
      T.map (Int.castRingHom Bin) = A.extended → (normalize T).signed ∧ (normalize T).reduce = A := by
  intro E _ r A T tu eq
  refine ⟨?_,reduce_normalized eq⟩
  have zero (i j) (h : A.extended i j = 0) : T i j = 0 := by
    have e : (T i j : Bin) = 0 := (congrArg (fun M ↦ M i j) eq).trans h
    obtain ⟨s,hs⟩ := tu.apply i j
    rw [← hs] at e ⊢
    revert e
    cases s <;> decide
  have unit (i j) (h : A.extended i j = 1) : IsUnit (T i j) := by
    have e : (T i j : Bin) = 1 := (congrArg (fun M ↦ M i j) eq).trans h
    obtain ⟨s,hs⟩ := tu.apply i j
    rw [← hs] at e ⊢
    rw [Int.isUnit_iff]
    revert e
    cases s <;> decide
  obtain ⟨u,hu⟩ := unit 0 (.inr 2) rfl
  obtain ⟨v,hv⟩ := unit 1 (.inr 2) rfl
  obtain ⟨a,ha⟩ := unit 0 (.inr 0) rfl
  obtain ⟨b,hb⟩ := unit 1 (.inr 1) rfl
  let row : Fin (r+2) → ℤˣ := Fin.cons u (Fin.cons v (fun _ : Fin r ↦ 1))
  let col : E ⊕ Fin 3 → ℤˣ := Sum.elim (fun _ ↦ 1) ![u*a,v*b,1]
  have signs : (normalize T).extended =
      Matrix.of (fun i j ↦ (row i : ℤ) * T i j * (col j : ℤ)) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j with
      | inl j => exact (congrArg (· * T 0 (.inl j)) hu.symm).trans (mul_one _).symm
      | inr j =>
        fin_cases j
        · change 1 = (u : ℤ) * T 0 (.inr 0) * ((u*a : ℤˣ) : ℤ)
          rw [← ha]
          exact (square (u*a)).symm
        · change 0 = (u : ℤ) * T 0 (.inr 1) * _
          rw [zero 0 (.inr 1) rfl,mul_zero,zero_mul]
        · change 1 = (u : ℤ) * T 0 (.inr 2) * 1
          rw [← hu,square,mul_one]
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j with
        | inl j => exact (congrArg (· * T 1 (.inl j)) hv.symm).trans (mul_one _).symm
        | inr j =>
          fin_cases j
          · change 0 = (v : ℤ) * T 1 (.inr 0) * _
            rw [zero 1 (.inr 0) rfl,mul_zero,zero_mul]
          · change 1 = (v : ℤ) * T 1 (.inr 1) * ((v*b : ℤˣ) : ℤ)
            rw [← hb]
            exact (square (v*b)).symm
          · change 1 = (v : ℤ) * T 1 (.inr 2) * 1
            rw [← hv,square,mul_one]
      | succ i =>
        cases j with
        | inl j =>
          change T i.succ.succ (.inl j) = 1 * T i.succ.succ (.inl j) * 1
          rw [one_mul,mul_one]
        | inr j =>
          change 0 = 1 * T i.succ.succ (.inr j) * _
          rw [zero i.succ.succ (.inr j) rfl,mul_zero,zero_mul]
  rw [Table.signed,signs]
  exact Polyhedra.tu_signs tu row col

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Three binary marker coordinates on a wing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

variable {E : Type} {r : ℕ} {Q P : Submodule ℚ (E → ℚ)}

abbrev Triple := Fin 3 → Bin

def even (v : Triple) := v 2 = v 0 + v 1

structure Marks (U V : Space E) (W : Space (E ⊕ Fin 3)) : Prop where
  reg : Regular W
  sum : ∀ w ∈ W, even (w ∘ Sum.inr)
  all : ∀ z, z ∈ V ↔ ∃ t : Triple, Sum.elim z t ∈ W
  fiber : ∀ z, z ∈ U ↔ Sum.elim z 0 ∈ W

def tagged (U V : Space E) := ∃ W, Marks U V W

def adapt (a b : Triple) : Space (Fin 3 ⊕ Fin 3) :=
  Submodule.span Bin {Sum.elim a ![1,0,1],Sum.elim b ![0,1,1]}

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! # Private and residual coordinate bases -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode

variable {q p n : ℕ}

abbrev Data (r n : ℕ) := Matrix (Fin r) (Fin n) Bin

def extra (A : Data q n) (B : Data p n) : Data p n :=
  Matrix.of fun i ↦ residual (table A) (B i)

def axis (B : Data p n) (i : ℕ) : Fin n → Bin :=
  if h : i < p then B ⟨i,h⟩ else 0

def makeTable (A : Data q n) (B : Data p n) : Table (Fin n) (keys A).card Bin :=
  let D := basis (extra A B)
  ⟨basis A,axis D 0,axis D 1⟩

def encoded (T : Table (Fin n) p Bin) :=
  Value.pair (matrix T.T) (.pair (vector T.a) (vector T.b))

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! # Computing integral private blocks on numbered labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode

variable {n r : ℕ}

def orderCols (A : Table (Fin n) r Bin) := A.extended.submatrix id finSumFinEquiv.symm

def signTable (A : Table (Fin n) r Bin) :=
  normalize ((SignTable.signed (orderCols A)).submatrix id finSumFinEquiv)

def integral (A : Table (Fin n) r ℤ) :=
  Value.pair (.integerMatrix A.T) (.pair (.integerVector A.a) (.integerVector A.b))

def boardData (B : Board (Fin n) r) :=
  Value.pair (integral ⟨B.T,B.a,B.b⟩) (.pair (.integerVector B.x) (.integerVector B.y))

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! # Computing a complete private block from its two rational spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {r n : ℕ}

def realizes (B : Board (Fin n) r) (Q P : Submodule ℚ (Fin n → ℚ)) :=
  B.Valid ∧ spanRows ℚ B.T = Q ∧ spanRows ℚ (twin B.T B.a B.b) = P

def ready (Q P : Submodule ℚ (Fin n → ℚ)) :=
  cleanPair Q P ∧ tagged (modTwo Q) (modTwo P)

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart.ReadersProof

open Matrix PortSign PortMinor PortMap
open scoped Classical

variable {p r n : ℕ}

private theorem padding {A : Matrix (Fin r) (Fin n) ℤ} {H : Matrix (Fin p) (Fin n) ℤ}
    (tu : H.IsTotallyUnimodular) (rows : ∀ i, A i = 0 ∨ ∃ j, A i = H j) :
    A.IsTotallyUnimodular := by
  intro k f g _ _
  by_cases h : ∃ i, A (f i) = 0
  · obtain ⟨i,hi⟩ := h
    rw [det_eq_zero_of_row_eq_zero i (fun j ↦ congrFun hi (g j))]
    exact ⟨0,rfl⟩
  choose u hu using fun i ↦ (rows (f i)).resolve_left (fun e ↦ h ⟨i,e⟩)
  have eq : A.submatrix f g = H.submatrix u g := by
    ext i j
    exact congrFun (hu i) (g j)
  rw [eq]
  exact (isTotallyUnimodular_iff_fintype _).mp tu _ u g

private theorem tuTwin {T : Matrix (Fin r) (Fin n) ℤ} {a b : Fin n → ℤ}
    {x y : Fin 0 → ℚ} (given : Given T a b x y) :
    (twin T a b).IsTotallyUnimodular := by
  cases given with
  | none tu _ =>
    apply padding tu
    intro i
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ j => cases j using Fin.cases with
      | zero => exact .inl rfl
      | succ k => exact .inr ⟨k,rfl⟩
  | edge a u tu _ =>
    apply padding tu
    intro i
    cases i using Fin.cases with
    | zero => exact .inr ⟨0,rfl⟩
    | succ j => cases j using Fin.cases with
      | zero => exact .inl rfl
      | succ k => exact .inr ⟨k.succ,rfl⟩
  | pair _ _ _ _ tu _ => exact tu.submatrix id Sum.inl

theorem tu {A : Table (Fin n) r ℤ} (h : A.proper) :
    A.mat.IsTotallyUnimodular := tuTwin h.1

def target (a : Fin n → ℤ) (j : Fin (r+2)) : Fin (r+2) → ℤ :=
  if a = 0 then 0 else Pi.single j 1

abbrev good (A : Table (Fin n) r ℤ) (x y : Fin n → ℤ) :=
  Board.Valid (⟨A.T,A.a,A.b,x,y⟩ : Board (Fin n) r)

variable {A : Table (Fin n) r ℤ} {x y : Fin n → ℤ}

theorem goals (h : good A x y) :
    A.mat *ᵥ x = target A.a 0 ∧ A.mat *ᵥ y = target A.b (Fin.succ 0) := by
  have left : A.a ⬝ᵥ x = if A.a = 0 then 0 else 1 := by
    split
    · next e => rw [e, zero_dotProduct]
    next e => exact h.left.resolve_left (fun he ↦ e he.1)
  have right : A.b ⬝ᵥ y = if A.b = 0 then 0 else 1 := by
    split
    · next e => rw [e, zero_dotProduct]
    next e => exact h.right.resolve_left (fun he ↦ e he.1)
  suffices ∀ i, (A.mat *ᵥ x) i = target A.a 0 i ∧
      (A.mat *ᵥ y) i = target A.b (Fin.succ 0) i from
    ⟨funext fun i ↦ (this i).1, funext fun i ↦ (this i).2⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change A.a ⬝ᵥ x = _ ∧ A.a ⬝ᵥ y = _
    rw [left,show A.a ⬝ᵥ y = 0 from h.apart.2]
    simp [target, ite_apply]
  | succ j => cases j using Fin.cases with
    | zero =>
      change A.b ⬝ᵥ x = _ ∧ A.b ⬝ᵥ y = _
      rw [right,show A.b ⬝ᵥ x = 0 from h.apart.1]
      simp [target, ite_apply]
    | succ k =>
      rw [show (A.mat *ᵥ x) k.succ.succ = 0 from congrFun h.kerX k,
          show (A.mat *ᵥ y) k.succ.succ = 0 from congrFun h.kerY k]
      simp [target, ite_apply, Pi.single_apply]
      intro _
      change k.succ.succ ≠ Fin.succ 0
      exact fun e ↦ Fin.succ_ne_zero k (Fin.succ_injective _ e)

theorem rebuild {u v : Fin n → ℤ} (h : good A x y)
    (hu : A.mat *ᵥ u = target A.a 0 ∧ (target A.a (0 : Fin (r+2)) = 0 → u = 0))
    (hv : A.mat *ᵥ v = target A.b (Fin.succ 0) ∧
      (target A.b (Fin.succ 0 : Fin (r+2)) = 0 → v = 0)) : good A u v := by
  have eq := hu.1.trans (goals h).1.symm
  have eq' := hv.1.trans (goals h).2.symm
  refine ⟨h.linked,h.model,funext fun j ↦ (congrFun eq j.succ.succ).trans (congrFun h.kerX j),
    funext fun j ↦ (congrFun eq' j.succ.succ).trans (congrFun h.kerY j),
    ⟨(congrFun eq (Fin.succ 0)).trans h.apart.1,(congrFun eq' 0).trans h.apart.2⟩,?_,?_⟩
  · rcases h.left with ⟨a,_⟩ | a
    · exact .inl ⟨a, hu.2 (ite_eq_left a)⟩
    exact .inr ((congrFun eq 0).trans a)
  rcases h.right with ⟨b,_⟩ | b
  · exact .inl ⟨b,hv.2 (ite_eq_left b)⟩
  exact .inr ((congrFun eq' (Fin.succ 0)).trans b)

end GroupOptimization.DeltaModularIP.Shared.PortChart.ReadersProof

end

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix

variable {E : Type} {r : ℕ}

theorem mem_mat (A : Table E r Bin) (x : E → Bin) :
    x ∈ Submodule.span Bin (Set.range A.mat.row) ↔
      ∃ s t : Bin, x - (s • A.a + t • A.b) ∈ Submodule.span Bin (Set.range A.T.row) := by
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨c 0, c (Fin.succ 0), fun i ↦ c i.succ.succ, ?_⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change _ = c 0 • A.a + (c (Fin.succ 0) • A.b + ∑ i, c i.succ.succ • A.T.row i) - _
    rw [← add_assoc, add_sub_cancel_left]
  rintro ⟨s,t,c,hc⟩
  refine ⟨Fin.cons s (Fin.cons t c), ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change s • A.a + (t • A.b + ∑ i, c i • A.T.row i) = x
  rw [hc, ← add_assoc, add_sub_cancel]

private theorem padded (T : Matrix (Fin r) E Bin) (w : E ⊕ Fin 3 → Bin) :
    w ∈ Submodule.span Bin (Set.range (T.fromCols 0).row) ↔
      w ∘ Sum.inl ∈ Submodule.span Bin (Set.range T.row) ∧ ∀ i, w (.inr i) = 0 := by
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨⟨c, ?_⟩, ?_⟩
    · funext i
      simp
    intro i
    simp
  rintro ⟨⟨c,hc⟩, hz⟩
  refine ⟨c, ?_⟩
  funext i
  cases i with
  | inl j => simpa [sum_apply] using congrFun hc j
  | inr j => simp [hz]

theorem describe :
    open Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    ∀ {E : Type} {r : ℕ} (A : Table E r Bin) (w : E ⊕ Fin 3 → Bin),
      w ∈ Submodule.span Bin (Set.range A.extended.row) ↔ even (w ∘ Sum.inr) ∧
        w ∘ Sum.inl - (w (.inr 0) • A.a + w (.inr 1) • A.b) ∈
          Submodule.span Bin (Set.range A.T.row) := by
  intro E r A w
  let B : Table (E ⊕ Fin 3) r Bin :=
    ⟨A.T.fromCols 0, Sum.elim A.a ![1,0,1], Sum.elim A.b ![0,1,1]⟩
  have eq : A.extended = B.mat := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j <;> rfl
    | succ i => cases i using Fin.cases <;> cases j <;> rfl
  rw [eq, mem_mat]
  simp only [B, padded]
  constructor
  · rintro ⟨s,t,h,hz⟩
    have h0 : w (.inr 0) = s := by simpa [sub_eq_zero] using hz 0
    have h1 : w (.inr 1) = t := by simpa [sub_eq_zero] using hz 1
    subst s t
    exact ⟨by simpa [even, sub_eq_zero] using hz 2, h⟩
  rintro ⟨he,h⟩
  refine ⟨w (.inr 0), w (.inr 1), h, ?_⟩
  change w (.inr 2) = w (.inr 0) + w (.inr 1) at he
  intro i
  fin_cases i <;> simp [he]

end GroupOptimization.DeltaModularIP.Shared.PortChart

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Binary PortMinor PortSign Saturation

variable {E : Type} {r : ℕ}

private theorem rational [Fintype E] {T : Matrix (Fin r) E ℤ} (tu : T.IsTotallyUnimodular)
    (h : LinearIndependent Bin (T.map (Int.castRingHom Bin)).row) :
    LinearIndependent ℚ (rat T).row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
  change _ = finrank ℚ (Cap.rowSpace T)
  rw [← finrank_modTwo, (tu_lift tu).2, Binary.rowSpace, finrank_span_eq_card h]

private theorem zero_row {U : Matrix (Fin r) E ℤ} (tu : U.IsTotallyUnimodular)
    {i : Fin r} (h : (U.map (Int.castRingHom Bin)).row i = 0) : U.row i = 0 := by
  funext j
  have eq : (U i j : Bin) = 0 := congrFun h j
  change U i j = 0
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [← hs] at eq ⊢
  cases s <;> revert eq <;> decide

private theorem tail {B : Table E r Bin} (v : B.valid)
    (x y : Bin) (c : Fin r → Bin)
    (h : x • B.a + (y • B.b + ∑ i, c i • B.T.row i) = 0) : ∀ j, c j = 0 := by
  obtain ⟨J, piv, ha, hb⟩ := v.1
  have entry (i j : Fin r) : B.T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) piv
  intro j
  simpa [ha, hb, sum_apply, entry] using congrFun h (J j)

private theorem both {B : Table E r Bin} (v : B.valid) (hb : B.b ≠ 0)
    (x y : Bin) (h : x • B.a + y • B.b = 0) : x = 0 ∧ y = 0 := by
  have cases2 : ∀ z : Bin, z = 0 ∨ z = 1 := by decide
  rcases cases2 x with rfl | rfl <;> rcases cases2 y with rfl | rfl
  · exact ⟨rfl,rfl⟩
  · exact (hb (by simpa using h)).elim
  · exact (hb (v.2.1 (by simpa using h))).elim
  apply (hb (v.2.2 _)).elim
  rw [one_smul, one_smul] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (funext fun i ↦ CharTwo.neg_eq (B.b i))

private theorem edgeTU {A : Table E r ℤ} (tu : A.signed) :
    (PortSign.append A.T A.a).IsTotallyUnimodular := by
  let f : Fin (r+1) → Fin (r+2) := Fin.cons 0 (fun i ↦ i.succ.succ)
  have eq : A.extended.submatrix f Sum.inl = PortSign.append A.T A.a := by
    ext i j
    cases i using Fin.cases <;> rfl
  exact eq ▸ tu.submatrix f Sum.inl

theorem full :
    open Function in
    open PortMap in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ),
      A.signed → A.reduce.valid → linked (dual (Cap.rowSpace A.T)) → A.proper := by
  intro E _ r A tu valid linked
  refine ⟨?_, linked⟩
  have basic : A.T.IsTotallyUnimodular :=
    tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl
  have mat : A.mat.IsTotallyUnimodular := tu.submatrix id Sum.inl
  by_cases ha : A.reduce.a = 0
  · have a : A.a = 0 := zero_row mat (i := 0) ha
    have b : A.b = 0 := zero_row mat (i := Fin.succ 0) (valid.2.1 ha)
    rw [a,b]
    refine .none basic (rational basic (Fintype.linearIndependent_iff.mpr ?_))
    intro c h
    exact tail valid 0 0 c (by rw [zero_smul, zero_smul, zero_add, zero_add]; exact h)
  by_cases hb : A.reduce.b = 0
  · have b : A.b = 0 := zero_row mat (i := Fin.succ 0) hb
    rw [b]
    refine .edge _ _ (edgeTU tu) (rational (edgeTU tu) (Fintype.linearIndependent_iff.mpr ?_))
    intro c h
    rw [Fin.sum_univ_succ] at h
    change c 0 • A.reduce.a + ∑ i, c i.succ • A.reduce.T.row i = 0 at h
    have off := tail valid (c 0) 0 (fun i ↦ c i.succ) (by simpa using h)
    intro i
    cases i using Fin.cases with
    | succ j => exact off j
    | zero =>
      simp [off] at h
      exact h.resolve_right ha
  refine .pair _ _ _ _ tu (rational mat (Fintype.linearIndependent_iff.mpr ?_))
  intro c h
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
  change c 0 • A.reduce.a + (c (Fin.succ 0) • A.reduce.b +
    ∑ i, c i.succ.succ • A.reduce.T.row i) = 0 at h
  have off := tail valid _ _ (fun i ↦ c i.succ.succ) h
  have top := both valid hb (c 0) (c (Fin.succ 0)) (by simpa [off] using h)
  intro i
  cases i using Fin.cases with
  | zero => exact top.1
  | succ j => cases j using Fin.cases with
    | zero => exact top.2
    | succ k => exact off k

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Matching even triples without a surjectivity condition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open Binary.Glue Replication

theorem join :
    ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (V : Space F)
      (a : Fin 3 → E) (b : Fin 3 → F), Regular U → Regular V →
      (∀ x ∈ U, even (x ∘ a)) → (∀ x ∈ V, even (x ∘ b)) →
      Regular (matching U V a b) := by
  intro E F _ _ U V a b reg reg' sum sum'
  have eq : matching U V a b = matching U V (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
    ext z
    rw [mem_matching,mem_matching]
    refine ⟨fun h ↦ ⟨h.1,fun i ↦ h.2 i.castSucc⟩,fun h ↦ ⟨h.1,fun j ↦ ?_⟩⟩
    obtain ⟨left,right⟩ := mem_directSum.mp h.1
    fin_cases j
    · exact h.2 0
    · exact h.2 1
    exact (sum _ left).trans ((congrArg₂ (· + ·) (h.2 0) (h.2 1)).trans (sum' _ right).symm)
  rw [eq]
  obtain ⟨r,A,tu,rfl⟩ := reg
  obtain ⟨s,B,tv,rfl⟩ := reg'
  obtain ⟨_,u⟩ := compatible_of_relation tu (a := a) sum
  obtain ⟨_,v⟩ := compatible_of_relation tv (a := b) sum'
  exact regular_matching tu tv u v

theorem even_combo {a b : Triple} (ha : even a) (hb : even b) (x y : Bin) :
    even (x • a + y • b) := by
  simp only [even,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [ha,hb]
  ring

theorem plugOf (ad : (
    ∀ a b : Triple, Regular (adapt a b) ∧
      ∀ w, w ∈ adapt a b ↔ even (w ∘ Sum.inr) ∧
        w ∘ Sum.inl = w (.inr 0) • a + w (.inr 1) • b)) :
    ∀ {E : Type} [Fintype E] (W : Space (E ⊕ Fin 3)) (a b : Triple),
      Regular W → (∀ w ∈ W, even (w ∘ Sum.inr)) → even a → even b →
      ∃ Z : Space (E ⊕ Fin 3), Regular Z ∧ ∀ z,
        z ∈ Z ↔ even (z ∘ Sum.inr) ∧
          Sum.elim (z ∘ Sum.inl) (z (.inr 0) • a + z (.inr 1) • b) ∈ W := by
  intro E _ W a b reg sum ha hb
  obtain ⟨small,mem⟩ := ad a b
  have add (u) (hu : u ∈ adapt a b) : even (u ∘ Sum.inl) := by
    rw [((mem u).mp hu).2]
    exact even_combo ha hb _ _
  have joined := join _ _ Sum.inl Sum.inr small reg add sum
  refine ⟨_,Replication.regular (Mark.Star.output E) joined,?_⟩
  intro z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨words,eq⟩ := mem_matching.mp hw
    obtain ⟨left,right⟩ := mem_directSum.mp words
    obtain ⟨parity,tag⟩ := (mem _).mp left
    refine ⟨parity,?_⟩
    have same : Sum.elim (w ∘ Sum.inr ∘ Sum.inl)
        (w (.inl (.inr 0)) • a + w (.inl (.inr 1)) • b) = w ∘ Sum.inr := by
      funext i
      cases i with
      | inl => rfl
      | inr j => exact (congrFun tag j).symm.trans (eq j)
    exact same.symm ▸ right
  rintro ⟨parity,hw⟩
  let tag := z (.inr 0) • a + z (.inr 1) • b
  let f := Sum.elim tag (z ∘ Sum.inr)
  let w := Sum.elim (z ∘ Sum.inl) tag
  have left : f ∈ adapt a b := (mem _).mpr ⟨parity,rfl⟩
  refine ⟨Sum.elim f w,mem_matching.mpr ⟨mem_directSum.mpr ⟨left,hw⟩,fun _ ↦ rfl⟩,?_⟩
  funext i
  cases i <;> rfl

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

/-! Two binary generators lift to two integral rows. Every two-row
minor is the difference of two products of bits. -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Matrix Binary

private theorem twoRows {E : Type} (u v : E → Bin) :
    Regular (Submodule.span Bin {u,v}) := by
  let M : Matrix (Fin 2) E Bin := Matrix.of ![u,v]
  let A : Matrix (Fin 2) E ℤ := M.map fun x ↦ (x.val : ℤ)
  have bit (i j) : A i j = 0 ∨ A i j = 1 :=
    (by decide : ∀ x : Bin, (x.val : ℤ) = 0 ∨ (x.val : ℤ) = 1) (M i j)
  have prod (i j k l) : A i j * A k l = 0 ∨ A i j * A k l = 1 := by
    rcases bit i j with h | h <;> simp [h, bit k l]
  have red : A.map (Int.castRingHom Bin) = M := by
    ext i j
    simp [A]
  refine ⟨2, A, ?_, ?_⟩
  · intro k f g hf _
    have size : k ≤ 2 := by simpa using Fintype.card_le_of_injective f hf
    rw [Polyhedra.sign_iff_abs_le]
    interval_cases k
    · simp [det_fin_zero]
    · rw [det_fin_one, submatrix_apply]
      rcases bit (f 0) (g 0) with h | h <;> simp [h]
    · rw [det_fin_two, abs_le]
      simp only [submatrix_apply]
      have d := prod (f 0) (g 0) (f 1) (g 1)
      have c := prod (f 0) (g 1) (f 1) (g 0)
      omega
  rw [Binary.rowSpace, red]
  apply congrArg (Submodule.span Bin)
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl | rfl)
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem adapter :
    open Finset Module Function in
    open PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    ∀ a b : Triple, Regular (adapt a b) ∧
      ∀ w, w ∈ adapt a b ↔ even (w ∘ Sum.inr) ∧
        w ∘ Sum.inl = w (.inr 0) • a + w (.inr 1) • b := by
  intro a b
  refine ⟨twoRows _ _, fun w ↦ ?_⟩
  rw [adapt, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x,y,rfl⟩
    constructor
    · simp [even]
    funext j
    simp
  rintro ⟨h,eq⟩
  refine ⟨w (.inr 0), w (.inr 1), ?_⟩
  funext j
  cases j with
  | inl j => exact (congrFun eq j).symm
  | inr j =>
    change w (.inr 2) = w (.inr 0) + w (.inr 1) at h
    fin_cases j <;> simp [h]

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # A common choice of signs on the private labels -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Matrix PortSign
open scoped Classical

variable {E : Type} {r : ℕ}

private theorem signed_rows {A B : Matrix (Fin r) E ℤ} {X : Set E}
    {Q : Submodule ℚ (E → ℚ)} (h : Matches X (Cap.rowSpace A) Q)
    (eq : ∀ i j, B i j = if j ∈ X then -A i j else A i j) : Cap.rowSpace B = Q := by
  let f : (E → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := PortSign.flip X
      map_add' := by
        intro x y
        funext j
        by_cases hj : j ∈ X <;> simp [PortSign.flip,hj,add_comm]
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j ∈ X <;> simp [PortSign.flip,hj] }
  have rows : (B.map (Int.castRingHom ℚ)).row = f ∘ (A.map (Int.castRingHom ℚ)).row := by
    funext i j
    by_cases hj : j ∈ X <;> simp [f,PortSign.flip,eq,hj]
  have span : Cap.rowSpace B = (Cap.rowSpace A).map f := by
    rw [Cap.rowSpace,rows,Set.range_comp,Cap.rowSpace,Submodule.map_span]
  rw [span]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (h x).mp hx
  intro hy
  have twice : f (f y) = y := by
    funext j
    by_cases hj : j ∈ X <;> simp [f,PortSign.flip,hj]
  exact ⟨f y,(h _).mpr (twice.symm ▸ hy : f (f y) ∈ Q),twice⟩

private theorem mat_entry (A : Table E r ℤ) (X : Set E) (i : Fin (r+2)) (j : E) :
    (A.alter X).mat i j = if j ∈ X then -A.mat i j else A.mat i j := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem applySigns :
    open Finset Module Function in
    open Binary PortMinor Saturation PortMap in
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ))
      (X : Set E), A.signed → Matches X (Cap.rowSpace A.T) Q → Matches X (Cap.rowSpace A.mat) P →
        (A.alter X).signed ∧ (A.alter X).lifts Q P ∧ (A.alter X).reduce = A.reduce := by
  intro E _ r A Q P X tu mq mp
  refine ⟨?_,⟨signed_rows mq (fun _ _ ↦ rfl),signed_rows mp (mat_entry A X)⟩,?_⟩
  · let s : E ⊕ Fin 3 → ℤˣ := Sum.elim (fun j ↦ if j ∈ X then -1 else 1) (fun _ ↦ 1)
    have eq : (A.alter X).extended =
        Matrix.of fun i j ↦ ((1 : ℤˣ) : ℤ) * A.extended i j * (s j : ℤ) := by
      ext i (j|j)
      · by_cases hj : j ∈ X <;> simp [s,Table.extended,mat_entry,hj]
      simp [s,Table.extended]
    rw [Table.signed,eq]
    exact Polyhedra.tu_signs tu (fun _ ↦ 1) s
  have unchanged (j : E) (x : ℤ) :
      ((if j ∈ X then -x else x : ℤ) : Bin) = (x : Bin) := by
    by_cases hj : j ∈ X <;> simp [hj,CharTwo.neg_eq]
  unfold Table.reduce
  congr 1
  · exact Matrix.ext fun i j ↦ unchanged j (A.T i j)
  · exact funext fun j ↦ unchanged j (A.a j)
  exact funext fun j ↦ unchanged j (A.b j)

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Lifting a regular binary chart with prescribed identity columns -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Matrix

theorem lift_of_identity {E : Type} [Fintype E] {r : ℕ}
    (M : Matrix (Fin r) E Bin) (J : Fin r → E) (pivot : M.submatrix id J = 1)
    (reg : Binary.Regular (Submodule.span Bin (Set.range M.row))) :
    ∃ T : Matrix (Fin r) E ℤ, T.IsTotallyUnimodular ∧ T.map (Int.castRingHom Bin) = M := by
  let U := Submodule.span Bin (Set.range M.row)
  have mem (x : E → Bin) : x ∈ U ↔ ∃ c, c ᵥ* M = x := by
    simp only [U,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
    rfl
  have read (c : Fin r → Bin) : (c ᵥ* M) ∘ J = c := by
    change c ᵥ* M.submatrix id J = c
    rw [pivot,vecMul_one]
  have bij : Function.Bijective (fun x : U ↦ x.val ∘ J) := by
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩
      obtain ⟨c,rfl⟩ := (mem _).mp hx
      obtain ⟨d,rfl⟩ := (mem _).mp hy
      change (c ᵥ* M) ∘ J = (d ᵥ* M) ∘ J → _
      rw [read,read]
      rintro rfl
      rfl
    exact fun c ↦ ⟨⟨_,(mem _).mpr ⟨c,rfl⟩⟩,read c⟩
  obtain ⟨T,tu,eye,rows⟩ := RankError.regular_chart J reg bij
  refine ⟨T,tu,?_⟩
  have same (i) : (T.map (Int.castRingHom Bin)).row i = M.row i := by
    have left : (T.map (Int.castRingHom Bin)).row i ∈ U := by
      unfold U
      rw [← rows]
      exact Submodule.subset_span ⟨i,rfl⟩
    have right : M.row i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    refine congrArg Subtype.val (bij.1 (a₁ := ⟨_,left⟩) (a₂ := ⟨_,right⟩) ?_)
    funext j
    change ((T.submatrix id J i j : ℤ) : Bin) = M.submatrix id J i j
    rw [eye,pivot]
    simp [Matrix.one_apply]
  exact Matrix.ext fun i j ↦ congrFun (same i) j

theorem lift :
    open Finset Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin),
      A.valid → supported A → ∃ T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ,
        T.IsTotallyUnimodular ∧ T.map (Int.castRingHom Bin) = A.extended := by
  rintro E _ r A ⟨⟨J,pivot,za,zb⟩,_⟩ reg
  let K : Fin (r+2) → E ⊕ Fin 3 :=
    Fin.cons (.inr 0) (Fin.cons (.inr 1) (fun i ↦ .inl (J i)))
  refine lift_of_identity A.extended K ?_ reg
  have entry (i j) : A.T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) pivot
  ext i j
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  all_goals
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
  all_goals simp [K,Table.extended,Table.mat,Matrix.one_apply,za]
  · exact (Fin.succ_ne_zero _).symm
  · exact (zb j).trans (ite_eq_right (fun h ↦
      Fin.succ_ne_zero j ((Fin.succ_injective _) h.symm))).symm
  · exact (ite_eq_right (fun h ↦ Fin.succ_ne_zero i ((Fin.succ_injective _) h))).symm
  exact entry _ _

end GroupOptimization.DeltaModularIP.Shared.PortChart

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

theorem supportedOf (plug : (
    open Finset Matrix Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (W : Space (E ⊕ Fin 3)) (a b : Triple),
      Regular W → (∀ w ∈ W, even (w ∘ Sum.inr)) → even a → even b →
      ∃ Z : Space (E ⊕ Fin 3), Regular Z ∧ ∀ z,
        z ∈ Z ↔ even (z ∘ Sum.inr) ∧
          Sum.elim (z ∘ Sum.inl) (z (.inr 0) • a + z (.inr 1) • b) ∈ W)) :
    open Finset Matrix Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin) (U V : Space E),
      A.spans U V → tagged U V → supported A := by
  rintro E _ r A U V spans ⟨W, marks⟩
  have ha : A.a ∈ V := spans.2 ▸ Submodule.subset_span ⟨(0 : Fin (r+2)), rfl⟩
  have hb : A.b ∈ V := spans.2 ▸ Submodule.subset_span ⟨Fin.succ (0 : Fin (r+1)), rfl⟩
  obtain ⟨a, wa⟩ := (marks.all _).mp ha
  obtain ⟨b, wb⟩ := (marks.all _).mp hb
  obtain ⟨Z, reg, law⟩ := plug W a b marks.reg marks.sum (marks.sum _ wa) (marks.sum _ wb)
  suffices eq : Submodule.span Bin (Set.range A.extended.row) = Z by
    rwa [supported,eq]
  ext z
  rw [describe, law, spans.1, marks.fiber]
  refine and_congr_right fun _ ↦ ?_
  let s := z (.inr 0)
  let t := z (.inr 1)
  let d := s • Sum.elim A.a a + t • Sum.elim A.b b
  have hd : d ∈ W := W.add_mem (W.smul_mem s wa) (W.smul_mem t wb)
  have diff : Sum.elim (z ∘ Sum.inl - (s • A.a + t • A.b)) (0 : Triple) =
      Sum.elim (z ∘ Sum.inl) (s • a + t • b) - d := by
    funext j
    cases j with
    | inl _ => rfl
    | inr _ => simp [d]
  rw [diff]
  constructor
  · intro h
    simpa using W.add_mem h hd
  exact fun h ↦ W.sub_mem h hd

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Private spaces of codimension at most two, even after taking copies -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open Replication

theorem taggedRank :
    open BinaryCode in
    ∀ {E : Type} [Fintype E] (U V : Space E), tagged U V →
      U ≤ V ∧ finrank Bin V ≤ finrank Bin U + 2 := by
  rintro E _ U V ⟨W,h⟩
  refine ⟨fun z hz ↦ (h.all z).mpr ⟨0,(h.fiber z).mp hz⟩,?_⟩
  choose t mem using fun x : V ↦ (h.all x.val).mp x.property
  let mark : V → Fin 2 → Bin := fun x i ↦ t x i.castSucc
  have same (x y : V) (eq : mark x = mark y) : x.val - y.val ∈ U := by
    have a : t x 0 = t y 0 := congrFun eq 0
    have b : t x 1 = t y 1 := congrFun eq 1
    have c (z) : t z 2 = t z 0 + t z 1 := h.sum _ (mem z)
    apply (h.fiber _).mpr
    convert W.sub_mem (mem x) (mem y) using 1
    funext i
    cases i with
    | inl => rfl
    | inr i =>
      change (0 : Bin) = t x i - t y i
      fin_cases i <;> simp [c,a,b]
  let base := invFun mark
  have eq (x) : mark x = mark (base (mark x)) := (invFun_eq ⟨x,rfl⟩).symm
  let pack : V → U × (Fin 2 → Bin) := fun x ↦
    (⟨x.val - (base (mark x)).val,same _ _ (eq x)⟩,mark x)
  have inj : Injective pack := by
    intro x y e
    have a : mark x = mark y := congrArg Prod.snd e
    have b : x.val - (base (mark x)).val = y.val - (base (mark y)).val :=
      congrArg Subtype.val (congrArg Prod.fst e)
    rw [a] at b
    exact Subtype.ext (sub_left_inj.mp b)
  have card := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Module.card_eq_pow_finrank (K := Bin) (V := ↥U),
    Module.card_eq_pow_finrank (K := Bin) (V := ↥V),
    ← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < Fintype.card Bin)] at card
  exact card

theorem taggedCopies :
    open BinaryCode in
    ∀ {E F : Type} [Fintype E] [Fintype F] (U V : Space E) (d : F → E), tagged U V →
      tagged (copies U d) (copies V d) := by
  rintro E F _ _ U V d ⟨W,h⟩
  let k : F ⊕ Fin 3 → E ⊕ Fin 3 := Sum.map d id
  refine ⟨copies W k,Replication.regular _ h.reg,?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact h.sum _ hw
  · intro x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht⟩ := (h.all z).mp hz
      exact ⟨t,_,ht,by funext j; cases j <;> rfl⟩
    rintro ⟨t,w,hw,eq⟩
    have full : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext j; cases j <;> rfl
    exact ⟨_,(h.all _).mpr ⟨_,full.symm ▸ hw⟩,funext fun j ↦ congrFun eq (.inl j)⟩
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(h.fiber z).mp hz,by funext j; cases j <;> rfl⟩
  rintro ⟨w,hw,eq⟩
  have full : Sum.elim (w ∘ Sum.inl) (0 : Triple) = w := by
    funext j
    cases j with
    | inl => rfl
    | inr i => exact (congrFun eq (.inr i)).symm
  exact ⟨_,(h.fiber _).mpr (full.symm ▸ hw),funext fun j ↦ congrFun eq (.inl j)⟩

end GroupOptimization.DeltaModularIP.Shared.PortChart

end

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Matrix BinaryCode

variable {n p r : ℕ}

private theorem axis_mem (D : Data p n) (i : ℕ) : axis D i ∈ space D := by
  unfold axis
  split
  · exact Submodule.subset_span ⟨_, rfl⟩
  exact Submodule.zero_mem _

private theorem axes (D : Data p n) (ind : LinearIndependent Bin D.row) :
    (axis D 0 = 0 → axis D 1 = 0) ∧ (axis D 0 = axis D 1 → axis D 1 = 0) := by
  by_cases h : 1 < p
  · have a : 0 < p := by omega
    have nz : D ⟨0,a⟩ ≠ 0 := ind.ne_zero _
    have ne : D ⟨0,a⟩ ≠ D ⟨1,h⟩ := fun eq ↦
      (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (ind.injective eq))
    simp [axis, a, h, nz, ne]
  simp [axis, h]

private theorem combine (T : Table (Fin n) r Bin) (D : Data p n)
    (a : T.a = axis D 0) (b : T.b = axis D 1) (small : p ≤ 2) :
    space T.mat = space T.T ⊔ space D := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s,t,h⟩ := (mem_mat T x).mp hx
    have ha : T.a ∈ space D := a.symm ▸ axis_mem D 0
    have hb : T.b ∈ space D := b.symm ▸ axis_mem D 1
    exact Submodule.mem_sup.mpr ⟨_,h,_,(space D).add_mem ((space D).smul_mem s ha)
      ((space D).smul_mem t hb),sub_add_cancel _ _⟩
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    exact (mem_mat T x).mpr ⟨0,0,by rw [zero_smul,zero_smul,zero_add,sub_zero]; exact hx⟩
  rintro _ ⟨i,rfl⟩
  have eq : D.row i = axis D i.val := by simp [axis,i.isLt]; rfl
  rw [eq]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
  · rw [h, ← a]
    exact Submodule.subset_span ⟨0,rfl⟩
  rw [h, ← b]
  exact Submodule.subset_span ⟨Fin.succ 0,rfl⟩

theorem makeTable_ok_of (ex : (
    open Finset Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), space A ≤ space B →
      space A ⊔ space (extra A B) = space B ∧ Disjoint (space A) (space (extra A B)) ∧
      (∀ z ∈ space (extra A B), ∀ i, z (order A i) = 0) ∧
      (keys (extra A B)).card + finrank Bin (space A) = finrank Bin (space B))) :
    open Finset Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), space A ≤ space B →
      finrank Bin (space B) ≤ finrank Bin (space A) + 2 →
      (makeTable A B).valid ∧ (makeTable A B).spans (space A) (space B) := by
  intro q p n A B sub dim
  obtain ⟨sum,_,zero,count⟩ := ex A B sub
  obtain ⟨span,piv,_⟩ := basisResult A
  obtain ⟨rows,_,ind,_⟩ := basisResult (extra A B)
  let D := basis (extra A B)
  have hit (j : ℕ) : axis D j ∈ space (extra A B) := rows ▸ axis_mem D j
  refine ⟨⟨⟨order A,piv,zero _ (hit 0),zero _ (hit 1)⟩, axes D ind⟩, span, ?_⟩
  change space (makeTable A B).mat = _
  rw [combine _ D rfl rfl (by omega)]
  exact congrArg₂ (· ⊔ ·) span rows |>.trans sum

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! # Computing the private basis and the two padded residual rows -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open GroupSFM GroupSFM.Machine BinaryCode

private theorem axis_bit {p n : ℕ} (B : Data p n) (k : ℕ) (j : Fin n) :
    (∃ i : Fin p, i.val = k ∧ B i j ≠ 0) ↔ axis B k j ≠ 0 := by
  constructor
  · rintro ⟨i,rfl,h⟩
    simpa [axis] using h
  unfold axis
  split
  · exact fun h ↦ ⟨_,rfl,h⟩
  simp

private theorem axisCode {Ω : Type} {E : Env Ω} {p n : Ω → ℕ}
    {B : ∀ i, Data (p i) (n i)} (k : ℕ)
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ vector (axis (B i) k)) := by
  refine size.vec fun _ l j ↦ ?_
  refine ((data.len.pull l).any (R := fun i u ↦ u.val = k ∧ B i.1 u i.2 ≠ 0)
    ?_).iff fun i ↦ axis_bit (B i.1) k i.2
  intro F m u
  have row := (data.pull (m.trans l)).get (i := fun i ↦ i.2) u
  exact (u.eq (Run.const F k)).conj (row.get (i := fun i ↦ i.1.2) (j.pull m))

theorem tabulate :
    open Finset Matrix Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {q p n : Ω → ℕ}
      {A : ∀ i, Data (q i) (n i)} {B : ∀ i, Data (p i) (n i)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ encoded (makeTable (A i) (B i))) := by
  intro Ω E q p n A B size left right
  have tab := tableCode size left
  have data : SP E (fun i ↦ matrix (extra (A i) (B i))) := by
    refine right.len.vec fun _ l j ↦ ?_
    exact residualCode (tab.pull l) ((right.pull l).get (i := fun i ↦ i.2) j)
  have rows := (basisCode size data).2.2
  exact (basisCode size left).2.2.both
    ((axisCode 0 size rows).both (axisCode 1 size rows))

end GroupOptimization.DeltaModularIP.Shared.PortChart

/-! The residual rows complement the smaller space by clearing its pivot coordinates. -/

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open Matrix Module BinaryCode

theorem extra_ok :
    open Finset Function in
    open Binary PortMinor PortSign Saturation PortMap in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), space A ≤ space B →
      space A ⊔ space (extra A B) = space B ∧ Disjoint (space A) (space (extra A B)) ∧
      (∀ z ∈ space (extra A B), ∀ i, z (order A i) = 0) ∧
      (keys (extra A B)).card + finrank Bin (space A) = finrank Bin (space B) := by
  intro q p n A B le
  have proj (i : Fin p) : B i ᵥ* table A ∈ space A := by
    rw [← (sweep A).2, mem_space_iff]
    exact ⟨B i,rfl⟩
  have join : space A ⊔ space (extra A B) = space B := by
    apply le_antisymm
    · refine sup_le le (Submodule.span_le.mpr ?_)
      rintro _ ⟨i,rfl⟩
      exact (space B).sub_mem (show B i ∈ space B from Submodule.subset_span ⟨i,rfl⟩)
        (le (proj i))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,proj i,(extra A B) i,
      Submodule.subset_span ⟨i,rfl⟩,add_sub_cancel _ _⟩
  have zero (z) (hz : z ∈ space (extra A B)) (i) : z (order A i) = 0 := by
    obtain ⟨c,rfl⟩ := (mem_space_iff _ _).mp hz
    have hit : order A i ∈ pivots (table A) := (keys A).orderEmbOfFin_mem rfl i
    have vanish (j : Fin p) : extra A B j (order A i) = 0 := by
      change B j (order A i) - (B j ᵥ* table A) (order A i) = 0
      rw [(sweep A).1.read_pivot _ hit,sub_self]
    simp [vecMul,dotProduct,vanish]
  have apart : Disjoint (space A) (space (extra A B)) := by
    refine Submodule.disjoint_def.mpr fun z ha he ↦ ?_
    exact congrArg Subtype.val ((SignTable.order_bijective A).1
      (a₁ := ⟨z,ha⟩) (a₂ := 0) (funext (zero z he)))
  refine ⟨join, apart, zero, ?_⟩
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (space A) (space (extra A B))
  rw [join, apart.eq_bot,finrank_bot,add_zero] at dim
  rw [(basisResult _).2.2.2, ← rank_space, add_comm]
  exact dim.symm

end GroupOptimization.DeltaModularIP.Shared.PortChart

namespace GroupOptimization.DeltaModularIP.Shared.PortChart

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Matrix
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

private theorem append3 {x : ∀ i, Fin (n i) → Bin} (y : Fin 3 → Bin)
    (h : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (Fin.append (x i) y)) := by
  have con : SP E (fun _ ↦ vector y) := by
    refine Run.fixedVector fun j ↦ ?_
    cases decide (y j ≠ 0)
    · exact Run.no E
    · exact Run.yes E
  exact Run.concat (U := fun _ ↦ Bin) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := fun _ ↦ y) h con

private theorem cols {n r : ℕ} (A : Table (Fin n) r Bin) (i : Fin (r+2)) :
    orderCols A i = Fin.append (A.mat i) (fun j ↦ A.extended i (.inr j)) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    change A.extended i (finSumFinEquiv.symm (finSumFinEquiv (.inl j))) = _
    rw [Equiv.symm_apply_apply, Fin.append_left]
    rfl
  | right j =>
    change A.extended i (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
    rw [Equiv.symm_apply_apply, Fin.append_right]

theorem orderCode :
    open Finset Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) Bin},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ encoded (A i)) →
      SP E (fun i ↦ matrix (orderCols (A i))) := by
  intro Ω E n r A _ data
  have a := append3 ![1,0,1] data.snd.fst
  have b := append3 ![0,1,1] data.snd.snd
  have rest : SP E (fun i ↦ Value.vec (r i) fun j ↦
      vector (Fin.append ((A i).T j) (0 : Fin 3 → Bin))) := by
    refine data.fst.len.vec fun _ l j ↦ ?_
    exact append3 0 ((data.fst.pull l).get (i := fun i ↦ i.2) j)
  refine ((rest.prepend b).prepend a).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  rw [cols]
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

private theorem scaled {x : ∀ i, Fin (n i + 3) → ℤ} (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (fun j : Fin (n i) ↦
      x i (Fin.natAdd (n i) (2 : Fin 3)) * x i (Fin.castAdd 3 j))) := by
  have factor := data.entry (j := fun i ↦ Fin.natAdd (n i) (2 : Fin 3)) (size.add (Run.const E 2))
  refine size.vector fun _ l j ↦ ?_
  have val := (data.pull l).entry (j := fun i ↦ i.2.castAdd 3) j
  exact ((factor.pull l).mulQ val).congr fun _ ↦ by simp

theorem normalizeCode :
    open Finset Module Function in
    open Binary PortMinor PortSign Saturation PortMap in
    ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
      {T : ∀ i, Matrix (Fin (r i + 2)) (Fin (n i + 3)) ℤ},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (T i)) →
      SP E (fun i ↦ integral (normalize ((T i).submatrix id finSumFinEquiv))) := by
  intro Ω E n r T size data
  have rows : SP E (fun i ↦ .idx (r i)) := (data.len.sub (Run.const E 2)).congr fun i ↦ by simp
  have first := data.get (i := fun _ ↦ 0) (Run.zero E)
  have second := data.get (i := fun _ ↦ 1) (Run.one E)
  refine Run.both (P := fun _ _ ↦ True) ?_ ((scaled size first).both (scaled size second))
  refine rows.vec fun D l j ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2.succ.succ) (j.add (Run.const D 2))
  refine (size.pull l).vector fun _ t k ↦ ?_
  exact (row.pull t).entry (j := fun i ↦ i.2.castAdd 3) k

end GroupOptimization.DeltaModularIP.Shared.PortChart
