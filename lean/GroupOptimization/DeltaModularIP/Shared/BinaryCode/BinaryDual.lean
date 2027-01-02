import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestForm

/-! # Explicit binary matrix operations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}

def nz (x : Fin n → ZMod 2) : Finset (Fin n) := {i | x i ≠ 0}

def vector (x : Fin n → ZMod 2) := Value.vec n fun i ↦ .bit (decide (x i ≠ 0))

def matrix (A : Matrix (Fin r) (Fin n) (ZMod 2)) := Value.vec r fun i ↦ vector (A i)

def space (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range A.row)

def scalar (x : ZMod 2) := Value.bit (decide (x ≠ 0))

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end

/-! # A square binary table indexed by the pivot positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

def pivots (B : Matrix (Fin n) (Fin n) (ZMod 2)) : Finset (Fin n) :=
  {i | B i ≠ 0}

def Reduced (B : Matrix (Fin n) (Fin n) (ZMod 2)) :=
  ∀ j ∈ pivots B, ∀ i, B i j = if i = j then 1 else 0

def residual (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :=
  x - x ᵥ* B

def clear (B : Matrix (Fin n) (Fin n) (ZMod 2)) (w : Fin n → ZMod 2) (p : Fin n) :=
  Matrix.of fun i ↦ if i = p then w else B i - B i p • w

def extend (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :=
  let w := residual B x
  if h : (nz w).Nonempty then clear B w ((nz w).min' h) else B

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end

/-! # Eliminating an arbitrary list of binary rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

def scan (A : Matrix (Fin r) (Fin n) (ZMod 2)) : ℕ → Matrix (Fin n) (Fin n) (ZMod 2)
  | 0 => 0
  | t+1 => if h : t < r then extend (scan A t) (A ⟨t,h⟩) else scan A t

def table (A : Matrix (Fin r) (Fin n) (ZMod 2)) := scan A r

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end

/-! # Kernels and coordinate bases by binary elimination -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

def checks (A : Matrix (Fin r) (Fin n) (ZMod 2)) := (1 - table A)ᵀ

def keys (A : Matrix (Fin r) (Fin n) (ZMod 2)) := pivots (table A)

def order (A : Matrix (Fin r) (Fin n) (ZMod 2)) : Fin (keys A).card → Fin n :=
  (keys A).orderEmbOfFin rfl

def basis (A : Matrix (Fin r) (Fin n) (ZMod 2)) := (table A).submatrix (order A) id

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end

/-! # Solving a binary linear system with the first coordinate fixed to one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {A : Matrix (Fin r) (Fin (n+1)) (ZMod 2)}

def pick (A : Matrix (Fin r) (Fin (n+1)) (ZMod 2)) :=
  ForestCode.prefer 0 (nz ((checks A).col 0))

def solution (A : Matrix (Fin r) (Fin (n+1)) (ZMod 2)) (j : Fin n) :=
  checks A (pick A) j.succ

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end

/-! # Binary dot products and matrix operations on bit vectors -/

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix GroupSFM GroupSFM.Machine
open scoped Classical

private theorem dot_eq {n : ℕ} (x y : Fin n → ZMod 2) :
    x ⬝ᵥ y = ((nz x ∩ nz y).card : ZMod 2) := by
  have eq : nz x ∩ nz y = univ.filter fun j ↦ x j ≠ 0 ∧ y j ≠ 0 := by
    ext j
    simp [nz]
  rw [dotProduct, eq, ← sum_boole]
  apply sum_congr rfl
  intro j _
  exact (by decide : ∀ a b : ZMod 2, a * b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0) (x j) (y j)

private theorem evenCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    (count : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .bit (decide (2 ∣ n i))) := by
  refine ((count.add (Run.one E)).any (R := fun i j ↦ n i = j.val + j.val)
    (fun _ l j ↦ (count.pull l).eq (j.add j))).iff fun i ↦ ?_
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val, by omega⟩
  rintro ⟨k,hk⟩
  exact ⟨⟨k, by omega⟩, by dsimp; omega⟩

theorem dot :
    open Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {x y : ∀ i, Fin (n i) → ZMod 2},
      SP E (fun i ↦ vector (x i)) → SP E (fun i ↦ vector (y i)) →
      SP E (fun i ↦ scalar (x i ⬝ᵥ y i)) := by
  intro Ω E n x y hx hy
  have mask : SP E (fun i ↦ .mask (nz (x i) ∩ nz (y i))) := by
    refine hx.len.mask fun _ l j ↦ ?_
    have a := (hx.pull l).get (i := fun u ↦ u.2) j
    have b := (hy.pull l).get (i := fun u ↦ u.2) j
    exact (a.conj b).iff fun _ ↦ by simp [nz]
  refine (evenCode mask.card).neg.iff fun i ↦ ?_
  rw [dot_eq, ne_eq, ZMod.natCast_eq_zero_iff]

theorem transposeCode {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)}
    (a : SP E (fun i ↦ matrix (A i))) (ncols : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (A i)ᵀ) := by
  refine ncols.vec fun _ l j ↦ ?_
  refine (a.len.pull l).vec fun _ t k ↦ ?_
  exact ((a.pull (t.trans l)).get (i := fun u ↦ u.2) k).get
    (i := fun u ↦ u.1.2) (j.pull t)

theorem product :
    open Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {m n p : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)}
      {B : ∀ i, Matrix (Fin (n i)) (Fin (p i)) (ZMod 2)},
      SP E (fun i ↦ matrix (A i)) → SP E (fun i ↦ matrix (B i)) →
      SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (A i * B i)) := by
  intro Ω E m n p A B a b cols
  have bt := transposeCode b cols
  refine a.len.vec fun _ l j ↦ ?_
  have row := (a.pull l).get (i := fun u ↦ u.2) j
  refine (cols.pull l).vec fun _ t k ↦ ?_
  have col := (bt.pull (t.trans l)).get (i := fun u ↦ u.2) k
  exact dot (row.pull t) col

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

/-! # Fixed vectors and dimension of a reduced binary table -/

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Matrix Finset Module

variable {r n : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod 2)}

theorem mem_space_iff (A : Matrix (Fin r) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    x ∈ space A ↔ ∃ c, c ᵥ* A = x := by
  simp only [space,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
  rfl

theorem Reduced.read_pivot (red : Reduced B) (x : Fin n → ZMod 2)
    {j : Fin n} (hj : j ∈ pivots B) : (x ᵥ* B) j = x j := by
  change ∑ i, x i * B i j = x j
  simp [red j hj]

theorem fixed :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)), Reduced B →
      ∀ x, x ∈ space B ↔ residual B x = 0 := by
  intro n B red x
  rw [mem_space_iff,residual,sub_eq_zero]
  constructor
  · rintro ⟨c,rfl⟩
    rw [vecMul_eq_sum c B,vecMul_eq_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ pivots B
    · rw [← vecMul_eq_sum,red.read_pivot c hi]
    have zero : B i = 0 := by simpa [pivots] using hi
    simp [zero]
  exact fun h ↦ ⟨x,h.symm⟩

theorem dimension :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)), Reduced B →
      finrank (ZMod 2) (space B) = (pivots B).card := by
  intro n B red
  let v : ↥(pivots B) → Fin n → ZMod 2 := fun i ↦ B i.val
  have span : space B = Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i ∈ pivots B
      · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
      have zero : B i = 0 := by simpa [pivots] using hi
      exact (show B.row i = 0 from zero).symm ▸ Submodule.zero_mem _
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  have independent : LinearIndependent (ZMod 2) v := by
    refine Fintype.linearIndependent_iff.mpr fun c zero j ↦ ?_
    have entry (i : ↥(pivots B)) : v i j.val = if i = j then 1 else 0 := by
      simp [v,red _ j.property]
    simpa [sum_apply,entry] using congrFun zero j.val
  rw [span,finrank_span_eq_card independent,Fintype.card_coe]

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

/-! # Extending a reduced binary table by one row -/

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix
open scoped Classical

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod 2)} {w : Fin n → ZMod 2} {p : Fin n}

private theorem product_mem (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    x ᵥ* B ∈ space B := by
  rw [vecMul_eq_sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

private theorem residual_zero_at (red : Reduced B) (x : Fin n → ZMod 2)
    (j : Fin n) (hj : j ∈ pivots B) : residual B x j = 0 := by
  simp [residual,vecMul,dotProduct,red j hj]

private theorem clear_reduced (red : Reduced B) (one : w p = 1)
    (zero : ∀ j ∈ pivots B, w j = 0) : Reduced (clear B w p) := by
  intro j hj i
  by_cases jp : j = p
  · subst j
    by_cases ip : i = p <;> simp [clear,ip,one]
  have old : j ∈ pivots B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun eq ↦ (mem_filter.mp hj).2 ?_⟩
    change (if j = p then w else B j - B j p • w) = 0
    simp [jp,eq]
  by_cases ip : i = p
  · subst i
    simp [clear,zero j old,Ne.symm jp]
  simp [clear,ip,zero j old,red j old i]

private theorem clear_space (empty : B p = 0) :
    space (clear B w p) = space B ⊔ Submodule.span (ZMod 2) {w} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (if i = p then w else B i - B i p • w) ∈ _
    have hw : w ∈ space B ⊔ Submodule.span (ZMod 2) {w} :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    split
    · exact hw
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩))
      (Submodule.smul_mem _ _ hw)
  have row (i) : (if i = p then w else B i - B i p • w) ∈ space (clear B w p) :=
    Submodule.subset_span ⟨i,rfl⟩
  have hw : w ∈ space (clear B w p) := by simpa using row p
  refine sup_le (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  rintro _ ⟨i,rfl⟩
  change B i ∈ _
  by_cases eq : i = p
  · rw [eq,empty]
    exact Submodule.zero_mem _
  have h : B i - B i p • w ∈ space (clear B w p) := by simpa [eq] using row i
  exact (sub_add_cancel (B i) (B i p • w)) ▸
    Submodule.add_mem _ h (Submodule.smul_mem _ _ hw)

theorem extend_ok :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)), Reduced B →
      ∀ x, Reduced (extend B x) ∧ space (extend B x) = space B ⊔ Submodule.span (ZMod 2) {x} := by
  intro n B red x
  have mem := product_mem B x
  unfold extend
  dsimp only
  split
  next h =>
    let p := (nz (residual B x)).min' h
    have ne : residual B x p ≠ 0 := (mem_filter.mp (min'_mem _ h)).2
    have empty : B p = 0 := by
      by_contra nz
      exact ne (residual_zero_at red x p (mem_filter.mpr ⟨mem_univ _,nz⟩))
    have one : residual B x p = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ne
    refine ⟨clear_reduced red one (residual_zero_at red x),?_⟩
    rw [clear_space empty]
    apply le_antisymm
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      exact Submodule.sub_mem _ (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton _))) (Submodule.mem_sup_left mem)
    refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    nth_rw 2 [← sub_add_cancel x (x ᵥ* B)]
    exact Submodule.add_mem _ (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton _))) (Submodule.mem_sup_left mem)
  next h =>
    have zero : residual B x = 0 := by
      funext j
      by_contra ne
      exact h ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    exact ⟨red,(sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((sub_eq_zero.mp zero).symm ▸ mem))).symm⟩

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

/-! # The elementary bit operations used in elimination -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n m p : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {x y : ∀ i, Fin (n i) → ZMod 2}

theorem difference (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (x i - y i)) := by
  refine a.len.vec fun _ l j ↦ ?_
  have h := (a.pull l).get (i := fun u ↦ u.2) j
  have k := (b.pull l).get (i := fun u ↦ u.2) j
  exact ((h.conj k.neg).disj (h.neg.conj k)).iff fun i ↦
    (by decide : ∀ u v : ZMod 2, (u ≠ 0 ∧ ¬ v ≠ 0 ∨ ¬ u ≠ 0 ∧ v ≠ 0) ↔ u - v ≠ 0) _ _

theorem imageCode {u : ∀ i, Fin (r i) → ZMod 2}
    (a : SP E (fun i ↦ matrix (A i))) (size : SP E (fun i ↦ .idx (n i)))
    (v : SP E (fun i ↦ vector (u i))) :
    SP E (fun i ↦ vector (u i ᵥ* A i)) := by
  have t := transposeCode a size
  refine size.vec fun _ l j ↦ ?_
  exact dot (v.pull l) ((t.pull l).get (i := fun i ↦ i.2) j)

theorem supportCode (a : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ .mask (nz (x i))) := by
  refine a.len.mask fun _ l j ↦ ?_
  exact ((a.pull l).get (i := fun u ↦ u.2) j).iff fun _ ↦ by simp [nz]

theorem residualCode {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (ZMod 2)}
    (a : SP E (fun i ↦ matrix (B i))) (b : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (residual (B i) (x i))) :=
  difference b (imageCode a a.len b)

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end

/-! # Bounded storage and iteration for binary row elimination -/

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n k : Ω → ℕ}

theorem matrixStorage
    {A : ∀ i, ℕ → Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)}
    {I : Ω → ℕ → ℕ → Prop} (rows : Time E.N m) (cols : Time E.N n) :
    Storage E k (fun i t ↦ matrix (A i t)) I := by
  constructor
  · simp only [matrix, vector, Value.words, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact (((rows.mul ((cols.add cols).add (.const 1))).add rows).add (.const 1)).pull Sigma.fst
  · refine (Small.const 0).mono fun i ↦ ?_
    simp only [matrix, vector, Value.width, Finset.sup_le_iff]
    exact fun _ _ _ _ ↦ le_rfl

theorem zeroCode (rows : SP E (fun i ↦ .idx (m i)))
    (cols : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (0 : Matrix (Fin (m i)) (Fin (n i)) (ZMod 2))) := by
  refine rows.vec fun _ l _ ↦ ?_
  refine (cols.pull l).vec fun D _ _ ↦ ?_
  exact (Run.no D).congr fun _ ↦ by simp

theorem tableCode_of (advance : (
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (ZMod 2)}
      {x : ∀ i, Fin (n i) → ZMod 2},
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ vector (x i)) →
      SP E (fun i ↦ matrix (extend (B i) (x i))))) :
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (table (A i))) := by
  intro Ω E r n A cols data
  have store : Storage E r (fun i t ↦ matrix (scan (A i) t)) (fun _ _ _ ↦ True) :=
    matrixStorage cols.idx_time cols.idx_time
  have init : SP E (fun i ↦ matrix (scan (A i) 0)) := zeroCode cols cols
  refine data.len.fold init store fun _ l j curr ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) j
  refine (advance (B := fun i : Steps r ↦ scan (A i.1) i.2.val) curr row).congr fun i ↦ ?_
  rw [scan, dite_eq_left i.2.isLt]

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

/-! # Recovering the kernel and a coordinate basis from the reduced table -/

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Matrix Finset Module

variable {r n : ℕ}

theorem mem_dual_space (A : Matrix (Fin r) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    y ∈ Binary.dual (space A) ↔ A *ᵥ y = 0 := by
  rw [Binary.mem_dual]
  constructor
  · exact fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
  intro h x hx
  obtain ⟨c,rfl⟩ := (mem_space_iff A x).mp hx
  rw [← dotProduct_mulVec,h,dotProduct_zero]

theorem rank_space (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    finrank (ZMod 2) (space A) = A.rank := by
  rw [← rank_transpose A,rank_eq_finrank_span_cols,col_transpose]
  rfl

theorem dual_of (s : (
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Reduced (table A) ∧ space (table A) = space A)) :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      space (checks A) = Binary.dual (space A) := by
  intro r n A
  obtain ⟨red,eq⟩ := s A
  have h : Binary.dual (space (checks A)) = space A := by
    ext y
    rw [mem_dual_space,checks,mulVec_transpose,vecMul_sub,vecMul_one,← eq,fixed _ red,residual]
  rw [← h,Binary.dual_dual]

theorem basisResult_of (s : (
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Reduced (table A) ∧ space (table A) = space A)) :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      space (basis A) = space A ∧ (basis A).submatrix id (order A) = 1 ∧
      LinearIndependent (ZMod 2) (basis A).row ∧ (keys A).card = A.rank := by
  intro r n A
  obtain ⟨red,eq⟩ := s A
  have span : space (basis A) = space A := by
    rw [← eq]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨order A i,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ keys A
    · have ran : Set.range (order A) = (keys A : Set (Fin n)) :=
        (keys A).range_orderEmbOfFin rfl
      obtain ⟨j,rfl⟩ := ran.ge hi
      exact Submodule.subset_span ⟨j,rfl⟩
    have zero : table A i = 0 := by simpa [keys,pivots] using hi
    exact (show (table A).row i = 0 from zero).symm ▸ Submodule.zero_mem _
  have card : (keys A).card = A.rank := by
    rw [keys,← dimension _ red,eq,rank_space]
  refine ⟨span,?_,?_,card⟩
  · ext i j
    have mem : order A j ∈ pivots (table A) := (keys A).orderEmbOfFin_mem rfl j
    have inj : Function.Injective (order A) := ((keys A).orderEmbOfFin rfl).injective
    change table A (order A i) (order A j) = _
    simp [red _ mem,inj.eq_iff,Matrix.one_apply]
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Fintype.card_fin]
  change (keys A).card = finrank (ZMod 2) (space (basis A))
  rw [span,rank_space,card]

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

/-! # Computing a dual matrix and reading off an ordered basis -/

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem identityCode (ncols : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (1 : Matrix (Fin (n i)) (Fin (n i)) (ZMod 2))) := by
  refine ncols.vec fun _ l j ↦ ?_
  refine (ncols.pull l).vec fun _ t k ↦ ?_
  exact ((j.pull t).eqFin k).iff fun i ↦ by simp [Matrix.one_apply]

theorem dualCode_of (scan : (
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (table (A i))))) :
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (checks (A i))) := by
  intro Ω E r n A ncols a
  have red := scan ncols a
  have eye := identityCode ncols
  refine transposeCode (A := fun i ↦ 1 - table (A i)) ?_ ncols
  refine ncols.vec fun _ l j ↦ ?_
  exact difference ((eye.pull l).get (i := fun i ↦ i.2) j)
    ((red.pull l).get (i := fun i ↦ i.2) j)

theorem keysCode_of (scan : (
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (table (A i))))) (ncols : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ matrix (A i))) :
    SP E (fun i ↦ .mask (keys (A i))) := by
  have red := scan ncols a
  refine ncols.mask fun _ l j ↦ ?_
  have row := (red.pull l).get (i := fun i ↦ i.2) j
  refine (row.len.any (R := fun i k ↦ table (A i.1) i.2 k ≠ 0)
    (fun _ t k ↦ (row.pull t).get (i := fun i ↦ i.2) k)).iff fun i ↦ ?_
  simp [keys, pivots, funext_iff]

theorem basisCode_of (scan : (
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (table (A i))))) (math : (
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      space (basis A) = space A ∧ (basis A).submatrix id (order A) = 1 ∧
      LinearIndependent (ZMod 2) (basis A).row ∧ (keys A).card = A.rank)) :
    open Finset Module Function in
    open GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ .idx (A i).rank) ∧
      SP E (fun i ↦ Value.vec (keys (A i)).card fun j ↦ .idx (order (A i) j).val) ∧
      SP E (fun i ↦ matrix (basis (A i))) := by
  intro Ω E r n A ncols a
  have mask := keysCode_of scan ncols a
  have ids := mask.orderedIndices (r := fun i ↦ (keys (A i)).card) fun _ ↦ rfl
  refine ⟨mask.card.congr (fun i ↦ congrArg Value.idx (math (A i)).2.2.2), ids, ?_⟩
  refine mask.card.vec fun _ l j ↦ ?_
  have key := (ids.pull l).get (i := fun i ↦ i.2) j
  exact ((scan ncols a).pull l).get (i := fun i ↦ order (A i.1) i.2) key

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

/-! # Computing the rank-one update without indexing an empty set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

private theorem formula (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2)
    (i : Fin n) :
    let w := residual B x
    let P := StarCode.step ∅ (nz w)
    extend B x i =
      if i ∈ P then w else if ∃ j, j ∈ P ∧ B i j ≠ 0 then B i - w else B i := by
  dsimp only
  by_cases h : (nz (residual B x)).Nonempty
  · let j := (nz (residual B x)).min' h
    simp only [extend,StarCode.step,dite_eq_left h]
    change (if i = j then residual B x else B i - B i j • residual B x) =
      if i ∈ ({j} : Finset (Fin n)) then _ else if ∃ k, k ∈ ({j} : Finset (Fin n)) ∧ _ then _ else _
    simp only [mem_singleton,exists_eq_left]
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (B i j) with z|o <;> simp [*]
  simp [extend,StarCode.step,h]

theorem extendCode :
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (ZMod 2)}
      {x : ∀ i, Fin (n i) → ZMod 2},
      SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ vector (x i)) →
      SP E (fun i ↦ matrix (extend (B i) (x i))) := by
  intro Ω E n B x data row
  let w := fun i ↦ residual (B i) (x i)
  have a : SP E (fun i ↦ vector (w i)) := residualCode data row
  have mask := StarCode.stepCode a.len.empty (supportCode a)
  refine data.len.vec fun _ l j ↦ ?_
  have old := (data.pull l).get (i := fun i ↦ i.2) j
  have use := (mask.pull l).mem j
  have changeRow := old.len.any (R := fun (i : Steps n) k ↦
    k ∈ StarCode.step ∅ (nz (w i.1)) ∧ B i.1 i.2 k ≠ 0)
    fun _ p k ↦ ((mask.pull (p.trans l)).mem k).conj ((old.pull p).get (i := fun i ↦ i.2) k)
  refine (use.ite (a.pull l) (changeRow.ite (difference old (a.pull l)) old)).congr fun i ↦ ?_
  rw [formula]
  dsimp only [w]
  split_ifs <;> rfl

theorem tableCode :
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (table (A i))) := tableCode_of extendCode

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end

/-! # A reduced table spanning every row processed so far -/

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open scoped Classical

private theorem scan_ok {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (k : ℕ)
    (bound : k ≤ r) :
    Reduced (scan A k) ∧ space (scan A k) ≤ space A ∧
      ∀ j : Fin r, j.val < k → A j ∈ space (scan A k) := by
  induction k with
  | zero =>
    rw [scan]
    refine ⟨?_,?_,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    · intro j hj
      exact ((Finset.mem_filter.mp hj).2 rfl).elim
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.zero_mem _
  | succ k ih =>
    have lt : k < r := bound
    obtain ⟨red,sub,prev⟩ := ih lt.le
    rw [scan,dite_eq_left lt]
    obtain ⟨reduced,span⟩ := extend_ok _ red (A ⟨k,lt⟩)
    rw [span]
    refine ⟨reduced,sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨⟨k,lt⟩,rfl⟩)),?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with old | last
    · exact Submodule.mem_sup_left (prev j old)
    rw [show j = ⟨k,lt⟩ from Fin.ext last]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem sweep :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Reduced (table A) ∧ space (table A) = space A := by
  intro r n A
  obtain ⟨red,sub,rows⟩ := scan_ok A r le_rfl
  refine ⟨red,le_antisymm sub (Submodule.span_le.mpr ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact rows j j.isLt

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

/-! # Exact binary coordinates and orthogonal complements -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem dual :
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      space (checks A) = Binary.dual (space A) := dual_of sweep

theorem basisResult :
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      space (basis A) = space A ∧ (basis A).submatrix id (order A) = 1 ∧
      LinearIndependent (ZMod 2) (basis A).row ∧ (keys A).card = A.rank := basisResult_of sweep

theorem dualCode :
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ matrix (checks (A i))) := dualCode_of tableCode

theorem basisCode :
    ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      SP E (fun i ↦ .idx (A i).rank) ∧
      SP E (fun i ↦ Value.vec (keys (A i)).card fun j ↦ .idx (order (A i) j).val) ∧
      SP E (fun i ↦ matrix (basis (A i))) := basisCode_of tableCode basisResult

end GroupOptimization.DeltaModularIP.Shared.BinaryCode

end
