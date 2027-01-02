import GroupOptimization.Circuits.Rational
import GroupOptimization.DeltaModularIP.Shared.Display.Clearing
import GroupOptimization.DeltaModularIP.Shared.PortSign.PortRigidity
import TrimodularChallenges.Toolkit
import TrimodularIP.Sites.Matrix

/-! # Column sets for comparing triangular interfaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {ι E : Type} [Fintype ι] [DecidableEq ι]

/-- Every nonzero determinant measured using columns from a set. -/
def volumes (D : Set (ι → ℚ)) : Set ℚ :=
  {d | d ≠ 0 ∧ ∃ M : Matrix ι ι ℚ, (∀ j, M.col j ∈ D) ∧ |M.det| = d}

def permits (D : Set (ι → ℚ)) (z : ι → ℚ) := z = 0 ∨ z ∈ D ∨ -z ∈ D

def trio (u v : ι → ℚ) : Fin 3 → ι → ℚ := ![u,v,u+v]

def TwoOfThree (W : Set (ι → ℚ)) (u v : ι → ℚ) :=
  ∃ a b, a ≠ b ∧ permits W (trio u v a) ∧ permits W (trio u v b)

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Passing from column lists to sets up to sign -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Schur

theorem volumeRange :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {ι E : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι E ℚ),
      volumes (Set.range M.col) = magnitudes M := by
  intro ι E _ _ M
  ext d
  constructor
  · rintro ⟨nz,N,h,eq⟩
    choose f hf using h
    have same : M.submatrix id f = N := Matrix.ext fun i j ↦ congrFun (hf j) i
    exact ⟨nz,f,by rw [same,eq]⟩
  rintro ⟨nz,f,eq⟩
  exact ⟨nz,M.submatrix id f,fun j ↦ ⟨f j,rfl⟩,eq⟩

theorem permitted :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ} {D : Set (ι → ℚ)},
      M.det ≠ 0 → (∀ j, permits D (M.col j)) → |M.det| ∈ volumes D := by
  intro ι _ _ M D nz ok
  have existsSign (j : ι) : ∃ a : ℚ, |a| = 1 ∧ a • M.col j ∈ D := by
    rcases ok j with zero | pos | neg
    · exact (nz (det_eq_zero_of_column_eq_zero j (fun i ↦ congrFun zero i))).elim
    · exact ⟨1,abs_one,by simpa using pos⟩
    exact ⟨-1,by simp,by simpa using neg⟩
  choose s unit mem using existsSign
  refine ⟨abs_ne_zero.mpr nz,M * diagonal s,fun j ↦ ?_,?_⟩
  · have eq : (M * diagonal s).col j = s j • M.col j := by
      funext i
      simp [mul_diagonal,mul_comm]
    rw [eq]
    exact mem j
  rw [det_mul,det_diagonal,abs_mul,Finset.abs_prod]
  simp [unit]

theorem of_permits {ι : Type} [Fintype ι] [DecidableEq ι] {S T : Set (ι → ℚ)}
    (h : ∀ x ∈ S, permits T x) : volumes S ⊆ volumes T := by
  rintro _ ⟨nz,M,mem,rfl⟩
  exact permitted (M := M) (abs_ne_zero.mp nz) (fun j ↦ h _ (mem j))

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Fundamental dependencies after clearing a private basis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ}

def dependencies (A : Matrix (Fin p) E ℚ) := LinearMap.ker A.mulVecLin

def basisAt (A : Matrix (Fin p) E ℚ) (I : Fin p → E) := (A.submatrix id I).det ≠ 0

def OnBasis (I : Fin p → E) (j : E) (x : E → ℚ) :=
  x j = 1 ∧ j ∉ Set.range I ∧ support x ⊆ insert j (Set.range I)

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Fundamental circuits and extension of a circuit minus one label -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Module Function Binary PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p : ℕ}

/-- Independence on a set excludes precisely the nonzero dependencies
supported on that set. -/
private theorem independent_iff (A : Matrix (Fin p) E ℚ) (S : Set E) :
    LinearIndepOn ℚ A.col S ↔ ∀ x ∈ dependencies A, support x ⊆ S → x = 0 := by
  let B := A.submatrix id (Subtype.val : S → E)
  have restricted (x : E → ℚ) (off : restrictCoords ℚ Sᶜ x = 0) :
      A *ᵥ x = B *ᵥ restrictCoords ℚ S x :=
    funext fun i ↦ dotProduct_restrictCoords S (A i) x off
  change LinearIndependent ℚ B.col ↔ _
  rw [← mulVec_injective_iff,← coe_mulVecLin,← LinearMap.ker_eq_bot,
    ker_mulVecLin_eq_bot_iff]
  constructor
  · intro h x hx sub
    have off : restrictCoords ℚ Sᶜ x = 0 := by
      funext k
      exact not_not.mp fun hk ↦ k.property (sub hk)
    have inside := h _ ((restricted x off).symm.trans hx)
    funext k
    by_cases hk : k ∈ S
    · exact congrFun inside ⟨k,hk⟩
    exact congrFun off ⟨k,hk⟩
  intro h v hv
  obtain ⟨x,off,rfl⟩ := exists_zero_extension S v
  have zero : x = 0 := by
    refine h x ((restricted x off).trans hv) fun k hk ↦ ?_
    by_contra miss
    exact hk (congrFun off ⟨k,miss⟩)
  rw [zero,map_zero]

omit [Fintype E] in
private theorem basis_iff (A : Matrix (Fin p) E ℚ) (I : Fin p → E) :
    basisAt A I ↔ LinearIndependent ℚ (A.col ∘ I) := by
  rw [basisAt,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  rfl

theorem fundamental :
    open Finset in
    open Schur in
    ∀ {E : Type} [Fintype E] {p : ℕ} (A : Matrix (Fin p) E ℚ) (I : Fin p → E),
      basisAt A I → ∀ j ∉ Set.range I,
        ∃ x, atom (dependencies A) x ∧ OnBasis I j x := by
  intro E _ p A I h j hj
  have li := (basis_iff A I).mp h
  have indep := (linearIndepOn_range_iff li.injective.of_comp A.col).mpr li
  have span : Submodule.span ℚ (A.col '' Set.range I) = ⊤ := by
    rw [← Set.range_comp]
    exact li.span_eq_top_of_card_eq_finrank' (by simp)
  have dep : ¬ LinearIndepOn ℚ A.col (insert j (Set.range I)) := by
    intro hi
    exact hj ((linearIndepOn_insert_iff.mp hi).2 (by rw [span]; trivial))
  rw [independent_iff] at dep
  push Not at dep
  obtain ⟨y,hy,sub,ne⟩ := dep
  have unique (w) (hw : w ∈ dependencies A) (sw : support w ⊆ insert j (Set.range I))
      (zero : w j = 0) : w = 0 := by
    refine (independent_iff A _).mp indep w hw fun k hk ↦ ?_
    rcases sw hk with rfl | h
    · exact (hk zero).elim
    exact h
  have nz : y j ≠ 0 := fun e ↦ ne (unique _ hy sub e)
  let x := (y j)⁻¹ • y
  have mem : x ∈ dependencies A := (dependencies A).smul_mem _ hy
  have one : x j = 1 := inv_mul_cancel₀ nz
  have sx : support x ⊆ insert j (Set.range I) := by
    intro k hk
    exact sub (show y k ≠ 0 from fun e ↦ hk (by simp [x,e]))
  refine ⟨x,⟨mem,fun h ↦ one_ne_zero (one.symm.trans (congrFun h j)),?_⟩,one,hj,sx⟩
  intro w hw sw
  refine ⟨w j,sub_eq_zero.mp (unique _ ((dependencies A).sub_mem hw
    ((dependencies A).smul_mem _ mem)) ?_ (by simp [one]))⟩
  intro k hk
  apply sx
  by_contra miss
  have e : x k = 0 := not_not.mp miss
  have f : w k = 0 := not_not.mp fun h ↦ miss (sw h)
  exact hk (by simp [e,f])

theorem extend :
    open Finset in
    open Schur in
    ∀ {E : Type} [Fintype E] {p : ℕ} (A : Matrix (Fin p) E ℚ),
      LinearIndependent ℚ A.row → ∀ x, atom (dependencies A) x → ∀ j, x j = 1 →
        ∃ I, basisAt A I ∧ OnBasis I j x := by
  intro E _ p A full x hx j hj
  let S := support x \ {j}
  have indep : LinearIndepOn ℚ A.col S := by
    refine (independent_iff A S).mpr fun w hw sub ↦ ?_
    obtain ⟨c,rfl⟩ := hx.2.2 w hw fun _ h ↦ (sub h).1
    have zero : (c • x) j = 0 := not_not.mp fun h ↦ (sub h).2 rfl
    simp [hj] at zero
    rw [zero,zero_smul]
  obtain ⟨B,_,contains,spans,ind⟩ := exists_linearIndepOn_extension indep (Set.subset_univ S)
  have cover : Submodule.span ℚ (A.col '' B) = Submodule.span ℚ (Set.range A.col) := by
    rw [Set.image_univ] at spans
    exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr spans)
  have card : Fintype.card B = p := by
    have li : LinearIndependent ℚ (A.col ∘ (Subtype.val : B → E)) := ind
    rw [← finrank_span_eq_card li,Set.range_comp,Subtype.range_val,cover,
      ← rank_eq_finrank_span_cols,full.rank_matrix,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq card).symm
  let I := fun i ↦ (e i).val
  have outside : j ∉ B := by
    intro inside
    apply hx.2.1
    refine (independent_iff A B).mp ind x hx.1 fun k hk ↦ ?_
    by_cases h : k = j
    · exact h.symm ▸ inside
    exact contains ⟨hk,h⟩
  refine ⟨I,(basis_iff A I).mpr (ind.comp e e.injective),hj,?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact outside (e i).property
  intro k hk
  by_cases h : k = j
  · exact .inl h
  obtain ⟨i,hi⟩ := e.surjective ⟨k,contains ⟨hk,h⟩⟩
  exact .inr ⟨i,congrArg Subtype.val hi⟩

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Residual directions on arbitrary private bases -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ}

/-- A zero or one dimensional interface can be padded with zero public columns. -/
def complete (K : Submodule ℚ (E → ℚ)) (f g : Form E) (u v : Fin t → ℚ) :=
  (u = 0 ∧ v = 0) ∨
  (v = 0 ∧ active K f ∧ ¬ active K g) ∨
  (active K f ∧ active K g ∧ active K (f-g))

def sends (K : Submodule ℚ (E → ℚ)) (B : Matrix (Fin t) E ℚ)
    (f g : Form E) (u v : Fin t → ℚ) :=
  ∀ x ∈ K, B *ᵥ x = f x • u + g x • v

structure Channels (A : Matrix (Fin p) E ℚ) (B : Matrix (Fin t) E ℚ)
    (u v : Fin t → ℚ) (f g : Form E) : Prop where
  basis : LinearIndependent ℚ A.row
  unit : unitFull A
  connected : linked (dependencies A)
  tri : triangle (dependencies A) f g
  reach : complete (dependencies A) f g u v
  output : sends (dependencies A) B f g u v

def Family (A : Matrix (Fin p) E ℚ) (B : Matrix (Fin t) E ℚ) :=
  {S | ∃ I, basisAt A I ∧ S = Set.range (Schur.residual A B I).col}

structure Profile {ι : Type} (W : Set (Set (ι → ℚ))) (u v : ι → ℚ) : Prop where
  available : W.Nonempty
  subset : ∀ D ∈ W, ∀ x ∈ D, permits (Set.range (trio u v)) x
  each : ∀ i, ∃ D ∈ W, permits D (trio u v i)
  pair : ∀ D ∈ W, TwoOfThree D u v

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Replacing a triangular interface in all full minors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {ι E : Type} [Fintype ι] [DecidableEq ι]

def image {ι ι' : Type} (W : Set (Set (ι → ℚ))) (f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ)) :=
  Set.image (Set.image f) W

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Eliminating one private block in the presence of arbitrary remaining columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {ι E Y : Type} {p t q : ℕ}

def namedMatrix (u v : ι → ℚ) : Matrix ι (Fin 3) ℚ := (Matrix.of (trio u v))ᵀ

def padded (t q : ℕ) : (Fin t → ℚ) →ₗ[ℚ] (Fin t ⊕ Fin q → ℚ) where
  toFun x := Sum.elim x 0
  map_add' _ _ := by ext (i|i) <;> simp
  map_smul' _ _ := by ext (i|i) <;> simp

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Eliminating an empty row block and comparing the two displays -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Schur GroupConstrainedIP.MinorBounds

theorem permute {R S E F : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M : Matrix R E ℚ) (e : S ≃ R) (f : F ≃ E) :
    magnitudes (M.submatrix e f) = magnitudes M := by
  ext d
  constructor
  · rintro ⟨nz,g,hg⟩
    refine ⟨nz,f ∘ g ∘ e.symm,?_⟩
    have eq : (M.submatrix id (f ∘ g ∘ e.symm)).submatrix e e =
        (M.submatrix e f).submatrix id g := by
      ext i j
      simp
    rw [← det_submatrix_equiv_self e,eq,hg]
  rintro ⟨nz,g,hg⟩
  refine ⟨nz,f.symm ∘ g ∘ e,?_⟩
  have eq : (M.submatrix e f).submatrix id (f.symm ∘ g ∘ e) =
      (M.submatrix id g).submatrix e e := by
    ext i j
    simp
  rw [eq,det_submatrix_equiv_self,hg]

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Substitution data for zero, one or two independent port rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ}
abbrev rat (T : Matrix (Fin p) E ℤ) := T.map (Int.castRingHom ℚ)

def inject (a b : E → ℤ) (u v : Fin t → ℚ) : Matrix (Fin t) E ℚ :=
  Matrix.of fun i j ↦ u i * (a j : ℚ) + v i * (b j : ℚ)

inductive Given (T : Matrix (Fin p) E ℤ) : (E → ℤ) → (E → ℤ) → (Fin t → ℚ) → (Fin t → ℚ) → Prop
  | none (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (rat T).row) :
    Given T 0 0 0 0
  | edge (a : E → ℤ) (u : Fin t → ℚ) (tu : (PortSign.append T a).IsTotallyUnimodular)
      (full : LinearIndependent ℚ (rat (PortSign.append T a)).row) :
    Given T a 0 u 0
  | pair (a b : E → ℤ) (u v : Fin t → ℚ) (tu : (layout T a b).IsTotallyUnimodular)
      (full : LinearIndependent ℚ (rat (twin T a b)).row) :
    Given T a b u v

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Integral private blocks with up to two independent readings -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Binary Schur PortSign

variable {E : Type} {p t : ℕ} {T : Matrix (Fin p) E ℤ} {a b : E → ℤ}

private theorem unit_of_tu (tu : T.IsTotallyUnimodular) : unitFull (rat T) := by
  intro I nz
  have eq : (rat T).submatrix id I = (T.submatrix id I).map fun z ↦ (z : ℚ) := rfl
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin p) id I
  rw [eq,← Int.cast_det,← hs] at nz ⊢
  cases s <;> norm_num
  norm_num at nz

private theorem tailFull (full : LinearIndependent ℚ (rat (PortSign.append T a)).row) :
    LinearIndependent ℚ (rat T).row :=
  full.comp Fin.succ (Fin.succ_injective _)

variable [Fintype E]

private theorem output (a b : E → ℤ) (u v : Fin t → ℚ) :
    sends (dependencies (rat T)) (inject a b u v) (observe a) (observe b) u v := by
  intro x _
  funext i
  simp only [mulVec,dotProduct,inject,Matrix.of_apply,observe,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum]
  ring

private theorem observation_zero : observe (0 : E → ℤ) = 0 := by
  ext x
  simp [observe,dotProduct]

/-- Full row rank allows either reading to be prescribed while the
private rows vanish. -/
private theorem prescribe (full : LinearIndependent ℚ (rat (twin T a b)).row) (s t : ℚ) :
    ∃ x ∈ dependencies (rat T), observe a x = s ∧ observe b x = t := by
  obtain ⟨x,hx⟩ := full.mulVec_surjective (Fin.cons s (Fin.cons t (0 : Fin p → ℚ)))
  refine ⟨x,?_,congrFun hx 0,congrFun hx (Fin.succ 0)⟩
  exact funext fun i ↦ congrFun hx i.succ.succ

theorem integral :
    open Finset Module Function in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {p t : ℕ} {T : Matrix (Fin p) E ℤ} {a b : E → ℤ}
      {u v : Fin t → ℚ}, Given T a b u v → linked (dual (Cap.rowSpace T)) →
      Channels (rat T) (inject a b u v) u v (observe a) (observe b) := by
  intro E _ p t T a b u v given conn
  have ker : dual (Cap.rowSpace T) = dependencies (rat T) := Cap.dual_rowSpace T
  rw [ker] at conn
  have zero : channel (dependencies (rat T)) 0 := fun _ _ _ _ ↦ .inl rfl
  cases given with
  | none tu full =>
    refine ⟨full,unit_of_tu tu,conn,?_,.inl ⟨rfl,rfl⟩,output 0 0 0 0⟩
    rw [observation_zero,triangle,sub_zero]
    exact ⟨zero,zero,zero⟩
  | edge a u tu full =>
    have ch := channelTU T a tu
    rw [ker] at ch
    refine ⟨tailFull full,unit_of_tu (tu.submatrix Fin.succ id),conn,?_,?_,output a 0 u 0⟩
    · rw [observation_zero,triangle,sub_zero]
      exact ⟨ch,zero,ch⟩
    obtain ⟨x,hx⟩ := full.mulVec_surjective (Fin.cons 1 (0 : Fin p → ℚ))
    have mem : x ∈ dependencies (rat T) := funext fun i ↦ congrFun hx i.succ
    have eq : observe a x = 1 := congrFun hx 0
    rw [observation_zero]
    exact .inr (.inl ⟨rfl,⟨x,mem,eq.trans_ne one_ne_zero⟩,fun ⟨_,_,ne⟩ ↦ ne rfl⟩)
  | pair a b u v tu full =>
    have tri := readTriangle T a b tu
    rw [ker] at tri
    have privateTU : T.IsTotallyUnimodular :=
      tu.submatrix (fun i : Fin p ↦ i.succ.succ) Sum.inl
    refine ⟨tailFull (tailFull full),unit_of_tu privateTU,conn,tri,.inr (.inr ?_),output a b u v⟩
    obtain ⟨x,hx,xa,xb⟩ := prescribe full 1 0
    obtain ⟨y,hy,_,yb⟩ := prescribe full 0 1
    exact ⟨⟨x,hx,xa.trans_ne one_ne_zero⟩,⟨y,hy,yb.trans_ne one_ne_zero⟩,
      ⟨x,hx,by simp [xa,xb]⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Independent triangular substitutions on disjoint blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {I : Type} {E : I → Type} {p : I → ℕ} {Y : Type} {t : ℕ}

/-- Private integral rows and a pair of channels into the same public row set.
An unused channel has zero reading and zero public column. -/
structure Part (E : Type) (p t : ℕ) where
  T : Matrix (Fin p) E ℤ
  a : E → ℤ
  b : E → ℤ
  u : Fin t → ℚ
  v : Fin t → ℚ

def Part.Good {E : Type} [Fintype E] {p : ℕ} (P : Part E p t) :=
  Given P.T P.a P.b P.u P.v ∧ linked (dual (Cap.rowSpace P.T))

abbrev Parts (E : I → Type) (p : I → ℕ) (t : ℕ) := ∀ i : I, Part (E i) (p i) t
abbrev Rows (p : I → ℕ) := Σ i, Fin (p i)

def privateRows (P : Parts E p t) : Matrix (Rows p) (Σ i, E i) ℚ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then (P i.1).T i.2 (h.symm ▸ j.2) else 0

def readings (P : Parts E p t) : Matrix (Fin t) (Σ i, E i) ℚ :=
  Matrix.of fun r j ↦
    let B := P j.1
    inject B.a B.b B.u B.v r j.2

def ports (P : Parts E p t) : Matrix (Fin t) (I × Fin 3) ℚ :=
  Matrix.of fun r j ↦ namedMatrix (P j.1).u (P j.1).v r j.2

def expanded (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :=
  fromBlocks (readings P) C (privateRows P) 0

def compact (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :=
  (ports P).fromCols C

def tail (i : I) (P : Parts E p t) :
    Parts (fun j : {j // j ≠ i} ↦ E j) (fun j ↦ p j) t := fun j ↦ P j

def attached (i : I) (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :=
  (namedMatrix (P i).u (P i).v).fromCols C

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Eliminating a finite family of disjoint private blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Schur GroupConstrainedIP.MinorBounds

theorem peel :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (i : I) (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      magnitudes (compact P C) = magnitudes (compact (tail i P) (attached i P C)) := by
  intro I Y _ _ E _ p t i P C
  rw [← volumeRange,← volumeRange]
  apply congrArg volumes
  ext z
  constructor
  · rintro ⟨(⟨j,k⟩|y),rfl⟩
    · by_cases e : j = i
      · subst j
        exact ⟨.inr (.inl k),rfl⟩
      exact ⟨.inl (⟨j,e⟩,k),rfl⟩
    exact ⟨.inr (.inr y),rfl⟩
  rintro ⟨(⟨j,k⟩|k|y),rfl⟩
  · exact ⟨.inl (j.val,k),rfl⟩
  · exact ⟨.inl (i,k),rfl⟩
  exact ⟨.inr y,rfl⟩

private theorem empty {I Y : Type} [Fintype I] [DecidableEq I] [IsEmpty I]
    {E : I → Type} {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :
    magnitudes (expanded P C) = magnitudes (compact P C) := by
  let e : Fin t ≃ (Fin t ⊕ Rows p) := (Equiv.sumEmpty _ _).symm
  let f : Y ≃ ((Σ i, E i) ⊕ Y) := (Equiv.emptySum _ _).symm
  let g : Y ≃ ((I × Fin 3) ⊕ Y) := (Equiv.emptySum _ _).symm
  have h₁ : (expanded P C).submatrix e f = C := by ext; rfl
  have h₂ : (compact P C).submatrix (Equiv.refl _) g = C := by ext; rfl
  rw [← permute _ e f,h₁,← permute (compact P C) (Equiv.refl _) g,h₂]

theorem multipleOf (h : (
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (i : I) (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (P i).Good → magnitudes (expanded P C) = magnitudes (expanded (tail i P) (attached i P C)))) :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → magnitudes (expanded P C) = magnitudes (compact P C) := by
  intro I Y _ _ E _ p t P C good
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I Y with
  | ind n ih =>
    cases isEmpty_or_nonempty I with
    | inl none => exact empty P C
    | inr some =>
      obtain ⟨i⟩ := some
      have small : Fintype.card {j // j ≠ i} < n :=
        hn ▸ Fintype.card_subtype_lt (x := i) (by simp)
      rw [h i P C (good i),peel i P C]
      exact ih _ small (tail i P) (attached i P C) (fun j ↦ good j.val) rfl

theorem multipleSpectraOf (h : (
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → magnitudes (expanded P C) = magnitudes (compact P C))) :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → LinearIndependent ℚ (compact P C).row →
      LinearIndependent ℚ (expanded P C).row ∧
      Cap.spectrum (Display.space (expanded P C)) = Cap.spectrum (Display.space (compact P C)) ∧
      Cap.rho (Display.space (expanded P C)) = Cap.rho (Display.space (compact P C)) := by
  intro I Y _ _ _ E _ p t P C good full
  have eq := h P C good
  have ne : (magnitudes (expanded P C)).Nonempty := by
    rw [eq]
    obtain ⟨J,hJ⟩ := (independent_iff_square (compact P C)ᵀ).mp full
    rw [← transpose_submatrix,det_transpose] at hJ
    exact ⟨_,abs_ne_zero.mpr hJ,J,rfl⟩
  refine ⟨?_,Display.spectrum_eq eq ne,Display.rho_eq eq ne⟩
  obtain ⟨_,nz,J,rfl⟩ := ne
  let eval : ((Σ i, E i) ⊕ Y → ℚ) →ₗ[ℚ] (Fin t ⊕ Rows p → ℚ) :=
    { toFun := fun x ↦ x ∘ J
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearIndependent.of_comp eval
  exact linearIndependent_rows_of_det_ne_zero
    (A := (expanded P C).submatrix id J) (abs_ne_zero.mp nz)

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Primitive circuits of a collection of independent blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

open Circuits

variable {I : Type} {E : I → Type} {p : I → ℕ} {Y : Type} {t : ℕ}

abbrev Labels (E : I → Type) (Y : Type) := (Σ i, E i) ⊕ Y

def own : Labels E Y → I ⊕ Y := Sum.map Sigma.fst id

def privateMat (P : Parts E p t) (Y : Type) : Matrix (Rows p) (Labels E Y) ℤ :=
  fromCols (Matrix.of fun i j ↦ if h : i.1 = j.1 then
    (P i.1).T i.2 (h.symm ▸ j.2) else 0) 0

def readingMat (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) := (readings P).fromCols C

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Passing from the integral circuit API to rational dependencies -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

open Circuits

theorem circuitAtom :
    ∀ {E R : Type} [Fintype E] (T : Matrix R E ℤ) (z : E → ℤ),
      Circuit (null T) z → atom (LinearMap.ker (T.map (Int.castRingHom ℚ)).mulVecLin)
        (fun j ↦ (z j : ℚ)) := by
  intro E R _ T z hz
  obtain ⟨i,h⟩ := exists_coord (realVec_eq_zero.not.mp hz.elementary.ne)
  have hi : (z i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h
  refine ⟨?_,fun e ↦ hi (congrFun e i),?_⟩
  · change T.map (Int.castRingHom ℚ) *ᵥ (fun j ↦ (z j : ℚ)) = 0
    ext k
    simpa [mulVec,dotProduct] using congrArg (fun v ↦ ((v k : ℤ) : ℚ))
      (mem_null.mp hz.elementary.mem)
  intro x hx sub
  let y : E → ℝ := fun j ↦ (x j : ℝ)
  have mem : y ∈ null T := by
    change realMat T *ᵥ y = 0
    change T.map (Int.castRingHom ℚ) *ᵥ x = 0 at hx
    ext k
    simpa [mulVec,dotProduct,realMat,y] using congrArg (fun v ↦ ((v k : ℚ) : ℝ)) hx
  have sm : support y ⊆ support (realVec z) := by
    intro j hj
    have h' := sub (show j ∈ support x from fun e ↦ hj (by simp [y,e]))
    simpa [Function.mem_support,realVec] using h'
  obtain ⟨a,ha⟩ := hz.elementary.line mem sm
  have eq (j) : (x j : ℝ) = a * (z j : ℝ) := congrFun ha j
  refine ⟨x i / z i,?_⟩
  ext j
  change x j = x i / (z i : ℚ) * (z j : ℚ)
  rw [div_mul_eq_mul_div,eq_div_iff hi]
  have e : (x j : ℝ) * z i = (x i : ℝ) * z j := by rw [eq,eq]; ring
  exact_mod_cast e

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Reading a primitive circuit supported in one block -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Circuits PortSign Function

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

private theorem blockLabel_inj (i : I) :
    Injective (fun j : E i ↦ (Sum.inl ⟨i,j⟩ : Labels E Y)) := by
  intro j k he
  simpa using he

private theorem block_support {i : I} {z : Labels E Y → ℚ}
    (h : ∀ j, z j ≠ 0 → own j = .inl i) :
    support z ⊆ Set.range (fun j : E i ↦ (Sum.inl ⟨i,j⟩ : Labels E Y)) := by
  rintro (⟨k,j⟩|y) nz
  · have e : k = i := Sum.inl.inj (h _ nz)
    subst k
    exact ⟨j,rfl⟩
  cases h _ nz

variable [Fintype Y] [Fintype I] [∀ i, Fintype (E i)]

private theorem single_mul {R : Type} (M : Matrix R (Labels E Y) ℚ)
    (i : I) (z : Labels E Y → ℚ) (h : ∀ j, z j ≠ 0 → own j = .inl i) :
    M *ᵥ z = M.submatrix id (fun j : E i ↦ .inl ⟨i,j⟩) *ᵥ
      (fun j ↦ z (.inl ⟨i,j⟩)) := by
  funext r
  symm
  refine Fintype.sum_of_injective _ (blockLabel_inj (E := E) (Y := Y) i) _ _
    ?_ (fun _ ↦ rfl)
  intro j out
  rw [show z j = 0 from by_contra fun nz ↦ out (block_support h nz),mul_zero]

theorem readingMat_block (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
    (i : I) (z : Labels E Y → ℚ) (h : ∀ j, z j ≠ 0 → own j = .inl i) :
    readingMat P C *ᵥ z =
      inject (P i).a (P i).b (P i).u (P i).v *ᵥ (fun j ↦ z (.inl ⟨i,j⟩)) :=
  single_mul _ i _ h

private theorem local_atom [DecidableEq I] (acrossBlocks : (
    open Finset Module in
    open Binary Schur in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t), ∀ z : Labels E Y → ℤ,
      privateMat P Y *ᵥ z = 0 ↔
      ∀ i, (P i).T *ᵥ (fun j ↦ z (.inl ⟨i,j⟩)) = 0)) (atomOf : (
    open Finset Module in
    open Binary Schur in
    open scoped Classical in
    ∀ {E R : Type} [Fintype E] (T : Matrix R E ℤ) (z : E → ℤ),
      Circuit (null T) z → atom (LinearMap.ker (T.map (Int.castRingHom ℚ)).mulVecLin)
        (fun j ↦ (z j : ℚ))))
    (P : Parts E p t) (i : I) (z : Labels E Y → ℤ)
    (hz : Circuit (null (privateMat P Y)) z) (ownZ : ∀ j, z j ≠ 0 → own j = .inl i) :
    atom (dependencies (rat (P i).T)) (fun j ↦ (z (.inl ⟨i,j⟩) : ℚ)) := by
  let f : E i → Labels E Y := fun j ↦ .inl ⟨i,j⟩
  have inj : Injective f := blockLabel_inj i
  have global := atomOf _ _ hz
  refine ⟨?_,?_,?_⟩
  · have ker := (acrossBlocks P z).mp (mem_null.mp hz.elementary.mem) i
    exact funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec (P i).T (z ∘ f) j).symm.trans
      (by simp [show (P i).T *ᵥ (z ∘ f) = 0 from ker])
  · intro zero
    apply global.2.1
    funext j
    by_cases nz : z j = 0
    · simp [nz]
    obtain ⟨k,rfl⟩ := block_support (z := fun j ↦ (z j : ℚ))
      (fun j hj ↦ ownZ j (by simpa using hj)) (show (z j : ℚ) ≠ 0 by simpa)
    exact congrFun zero k
  intro y hy sub
  let w := Function.extend f y (0 : Labels E Y → ℚ)
  have at_f (j) : w (f j) = y j := inj.extend_apply y 0 j
  have supp {j} (nz : w j ≠ 0) : j ∈ Set.range f := by
    by_contra out
    exact nz (Function.extend_apply' _ _ _ out)
  have lab (j) (nz : w j ≠ 0) : own j = .inl i := by
    obtain ⟨k,rfl⟩ := supp nz
    rfl
  have mem : (privateMat P Y).map (Int.castRingHom ℚ) *ᵥ w = 0 := by
    rw [single_mul _ i w lab,show (fun j ↦ w (.inl ⟨i,j⟩)) = y from funext at_f]
    funext ⟨l,k⟩
    by_cases eq : l = i
    · subst l
      have ker : rat (P i).T *ᵥ y = 0 := hy
      simpa [mulVec,dotProduct,privateMat,rat] using congrFun ker k
    simp [mulVec,dotProduct,privateMat,eq]
  obtain ⟨a,eq⟩ := global.2.2 w mem (by
    intro j hj
    obtain ⟨k,rfl⟩ := supp hj
    exact sub (show y k ≠ 0 by rw [← at_f]; exact hj))
  exact ⟨a,funext fun k ↦ (at_f k).symm.trans (congrFun eq (f k))⟩

theorem exportOf (tu : (
    open Finset Module in
    open Binary Schur in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t), (∀ i, (P i).Good) →
      (privateMat P Y).IsTotallyUnimodular)) (acrossBlocks : (
    open Finset Module in
    open Binary Schur in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t), ∀ z : Labels E Y → ℤ,
      privateMat P Y *ᵥ z = 0 ↔
      ∀ i, (P i).T *ᵥ (fun j ↦ z (.inl ⟨i,j⟩)) = 0)) (atomOf : (
    open Finset Module in
    open Binary Schur in
    open scoped Classical in
    ∀ {E R : Type} [Fintype E] (T : Matrix R E ℤ) (z : E → ℤ),
      Circuit (null T) z → atom (LinearMap.ker (T.map (Int.castRingHom ℚ)).mulVecLin)
        (fun j ↦ (z j : ℚ)))) :
    open Finset Module in
    open Binary Schur in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → ∀ z : Labels E Y → ℤ, Circuit (null (privateMat P Y)) z →
      ∀ b, (∀ j, z j ≠ 0 → own j = b) →
        let val := readingMat P C *ᵥ (fun j ↦ (z j : ℚ))
        match b with
        | .inl i => permits (Set.range (trio (P i).u (P i).v)) val
        | .inr y => permits {C.col y} val := by
  intro I Y _ _ _ E _ p t P C good z hz b ownZ
  have unit := (TrimodularIP.Sites.UnitSpace.of_null (tu P good)).unit z hz
  cases b with
  | inl i =>
    let x := fun j : E i ↦ (z (.inl ⟨i,j⟩) : ℚ)
    have hx := local_atom acrossBlocks atomOf P i z hz ownZ
    have ch := integral (good i).1 (good i).2
    dsimp only
    rw [readingMat_block P C i _ (fun j hj ↦ ownZ j (by simpa using hj)),ch.output x hx.1]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx.2.1
    have abs : |x j| = 1 := by
      have nz : z (.inl ⟨i,j⟩) ≠ 0 := by simpa using hj
      have le := unit (.inl ⟨i,j⟩)
      have he := le_antisymm le (Int.add_one_le_of_lt (abs_pos.mpr nz))
      unfold x
      exact_mod_cast he
    rcases directions ch.tri x hx j hj with ⟨a,b⟩ | ⟨k,c,hc,eq⟩
    · exact Or.inl (by simp [a,b])
    have form : observe (P i).a x • (P i).u + observe (P i).b x • (P i).v =
        c • trio (P i).u (P i).v k := by
      rw [show observe (P i).a x = _ from congrArg Prod.fst eq,
        show observe (P i).b x = _ from congrArg Prod.snd eq]
      fin_cases k <;> simp [trio,named,smul_add]
    rw [form]
    rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (hc.trans abs) with rfl|rfl
    · exact .inr (.inl ⟨k,(one_smul _ _).symm⟩)
    exact .inr (.inr ⟨k,by simp⟩)
  | inr y =>
    have eq : readingMat P C *ᵥ (fun j ↦ (z j : ℚ)) =
        (z (.inr y) : ℚ) • C.col y := by
      funext r
      rw [mulVec,dotProduct,Finset.sum_eq_single (.inr y)]
      · exact mul_comm _ _
      · intro j _ ne
        have zero : z j = 0 := by
          by_contra nz
          cases j with
          | inl j => cases ownZ _ nz
          | inr k => exact ne (congrArg Sum.inr (Sum.inr.inj (ownZ _ nz)))
        simp [zero]
      simp
    have le := abs_le.mp (unit (.inr y))
    dsimp only
    rw [eq]
    rcases show z (.inr y) = 0 ∨ z (.inr y) = 1 ∨ z (.inr y) = -1 by omega with h|h|h <;>
      simp [permits,h]

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Replacing a missing triangular column in a nonsingular minor -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix

variable {ι : Type} {D : Set (ι → ℚ)}

private theorem neg_permits {z : ι → ℚ} (h : permits D z) : permits D (-z) := by
  unfold permits at *
  rw [neg_eq_zero, neg_neg]
  exact h.imp_right Or.symm

private theorem repair (u v : ι → ℚ) (i j : Fin 3) (ne : i ≠ j)
    (ok : ∀ k, k ≠ i → permits D (trio u v k)) :
    ∃ c : ℚ, permits D (trio u v i + c • trio u v j) := by
  fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
  · exact ⟨1,by simpa [trio] using ok 2 (by decide)⟩
  · exact ⟨-1,by simpa [trio] using neg_permits (ok 1 (by decide))⟩
  · exact ⟨1,by simpa [trio,add_comm] using ok 2 (by decide)⟩
  · exact ⟨-1,by simpa [trio,add_comm] using neg_permits (ok 0 (by decide))⟩
  · exact ⟨-1,by simpa [trio,add_comm,add_assoc,add_left_comm] using ok 1 (by decide)⟩
  · exact ⟨-1,by simpa [trio] using ok 0 (by decide)⟩

variable [Fintype ι] [DecidableEq ι]

private theorem exchangeCol (transfer : (
    open Finset Module Function in
    open Binary Schur PortSign in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ} {D : Set (ι → ℚ)},
      M.det ≠ 0 → (∀ j, permits D (M.col j)) → |M.det| ∈ volumes D)) {M : Matrix ι ι ℚ} (nz : M.det ≠ 0)
    {j k : ι} (ne : j ≠ k) (rest : ∀ l, l ≠ j → permits D (M.col l))
    (c : ℚ) (good : permits D (M.col j + c • M.col k)) : |M.det| ∈ volumes D := by
  let z := M.col j + c • M.col k
  have dup : (M.updateCol j (M.col k)).det = 0 := by
    exact det_zero_of_column_eq ne (fun i ↦ by simp [updateCol_ne ne.symm])
  have same : M.updateCol j (M.col j) = M := by
    ext i l
    by_cases e : l = j <;> simp [e, updateCol_ne]
  have eq : (M.updateCol j z).det = M.det := by
    unfold z
    rw [det_updateCol_add,det_updateCol_smul,dup,same,mul_zero,add_zero]
  rw [← eq]
  apply transfer (eq.symm ▸ nz)
  intro l
  by_cases e : l = j
  · subst l
    have : (M.updateCol j z).col j = z := funext fun _ ↦ by simp
    exact this.symm ▸ good
  have : (M.updateCol j z).col l = M.col l := funext fun _ ↦ by simp [updateCol_ne e]
  rw [this]
  exact rest l e

theorem exchangeOf (transfer : (
    open Finset Module Function in
    open Binary Schur PortSign in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ} {D : Set (ι → ℚ)},
      M.det ≠ 0 → (∀ j, permits D (M.col j)) → |M.det| ∈ volumes D)) :
    open Finset Module Function in
    open Binary Schur PortSign in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℚ)
      {W S : Set (ι → ℚ)} (M : Matrix ι ι ℚ),
      TwoOfThree W u v → M.det ≠ 0 → (∀ j, M.col j ∈ Set.range (trio u v) ∪ S) →
      (∃ i j, i ≠ j ∧ M.col i ∈ Set.range (trio u v) ∧ M.col j ∈ Set.range (trio u v)) →
      |M.det| ∈ volumes (W ∪ S) := by
  rintro ι _ _ u v W S M ⟨a,b,ab,ha,hb⟩ nz cols ⟨s,t,st,hs,ht⟩
  by_cases all : ∀ j, permits (W ∪ S) (M.col j)
  · exact transfer nz all
  push Not at all
  obtain ⟨j,bad⟩ := all
  have lift (z) (h : permits W z) : permits (W ∪ S) z :=
    h.imp_right (Or.imp Or.inl Or.inl)
  obtain ⟨i,hi⟩ := (cols j).resolve_right fun h ↦ bad (.inr (.inl (.inr h)))
  have ia : i ≠ a := fun e ↦ bad (hi ▸ e.symm ▸ lift _ ha)
  have ib : i ≠ b := fun e ↦ bad (hi ▸ e.symm ▸ lift _ hb)
  have ok (k) (ne : k ≠ i) : permits (W ∪ S) (trio u v k) := by
    have three : ∀ i a b k : Fin 3, i ≠ a → i ≠ b → a ≠ b → k ≠ i → k = a ∨ k = b := by decide
    rcases three i a b k ia ib ab ne with rfl|rfl
    · exact lift _ ha
    exact lift _ hb
  have diff (l) (ne : l ≠ j) (d) (hd : trio u v d = M.col l) : d ≠ i := by
    rintro rfl
    exact nz (det_zero_of_column_eq ne (fun r ↦ congrFun (hd.symm.trans hi) r))
  have rest (l) (ne : l ≠ j) : permits (W ∪ S) (M.col l) := by
    rcases cols l with ⟨d,hd⟩ | h
    · exact hd ▸ ok d (diff l ne d hd)
    exact .inr (.inl (.inr h))
  have alt : ∃ k, k ≠ j ∧ M.col k ∈ Set.range (trio u v) := by
    by_cases e : s = j
    · subst s
      exact ⟨t,st.symm,ht⟩
    exact ⟨s,e,hs⟩
  obtain ⟨k,ne,d,hd⟩ := alt
  obtain ⟨c,good⟩ := repair u v i d (diff k ne d hd).symm ok
  rw [hi,hd] at good
  exact exchangeCol transfer nz ne.symm rest c good

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Reading circuits in a Schur complement -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem clear :
    ∀ {E : Type} [Fintype E] {p t : ℕ} (A : Matrix (Fin p) E ℚ) (B : Matrix (Fin t) E ℚ)
      (I : Fin p → E), basisAt A I →
      (∀ i, (residual A B I).col (I i) = 0) ∧
      (∀ x ∈ dependencies A, residual A B I *ᵥ x = B *ᵥ x) ∧
      ∀ j x, x ∈ dependencies A → OnBasis I j x → (residual A B I).col j = B *ᵥ x := by
  intro E _ p t A B I basis
  have ident : (Schur.residual A B I).submatrix id I = 0 := by
    unfold Schur.residual
    simp only [submatrix_sub,Pi.sub_apply]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr basis),Matrix.mul_one,sub_self]
  have zero (i) : (Schur.residual A B I).col (I i) = 0 :=
    funext fun j ↦ congrArg (fun Z ↦ Z j i) ident
  have agree (x) (hx : x ∈ dependencies A) : Schur.residual A B I *ᵥ x = B *ᵥ x := by
    change A *ᵥ x = 0 at hx
    rw [Schur.residual,sub_mulVec,← Matrix.mulVec_mulVec,hx,mulVec_zero,sub_zero]
  refine ⟨zero,agree,?_⟩
  intro j x hx onb
  rw [← agree x hx]
  ext i
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single j]
  · simp [onb.1]
  · intro k _ ne
    by_cases h : x k = 0
    · rw [h,mul_zero]
    obtain ⟨u,rfl⟩ := (onb.2.2 (show k ∈ support x from h)).resolve_left ne
    exact mul_eq_zero_of_left (congrFun (zero u) i) _
  simp

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Substitution against arbitrary exterior columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem exchange :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℚ)
      {W S : Set (ι → ℚ)} (M : Matrix ι ι ℚ),
      TwoOfThree W u v → M.det ≠ 0 → (∀ j, M.col j ∈ Set.range (trio u v) ∪ S) →
      (∃ i j, i ≠ j ∧ M.col i ∈ Set.range (trio u v) ∧ M.col j ∈ Set.range (trio u v)) →
      |M.det| ∈ volumes (W ∪ S) := exchangeOf permitted

theorem permits.mono {ι : Type} {S T : Set (ι → ℚ)} {x : ι → ℚ} (h : permits S x)
    (le : S ⊆ T) : permits T x :=
  h.imp id fun h ↦ h.imp (fun hx ↦ le hx) fun hx ↦ le hx

theorem useProfile :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W : Set (Set (ι → ℚ))} {u v : ι → ℚ},
      Profile W u v → ∀ S : Set (ι → ℚ),
        volumes (Set.range (trio u v) ∪ S) = {d | ∃ D ∈ W, d ∈ volumes (D ∪ S)} := by
  intro ι _ _ W u v P S
  ext d
  constructor
  · rintro ⟨ne,M,cols,eq⟩
    have nz : M.det ≠ 0 := by simpa [← eq] using ne
    obtain ⟨A,hA⟩ := P.available
    rw [← eq]
    by_cases two : ∃ i j, i ≠ j ∧ M.col i ∈ Set.range (trio u v) ∧ M.col j ∈ Set.range (trio u v)
    · exact ⟨A,hA,exchange u v M (P.pair _ hA) nz cols two⟩
    by_cases any : ∃ i, M.col i ∈ Set.range (trio u v)
    · obtain ⟨i,z,hz⟩ := any
      obtain ⟨B,hB,h⟩ := P.each z
      refine ⟨B,hB,permitted nz fun j ↦ ?_⟩
      by_cases e : i = j
      · rw [← e,← hz]
        exact h.mono Set.subset_union_left
      exact .inr (.inl (.inr ((cols j).resolve_left fun g ↦ two ⟨i,j,e,⟨z,hz⟩,g⟩)))
    exact ⟨A,hA,permitted nz fun j ↦
      .inr (.inl (.inr ((cols j).resolve_left fun g ↦ any ⟨j,g⟩)))⟩
  rintro ⟨D,hD,h⟩
  apply of_permits _ h
  intro x hx
  rcases hx with a|a
  · exact (P.subset D hD x a).mono Set.subset_union_left
  exact .inr (.inl (.inr a))

private theorem trio_map {ι ι' : Type} (u v : ι → ℚ) (f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ))
    (i : Fin 3) : f (trio u v i) = trio (f u) (f v) i := by
  fin_cases i <;> simp [trio]

private theorem push {ι ι' : Type} {D : Set (ι → ℚ)} (f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ))
    {x : ι → ℚ} (h : permits D x) : permits (f '' D) (f x) := by
  rcases h with rfl|h|h
  · exact .inl (map_zero _)
  · exact .inr (.inl ⟨_,h,rfl⟩)
  exact .inr (.inr ⟨_,h,map_neg _ _⟩)

theorem mapProfile :
    ∀ {ι ι' : Type} {W : Set (Set (ι → ℚ))} {u v : ι → ℚ},
      Profile W u v → ∀ f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ), Profile (image W f) (f u) (f v) := by
  intro ι ι' W u v P f
  refine ⟨P.available.image _,?_,?_,?_⟩
  · rintro _ ⟨D,hD,rfl⟩ _ ⟨x,hx,rfl⟩
    apply (push f (P.subset _ hD _ hx)).mono
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(trio_map ..).symm⟩
  · intro i
    obtain ⟨D,hD,h⟩ := P.each i
    exact ⟨_,⟨D,hD,rfl⟩,by rw [← trio_map]; exact push _ h⟩
  rintro _ ⟨D,hD,rfl⟩
  obtain ⟨i,j,ne,a,b⟩ := P.pair D hD
  exact ⟨i,j,ne,by rw [← trio_map]; exact push _ a,by rw [← trio_map]; exact push _ b⟩

theorem profileOf (a : (
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → ∀ D ∈ Family A B, ∀ x ∈ D, permits (Set.range (trio u v)) x)) (b : (
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → ∀ i, ∃ D ∈ Family A B, permits D (trio u v i))) (c : (
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → ∀ D ∈ Family A B, TwoOfThree D u v)) :
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → Profile (Family A B) u v := by
  intro E _ p t A B u v f g h
  obtain ⟨D,m,_⟩ := b h 0
  exact ⟨⟨D,m⟩,a h,b h,c h⟩

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Individual directions of residual columns -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Function PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E}

private theorem image_named (ch : Channels A B u v f g) {x : E → ℚ}
    (hx : x ∈ dependencies A) {a : ℚ} {i : Fin 3} (eq : (f x,g x) = a • named i) :
    B *ᵥ x = a • trio u v i := by
  rw [ch.output x hx,show f x = _ from congrArg Prod.fst eq,
    show g x = _ from congrArg Prod.snd eq]
  fin_cases i <;> simp [trio,named,smul_add]

theorem residualSubset :
    open Finset Module in
    open Binary Schur in
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → ∀ D ∈ Family A B, ∀ x ∈ D, permits (Set.range (trio u v)) x := by
  rintro E _ p t A B u v f g ch _ ⟨I,basis,rfl⟩ _ ⟨j,rfl⟩
  by_cases inside : j ∈ Set.range I
  · obtain ⟨i,rfl⟩ := inside
    exact Or.inl ((clear A B I basis).1 i)
  obtain ⟨x,hx,bx⟩ := fundamental A I basis j inside
  rw [(clear A B I basis).2.2 j x hx.1 bx]
  rcases directions ch.tri x hx j (bx.1.symm ▸ one_ne_zero) with ⟨a,b⟩ | ⟨i,c,abs,eq⟩
  · left
    simp [ch.output x hx.1,a,b]
  rw [image_named ch hx.1 eq]
  rw [bx.1] at abs
  rcases abs_eq_abs.mp abs with rfl|rfl
  · exact .inr (.inl ⟨i,(one_smul _ _).symm⟩)
  exact .inr (.inr ⟨i,by simp⟩)

private theorem showOnBasis (ch : Channels A B u v f g) {x : E → ℚ}
    (hx : atom (dependencies A) x) {j : E} (nz : x j ≠ 0) {a : ℚ}
    (abs : |a| = |x j|) {z : Fin t → ℚ} (eq : B *ᵥ x = a • z) :
    ∃ D ∈ Family A B, permits D z := by
  let y := (x j)⁻¹ • x
  have hy : atom (dependencies A) y := hx.scale (inv_ne_zero nz)
  obtain ⟨I,basis,onb⟩ := extend A ch.basis y hy j (inv_mul_cancel₀ nz)
  refine ⟨_,⟨I,basis,rfl⟩,Or.inr ?_⟩
  have col := (clear A B I basis).2.2 j y hy.1 onb
  rw [show y = (x j)⁻¹ • x from rfl,Matrix.mulVec_smul,eq,smul_smul] at col
  rcases abs_eq_abs.mp abs with h|h
  · left
    exact ⟨j,by simpa [h,nz] using col⟩
  right
  exact ⟨j,by simpa [h,nz] using col⟩

theorem residualEach :
    open Finset Module in
    open Binary Schur in
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → ∀ i, ∃ D ∈ Family A B, permits D (trio u v i) := by
  intro E _ p t A B u v f g ch i
  have zero (h : trio u v i = 0) : ∃ D ∈ Family A B, permits D (trio u v i) := by
    obtain ⟨I,hi⟩ := (GroupConstrainedIP.MinorBounds.independent_iff_square Aᵀ).mp ch.basis
    rw [← transpose_submatrix,det_transpose] at hi
    exact ⟨_,⟨I,hi,rfl⟩,Or.inl h⟩
  rcases ch.reach with ⟨rfl,rfl⟩ | ⟨rfl,af,_⟩ | ⟨af,ag,ad⟩
  · apply zero
    fin_cases i <;> simp [trio]
  · obtain ⟨x,hx,nf,_⟩ := bothActive ch.connected af af
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx.2.1
    have abs := (ch.tri.1 x hx j hj).resolve_left nf
    have found := showOnBasis ch hx hj abs (z := u) (by simp [ch.output x hx.1])
    fin_cases i
    · exact found
    · exact zero rfl
    simpa [trio] using found
  obtain ⟨x,hx,eq⟩ := attain ch.connected ch.tri af ag ad i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx.2.1
  have abs : |(1 : ℚ)| = |x j| := by
    have ftest := ch.tri.1 x hx j hj
    have gtest := ch.tri.2.1 x hx j hj
    rw [show f x = _ from congrArg Prod.fst eq] at ftest
    rw [show g x = _ from congrArg Prod.snd eq] at gtest
    fin_cases i <;> simp [named] at ftest gtest <;> simp [*]
  exact showOnBasis ch hx hj abs (image_named ch hx.1 (by rw [one_smul,eq]))

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Two triangular directions at every private basis -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
  {B : Matrix (Fin t) E ℚ} {I : Fin p → E} {u v : Fin t → ℚ} {f g : Form E}

private theorem activeAt (basis : basisAt A I) (live : active (dependencies A) f) :
    ∃ j x, atom (dependencies A) x ∧ OnBasis I j x ∧ f x ≠ 0 := by
  let M : Matrix (Fin 1) E ℚ := Matrix.of fun _ i ↦ f (Pi.single i 1)
  have eval (x : E → ℚ) : (M *ᵥ x) 0 = f x := by
    have eq : (∑ i, x i • (Pi.single i 1 : E → ℚ)) = x := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← eq]
    simp [M,mulVec,dotProduct,mul_comm]
  obtain ⟨x,hx,nz⟩ := live
  obtain ⟨zero,agree,read⟩ := clear A M I basis
  rw [← eval,← agree x hx] at nz
  have hit : ∃ j, (residual A M I).col j 0 ≠ 0 := by
    by_contra! h
    exact nz (Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_left (h i) _)
  obtain ⟨j,hj⟩ := hit
  have outside : j ∉ Set.range I := by
    rintro ⟨i,rfl⟩
    exact hj (congrFun (zero i) 0)
  obtain ⟨y,hy,onb⟩ := fundamental A I basis j outside
  rw [read j y hy.1 onb,eval] at hj
  exact ⟨j,y,hy,onb,hj⟩

private theorem another (ch : Channels A B u v f g) (basis : basisAt A I)
    (d : Fin 3) (l : Form E) (live : active (dependencies A) l)
    (vanish : ∀ x, f x = 0 → g x = 0 → l x = 0)
    (avoid : ∀ x (a : ℚ), (f x,g x) = a • named d → l x = 0) :
    ∃ i, d ≠ i ∧ permits (Set.range (residual A B I).col) (trio u v i) := by
  obtain ⟨j,x,hx,onb,nz⟩ := activeAt basis live
  have nonzero : x j ≠ 0 := onb.1.trans_ne one_ne_zero
  obtain ⟨i,a,unit,eq⟩ := (directions ch.tri x hx j nonzero).resolve_left
    (fun pair ↦ nz (vanish x pair.1 pair.2))
  refine ⟨i,fun h ↦ nz (avoid x a (by rwa [h])),?_⟩
  have col : (residual A B I).col j = a • trio u v i := by
    rw [(clear A B I basis).2.2 j x hx.1 onb,ch.output x hx.1]
    rw [show f x = a * (named i).1 from congrArg Prod.fst eq,
      show g x = a * (named i).2 from congrArg Prod.snd eq]
    fin_cases i <;> simp [trio,named,smul_add]
  rw [onb.1] at unit
  rcases abs_eq_abs.mp unit with rfl|rfl
  · exact .inr (.inl ⟨j,by simpa using col⟩)
  exact .inr (.inr ⟨j,by simpa using col⟩)

theorem residualPair :
    open Module Function in
    open Binary in
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → ∀ D ∈ Family A B, TwoOfThree D u v := by
  rintro E _ p t A B u v f g ch D ⟨I,basis,rfl⟩
  rcases ch.reach with ⟨rfl,rfl⟩|⟨rfl,hf,hg⟩|⟨hf,hg,hd⟩
  · exact ⟨0,1,by decide,.inl rfl,.inl rfl⟩
  · obtain ⟨i,ne,ok⟩ := another ch basis 1 f hf (fun _ h _ ↦ h)
      (fun x a h ↦ by simpa [named] using congrArg Prod.fst h)
    exact ⟨1,i,ne,.inl rfl,ok⟩
  have pick (d : Fin 3) : ∃ i, d ≠ i ∧
      permits (Set.range (residual A B I).col) (trio u v i) := by
    fin_cases d
    · exact another ch basis _ g hg (fun _ _ h ↦ h)
        (fun x a h ↦ by simpa [named] using congrArg Prod.snd h)
    · exact another ch basis _ f hf (fun _ h _ ↦ h)
        (fun x a h ↦ by simpa [named] using congrArg Prod.fst h)
    refine another ch basis _ (f-g) hd (fun x left right ↦ by simp [left,right]) ?_
    intro x a h
    exact sub_eq_zero.mpr ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  obtain ⟨i,_,hi⟩ := pick 0
  obtain ⟨j,ne,hj⟩ := pick i
  exact ⟨i,j,ne,hi,hj⟩

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Replacing a private block by its three public columns -/

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Schur

theorem channelsProfile :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → Profile (Family A B) u v := profileOf residualSubset residualEach residualPair

private theorem fromCols_range {ι E Y : Type} (M : Matrix ι E ℚ) (C : Matrix ι Y ℚ) :
    Set.range (M.fromCols C).col = Set.range M.col ∪ Set.range C.col := by
  ext x
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    exact Or.inr ⟨j,rfl⟩
  rintro (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr j,rfl⟩

private theorem remainingVolumes {E Y : Type} {p t q : ℕ} (A : Matrix (Fin p) E ℚ)
    (B : Matrix (Fin t) E ℚ) (C : Matrix (Fin t ⊕ Fin q) Y ℚ) (I : Fin p → E) :
    magnitudes (remaining A B C I) =
      volumes (padded t q '' Set.range (residual A B I).col ∪ Set.range C.col) := by
  have eq : (fromRows (residual A B I) (0 : Matrix (Fin q) E ℚ)).col =
      padded t q ∘ (residual A B I).col := by
    funext i j
    cases j <;> rfl
  rw [← volumeRange,remaining,fromCols_range,eq,Set.range_comp]

theorem collapse :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {E Y : Type} [Fintype E] {p t q : ℕ} {A : Matrix (Fin p) E ℚ}
      {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
      Channels A B u v f g → ∀ C : Matrix (Fin t ⊕ Fin q) Y ℚ,
      magnitudes (Schur.block A B C) =
        magnitudes ((namedMatrix (padded t q u) (padded t q v)).fromCols C) := by
  intro E Y _ p t q A B u v f g ch C
  have prof := mapProfile (channelsProfile ch) (padded t q)
  rw [← volumeRange ((namedMatrix _ _).fromCols C),fromCols_range,
    show (namedMatrix (padded t q u) (padded t q v)).col =
      trio (padded t q u) (padded t q v) from rfl, useProfile prof]
  ext d
  rw [mem_magnitudes_iff ch.unit]
  constructor
  · rintro ⟨I,basis,hd⟩
    rw [remainingVolumes] at hd
    exact ⟨_,⟨_,⟨I,basis,rfl⟩,rfl⟩,hd⟩
  rintro ⟨_,⟨_,⟨I,basis,rfl⟩,rfl⟩,hd⟩
  exact ⟨I,basis,by rwa [remainingVolumes]⟩

end GroupOptimization.DeltaModularIP.Shared.PortMinor

/-! # Private blocks, their kernels and the support of each circuit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Function Finset Circuits
open scoped Classical

private theorem partTU {E : Type} [Fintype E] {p t : ℕ} {P : Part E p t}
    (h : P.Good) : P.T.IsTotallyUnimodular := by
  have given := h.1
  generalize P.a = a, P.b = b, P.u = u, P.v = v at given
  cases given with
  | none tu _ => exact tu
  | edge a u tu _ => exact tu.submatrix Fin.succ id
  | pair a b u v tu _ => exact tu.submatrix (fun i : Fin p ↦ i.succ.succ) Sum.inl

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

/-- Activate the blocks one at a time, leaving all labels in place. -/
private def masked (P : Parts E p t) (Y : Type) (s : Finset I) :
    Matrix (Rows p) (Labels E Y) ℤ :=
  Matrix.of fun r j ↦ if r.1 ∈ s then privateMat P Y r j else 0

private theorem masked_tu (P : Parts E p t) (Y : Type)
    (tu : ∀ i, (P i).T.IsTotallyUnimodular) (s : Finset I) :
    (masked P Y s).IsTotallyUnimodular := by
  induction s using Finset.induction_on with
  | empty =>
    rw [isTotallyUnimodular_iff]
    intro k f g
    cases k with
    | zero => exact ⟨1,by simp⟩
    | succ k =>
      exact ⟨0,(det_eq_zero_of_row_eq_zero 0 (by simp [masked])).symm⟩
  | @insert i s _ ih =>
    let f : Rows p → Fin (p i) ⊕ Rows p := fun r ↦
      if h : r.1 = i then .inl (h ▸ r.2) else .inr r
    let g : Labels E Y → E i ⊕ Labels E Y := Sum.elim
      (fun j ↦ if h : j.1 = i then .inl (h ▸ j.2) else .inr (.inl j))
      (fun y ↦ .inr (.inr y))
    have eq : masked P Y (insert i s) =
        (fromBlocks (P i).T 0 0 (masked P Y s)).submatrix f g := by
      ext ⟨k,r⟩ (⟨l,j⟩ | y)
      · by_cases hk : k = i <;> by_cases hl : l = i
        · subst k l
          simp [masked,privateMat,f,g]
        · subst k
          simp [masked,privateMat,f,g,hl,Ne.symm hl]
        · subst l
          simp [masked,privateMat,f,g,hk]
        · simp [masked,privateMat,f,g,hk,hl]
      by_cases hk : k = i <;> simp [masked,privateMat,f,g,hk]
    rw [eq]
    exact (Polyhedra.tu_block_diagonal (tu i) ih).submatrix _ _

theorem integralTU :
    open Module in
    open Binary Schur PortSign in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t), (∀ i, (P i).Good) →
      (privateMat P Y).IsTotallyUnimodular := by
  intro I Y _ _ _ E _ p t P good
  have eq : privateMat P Y = masked P Y univ := by
    ext i j
    simp [masked]
  rw [eq]
  exact masked_tu P Y (fun i ↦ partTU (good i)) _

theorem across :
    open Module in
    open Binary Schur PortSign in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t), ∀ z : Labels E Y → ℤ,
      privateMat P Y *ᵥ z = 0 ↔
      ∀ i, (P i).T *ᵥ (fun j ↦ z (.inl ⟨i,j⟩)) = 0 := by
  intro I Y _ _ _ E _ p t P z
  have row (i : I) (r : Fin (p i)) : (privateMat P Y *ᵥ z) ⟨i,r⟩ =
      ((P i).T *ᵥ (fun j ↦ z (.inl ⟨i,j⟩))) r := by
    rw [privateMat,fromCols_mulVec,zero_mulVec,add_zero]
    simp only [mulVec,dotProduct,Fintype.sum_sigma,Matrix.of_apply]
    rw [sum_eq_single i]
    · simp
    · intro k _ ne
      simp [Ne.symm ne]
    simp
  constructor
  · exact fun h i ↦ funext fun r ↦ (row i r).symm.trans (congrFun h _)
  intro h
  funext ⟨i,r⟩
  exact (row i r).trans (congrFun (h i) r)

theorem isolated :
    open Module in
    open Binary Schur PortSign in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t), ∀ z : Labels E Y → ℤ,
      Circuit (null (privateMat P Y)) z →
      ∃ b, ∀ j, z j ≠ 0 → own j = b := by
  intro I Y _ _ _ E _ p t P z circ
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  let w := fun k ↦ if own k = own j then z k else 0
  have nz : w ≠ 0 := fun h ↦ hj (by simpa [w] using congrFun h j)
  have each := (across P z).mp (mem_null.mp circ.elementary.mem)
  have ker : privateMat P Y *ᵥ w = 0 := by
    apply (across P w).mpr
    intro i
    by_cases h : Sum.inl i = own j
    · simpa [w,show ∀ k : E i, own (Y := Y) (Sum.inl ⟨i,k⟩) = own j from fun _ ↦ h]
        using each i
    have zero : (fun k : E i ↦ w (.inl ⟨i,k⟩)) = 0 :=
      funext fun _ ↦ ite_eq_right h
    rw [zero,mulVec_zero]
  have sub : support (realVec w) ⊆ support (realVec z) := by
    rw [support_realVec,support_realVec]
    intro k hk e
    exact hk (by simp [w,e])
  have same := circ.elementary.minimal _ (mem_null.mpr ker) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec,support_realVec] at same
  refine ⟨own j,fun k hk ↦ ?_⟩
  by_contra miss
  exact (show w k ≠ 0 from same.symm.subset hk) (ite_eq_right miss)

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Exposing one private part while retaining all other private rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Matrix Schur

private def splitAtIndex {I : Type} (i : I) (E : I → Type) :
    E i ⊕ (Σ j : {j // j ≠ i}, E j) ≃ (Σ j, E j) := by
  classical
  exact {
    toFun := Sum.elim (Sigma.mk i) (fun j ↦ ⟨j.1.1,j.2⟩)
    invFun := fun j ↦ if h : j.1 = i then .inl (h ▸ j.2) else .inr ⟨⟨j.1,h⟩,j.2⟩
    left_inv := by
      rintro (x|⟨⟨j,h⟩,x⟩)
      · simp
      simp [h]
    right_inv := by
      rintro ⟨j,x⟩
      by_cases h : j = i
      · subst j
        simp
      simp [h] }

private def swapParts (A B C : Type) : A ⊕ (B ⊕ C) ≃ B ⊕ (A ⊕ C) :=
  (Equiv.sumAssoc A B C).symm.trans
    (((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans (Equiv.sumAssoc B A C))

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

private theorem tail_entry (i : I) (P : Parts E p t)
    (r : Rows (fun j : {j // j ≠ i} ↦ p j))
    (c : Σ j : {j // j ≠ i}, E j) :
    privateRows P ⟨r.1.1,r.2⟩ ⟨c.1.1,c.2⟩ = privateRows (tail i P) r c := by
  obtain ⟨j,x⟩ := r
  obtain ⟨k,y⟩ := c
  by_cases h : j = k
  · subst k
    simp [privateRows,tail]
  simp [privateRows,h,show j.val ≠ k.val from fun e ↦ h (Subtype.ext e)]

theorem expose :
    open Finset Module Function in
    open Binary PortSign in
    open scoped Classical in
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (i : I) (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (P i).Good → magnitudes (expanded P C) = magnitudes (expanded (tail i P) (attached i P C)) := by
  intro I Y _ _ E _ p t i P C good
  let R := Rows (fun j : {j // j ≠ i} ↦ p j)
  let X := Σ j : {j // j ≠ i}, E j
  let q := Fintype.card R
  let d : Fin q ≃ R := (Fintype.equivFin R).symm
  let e := (Equiv.refl (Fin t)).sumCongr d
  let r : Fin (p i) ⊕ (Fin t ⊕ Fin q) ≃ Fin t ⊕ Rows p :=
    (swapParts _ _ _).trans ((Equiv.refl _).sumCongr
      (((Equiv.refl _).sumCongr d).trans (splitAtIndex i (fun j ↦ Fin (p j)))))
  let f : E i ⊕ (X ⊕ Y) ≃ (Σ j, E j) ⊕ Y :=
    (Equiv.sumAssoc _ _ _).symm.trans ((splitAtIndex i E).sumCongr (Equiv.refl Y))
  let D := (expanded (tail i P) C).submatrix e id
  have left : (expanded P C).submatrix r f =
      block (rat (P i).T) (inject (P i).a (P i).b (P i).u (P i).v) D := by
    ext (a|a|a) (b|b|b)
    · change privateRows P ⟨i,a⟩ ⟨i,b⟩ = _
      simp [privateRows,block,rat]
    · change privateRows P ⟨i,a⟩ ⟨b.1.1,b.2⟩ = 0
      simp [privateRows,b.1.2.symm]
    · rfl
    · rfl
    · rfl
    · rfl
    · change privateRows P ⟨(d a).1.1,(d a).2⟩ ⟨i,b⟩ = 0
      simp [privateRows,(d a).1.2]
    · exact tail_entry i P (d a) b
    rfl
  have right : (expanded (tail i P) (attached i P C)).submatrix e (swapParts (Fin 3) X Y) =
      (namedMatrix (padded t q (P i).u) (padded t q (P i).v)).fromCols D := by
    ext (a|a) (b|b|b)
    · fin_cases b <;> rfl
    · rfl
    · rfl
    · fin_cases b <;> simp [expanded,swapParts,namedMatrix,trio,padded,e]
    · rfl
    rfl
  rw [← permute (expanded P C) r f,left,collapse (integral good.1 good.2) D,← right,permute]

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Private primitive circuits produce named external columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem exportGlobalOf (support : (
    open Circuits in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t), ∀ z : Labels E Y → ℤ,
      Circuit (null (privateMat P Y)) z →
      ∃ b, ∀ j, z j ≠ 0 → own j = b)) (single : (
    open Circuits in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → ∀ z : Labels E Y → ℤ, Circuit (null (privateMat P Y)) z →
      ∀ b, (∀ j, z j ≠ 0 → own j = b) →
        let val := readingMat P C *ᵥ (fun j ↦ (z j : ℚ))
        match b with
        | .inl i => permits (Set.range (trio (P i).u (P i).v)) val
        | .inr y => permits {C.col y} val)) :
    open Circuits in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → ∀ z : Labels E Y → ℤ, Circuit (null (privateMat P Y)) z →
        permits (Set.range (compact P C).col) (readingMat P C *ᵥ (fun j ↦ (z j : ℚ))) := by
  intro I Y _ _ _ E _ p t P C good z hz
  obtain ⟨b,own⟩ := support P z hz
  have val := single P C good z hz b own
  cases b with
  | inl i =>
    apply permits.mono val
    rintro _ ⟨j,rfl⟩
    exact ⟨.inl (i,j),rfl⟩
  | inr y =>
    apply permits.mono val
    exact Set.singleton_subset_iff.mpr ⟨.inr y,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # Substitution for arbitrary finite systems of disjoint private blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem multiple :
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → magnitudes (expanded P C) = magnitudes (compact P C) := multipleOf expose

theorem multipleSpectra :
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → LinearIndependent ℚ (compact P C).row →
      LinearIndependent ℚ (expanded P C).row ∧
      Cap.spectrum (Display.space (expanded P C)) = Cap.spectrum (Display.space (compact P C)) ∧
      Cap.rho (Display.space (expanded P C)) = Cap.rho (Display.space (compact P C)) := multipleSpectraOf multiple

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end

/-! # The image of a primitive circuit is zero or a signed named column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem localExport :
    open Circuits in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → ∀ z : Labels E Y → ℤ, Circuit (null (privateMat P Y)) z →
      ∀ b, (∀ j, z j ≠ 0 → own j = b) →
        let val := readingMat P C *ᵥ (fun j ↦ (z j : ℚ))
        match b with
        | .inl i => permits (Set.range (trio (P i).u (P i).v)) val
        | .inr y => permits {C.col y} val := exportOf integralTU across circuitAtom

theorem exportGlobal :
    open Circuits in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
      (∀ i, (P i).Good) → ∀ z : Labels E Y → ℤ, Circuit (null (privateMat P Y)) z →
        permits (Set.range (compact P C).col) (readingMat P C *ᵥ (fun j ↦ (z j : ℚ))) := exportGlobalOf isolated localExport

end GroupOptimization.DeltaModularIP.Shared.PortMinor

end
