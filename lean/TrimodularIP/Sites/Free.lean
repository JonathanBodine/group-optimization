import TrimodularIP.Sites.Thin
import TrimodularIP.Sites.SupportChart

/-! # Lemma 5.7, signed inequalities and the free-column space -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

structure LocalData (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (I : Finset ι) : Prop where
  rows : MassRows D F γ
  lifts : ∀ i ∈ I, ∃ r, PositionRay D r ∧ (D *ᵥ r) i = 1 ∧
    ∀ j ∈ I, j ≠ i → (D *ᵥ r) j = 0
  character : ∀ r, (3:ℤ) ∣ (∑ i ∈ I, (D *ᵥ r) i) - γ ⬝ᵥ r

abbrev Index (ι κ : Type) := (ι ⊕ κ) × Bool

def rows (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) :
    Matrix (Index ι κ) (Fin n) ℝ :=
  Matrix.of fun a j ↦ if a.2 then stacked D F a.1 j else -stacked D F a.1 j

def rhs : Index ι κ → ℝ
  | (.inl _,true) => 1
  | (.inl _,false) => 0
  | (.inr _,true) => 2/3
  | (.inr _,false) => 1/3

omit [Fintype ι] in
theorem rhs_nonneg (a : Index ι κ) : 0 ≤ rhs a := by
  rcases a with ⟨i|j,b⟩ <;> cases b <;> norm_num [rhs]

omit [Fintype ι] in
theorem eval (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (x : Fin n → ℝ)
    (a : Index ι κ) : (rows D F *ᵥ x) a =
      if a.2 then (stacked D F *ᵥ x) a.1 else -(stacked D F *ᵥ x) a.1 := by
  rcases a with ⟨a,b⟩
  cases b <;> simp [rows,mulVec,dotProduct,sum_neg_distrib]

omit [Fintype ι] in
theorem slab_iff (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (x : Fin n → ℝ) :
    InQ3 D F x ↔ rows D F *ᵥ x ≤ rhs := by
  constructor
  · rintro ⟨hd,hf⟩ ⟨i|i,b⟩ <;> cases b <;>
      simp [eval,stacked,fromRows_mulVec,rhs] <;> first | exact (hd i).1 | exact (hd i).2 |
        linarith [(hf i).1,(hf i).2]
  intro h
  constructor
  · intro i
    have l := h (.inl i,false)
    have u := h (.inl i,true)
    simp [eval,stacked,fromRows_mulVec,rhs] at l u
    exact ⟨l,u⟩
  · intro i
    have l := h (.inr i,false)
    have u := h (.inr i,true)
    simp [eval,stacked,fromRows_mulVec,rhs] at l u
    exact ⟨by linarith,u⟩

def kernel (D : Matrix ι (Fin n) ℤ) (I : Finset ι) :=
  LinearMap.ker (mulVecLin ((realMat D).submatrix (Subtype.val : I → ι) id))

def freeSpace (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι) :=
  (kernel D I).map (rows D F).mulVecLin

omit [Fintype ι] in
theorem mem_kernel {x : Fin n → ℝ} :
    x ∈ kernel D I ↔ ∀ i ∈ I, (realMat D *ᵥ x) i = 0 :=
  ⟨fun h i hi ↦ congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩,
   fun h ↦ LinearMap.mem_ker.mpr (funext fun i ↦ h i.val i.property)⟩

omit [Fintype ι] in
theorem ker_support {x : Fin n → ℝ} :
    x ∈ kernel D I ↔ support (realMat D *ᵥ x) ⊆ (↑I : Set ι)ᶜ :=
  mem_kernel.trans ⟨fun h i hn hi ↦ hn (h i hi),
    fun h _i hi ↦ not_ne_iff.mp (fun hn ↦ h hn hi)⟩

theorem loose_integral (h : LocalData D F γ I) (r : Fin n → ℤ)
    (hr : realVec r ∈ kernel D I) (i : κ) :
    ∃ z : ℤ, (F *ᵥ realVec r) i = (z : ℝ) := by
  have hz : ∑ j ∈ I, (D *ᵥ r) j = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_kernel.mp hr j hj
    rw [← realVec_mulVec] at this
    simpa using this
  have hc := h.character r
  rw [hz,zero_sub,dvd_neg] at hc
  obtain ⟨k,hk⟩ := hc
  obtain ⟨t,ht⟩ := residue_eval h.rows.rounding r i
  rw [hk] at ht
  push_cast at ht
  exact ⟨k+t,by push_cast;linarith⟩

omit [Fintype ι] in
theorem signed_bounds {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ}
    (hb : SquareMinorBound (stacked D F * realMat P) 1) :
    SquareMinorBound (rows D F * realMat P) 1 := by
  apply hb.select
  rintro ⟨a,b⟩
  cases b
  · refine ⟨a,-1,by norm_num,fun j ↦ ?_⟩
    simp [Matrix.mul_apply,rows,sum_neg_distrib]
  · exact ⟨a,1,abs_one,fun j ↦ (one_mul _).symm⟩

variable [Fintype κ]

theorem free_unit (h : LocalData D F γ I) : UnitSpace (freeSpace D F I) := by
  obtain ⟨s,P,u,c,hb⟩ := Face.build_chart h.rows (↑I : Set ι)ᶜ
  have hi (a : Index ι κ) (j : Fin s) : ∃ z : ℤ,
      (rows D F * realMat P) a j = (z : ℝ) := by
    change ∃ z : ℤ, (rows D F *ᵥ realVec (P.col j)) a = (z : ℝ)
    rw [eval]
    have he : (realMat P *ᵥ Pi.single j 1) = realVec (P.col j) := by
      ext i; simp [mulVec,dotProduct,realMat,Pi.single_apply]
    have hm := (ker_support (I := I)).mpr (c.supported (Pi.single j 1))
    rw [he] at hm
    rcases a with ⟨a|a,b⟩
    · have he' : (stacked D F *ᵥ realVec (P.col j)) (.inl a) = ((D *ᵥ P.col j) a : ℝ) :=
        congrFun (realVec_mulVec D (P.col j)).symm a
      rw [he']
      cases b
      · exact ⟨-(D *ᵥ P.col j) a,by simp⟩
      · exact ⟨_,rfl⟩
    · obtain ⟨t,ht⟩ := loose_integral h _ hm a
      change (stacked D F *ᵥ realVec (P.col j)) (.inr a) = _ at ht
      rw [ht]
      cases b
      · exact ⟨-t,by simp⟩
      · exact ⟨_,rfl⟩
  choose q hq using hi
  let Q := Matrix.of q
  have he : realMat Q = rows D F * realMat P := Matrix.ext fun a j ↦ (hq a j).symm
  have htu : Q.IsTotallyUnimodular := by
    intro k A B _ _
    apply (Polyhedra.sign_iff_abs_le _).mpr
    have b := signed_bounds hb k A B
    rw [← he,show ((realMat Q).submatrix A B).det = ((Q.submatrix A B).det : ℝ) from
      (Int.cast_det _).symm] at b
    exact_mod_cast b
  have heq : freeSpace D F I = columns Q := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨fun j ↦ (realMat D *ᵥ x) (u j),?_⟩
      rw [mulVecLin_apply,he,← mulVec_mulVec,c.inverse _ (ker_support.mp hx)]
      rfl
    · rintro ⟨x,rfl⟩
      refine ⟨realMat P *ᵥ x,ker_support.mpr (c.supported x),?_⟩
      simp only [mulVecLin_apply,he,mulVec_mulVec]
  rw [heq]
  exact UnitSpace.of_columns htu

end Projection
end GroupOptimization.TrimodularIP.Sites
