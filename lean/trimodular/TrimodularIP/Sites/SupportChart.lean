import TrimodularIP.Sites.SupportBasis

/-! # The face chart preserves the minor and character bounds -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}



variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

namespace Face

variable {S : Set ι} {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ} {u : Fin s → S}

def tight (D : Matrix ι (Fin n) ℤ) (S : Set ι) (P : Matrix (Fin n) (Fin s) ℤ) :=
  (D * P).submatrix (Subtype.val : S → ι) id

def read (D : Matrix ι (Fin n) ℤ) (u : Fin s → S) := D.submatrix (Subtype.val ∘ u) id

omit [Fintype ι] in
theorem tight_eval (D : Matrix ι (Fin n) ℤ) (P : Matrix (Fin n) (Fin s) ℤ)
    (x : Fin s → ℝ) (i : S) :
    (realMat (tight D S P) *ᵥ x) i = (realMat D *ᵥ (realMat P *ᵥ x)) i.val := by
  rw [mulVec_mulVec,← realMat_product]
  rfl

omit [Fintype ι] in
theorem tight_int (D : Matrix ι (Fin n) ℤ) (P : Matrix (Fin n) (Fin s) ℤ)
    (x : Fin s → ℤ) (i : S) :
    (tight D S P *ᵥ x) i = (D *ᵥ (P *ᵥ x)) i.val := by
  rw [mulVec_mulVec]
  rfl

namespace Chart
variable (c : Chart D S P u)
include c

omit [Fintype ι] in
theorem identity : HasIdentityRows (tight D S P) :=
  fun j ↦ ⟨u j, fun x ↦ (tight_eval D P x (u j)).trans (c.section_eq x j)⟩

omit [Fintype ι] in
theorem injective : Injective (realMat P).mulVec := by
  intro x y he
  ext j
  rw [← c.section_eq x j, he,c.section_eq]

omit [Fintype ι] in
theorem recover (x : Fin s → ℤ) : read D u *ᵥ (P *ᵥ x) = x := by
  apply realVec_injective
  rw [realVec_mulVec,realVec_mulVec]
  exact funext (c.section_eq (realVec x))

omit [Fintype ι] in
theorem lift (x : Fin n → ℤ) (hx : support (D *ᵥ x) ⊆ S) : P *ᵥ (read D u *ᵥ x) = x := by
  apply realVec_injective
  rw [realVec_mulVec,realVec_mulVec]
  exact c.inverse _ (by rw [← realVec_mulVec];simpa using hx)

omit [Fintype ι] in
theorem supported_int (x : Fin s → ℤ) : support (D *ᵥ (P *ᵥ x)) ⊆ S := by
  have h := c.supported (realVec x)
  rw [← realVec_mulVec,← realVec_mulVec] at h
  simpa using h

omit [Fintype ι] in
theorem cone (x : Fin s → ℝ) :
    0 ≤ realMat (tight D S P) *ᵥ x ↔ 0 ≤ realMat D *ᵥ (realMat P *ᵥ x) := by
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · rw [← tight_eval D P x (⟨i,hi⟩ : S)]
      exact h _
    · exact (not_ne_iff.mp (fun hn ↦ hi (c.supported x hn))).ge
  · intro h i
    rw [tight_eval]
    exact h _

omit [Fintype ι] in
theorem slab (F : Matrix κ (Fin n) ℝ) (x : Fin s → ℝ) :
    InQ3 (tight D S P) (F * realMat P) x ↔ InQ3 D F (realMat P *ᵥ x) := by
  unfold InQ3
  simp only [← mulVec_mulVec]
  refine and_congr_left fun _ ↦ ⟨fun h i ↦ ?_,fun h i ↦ ?_⟩
  · by_cases hi : i ∈ S
    · rw [← tight_eval D P x (⟨i,hi⟩ : S)]
      exact h _
    · rw [not_ne_iff.mp (fun hn ↦ hi (c.supported x hn))]
      norm_num
  · rw [tight_eval]
    exact h _

omit [Fintype ι] in
theorem lattice : Set.BijOn (P *ᵥ ·) Set.univ {x | support (D *ᵥ x) ⊆ S} := by
  refine ⟨fun x _ ↦ c.supported_int x,fun x _ y _ he ↦ ?_,fun x hx ↦
    ⟨read D u *ᵥ x,Set.mem_univ _,c.lift _ hx⟩⟩
  change P *ᵥ x = P *ᵥ y at he
  rw [← c.recover x,he,c.recover]

end Chart

omit [Fintype ι] in
theorem minor (h : SquareMinorBound (stacked D F * realMat P) 1) (S : Set ι) :
    SquareMinorBound (stacked (tight D S P) (F * realMat P)) 1 := by
  apply h.select
  rintro (i|j)
  · refine ⟨.inl i.val,1,abs_one,fun k ↦ ?_⟩
    rw [one_mul,stacked,stacked,fromRows_mul,← realMat_product]
    rfl
  · refine ⟨.inr j,1,abs_one,fun k ↦ ?_⟩
    rw [one_mul,stacked,stacked,fromRows_mul]
    rfl

omit [Fintype ι] in
theorem residue (h : RoundingRows D F γ) (P : Matrix (Fin n) (Fin s) ℤ) (i : κ) (j : Fin s) :
    ∃ t : ℤ, 3 * (F * realMat P) i j = ((γ ᵥ* P) j : ℝ) + 3 * t := by
  obtain ⟨t,ht⟩ := residue_eval h (P.col j) i
  have he : realVec (P.col j) = (realMat P).col j := rfl
  rw [he] at ht
  exact ⟨t,ht⟩

omit [Fintype ι] in
theorem rounding (c : Chart D S P u) (h : MassRows D F γ)
    (hb : SquareMinorBound (stacked D F * realMat P) 1) :
    RoundingRows (tight D S P) (F * realMat P) (γ ᵥ* P) :=
  ⟨c.identity,fun I ↦ minor hb S s I id,residue h.rounding P⟩

omit [Fintype ι] in
theorem mass (c : Chart D S P u) (h : MassRows D F γ)
    (hb : SquareMinorBound (stacked D F * realMat P) 1)
    (hn : ∃ j, ¬ (3:ℤ) ∣ (γ ᵥ* P) j) :
    MassRows (tight D S P) (F * realMat P) (γ ᵥ* P) :=
  ⟨h.loose,c.identity,minor hb S,residue h.rounding P,hn⟩

end Face
end GroupOptimization.TrimodularIP.Sites
