import TrimodularIP.Positive.Theorem
import TrimodularIP.Sites.Anchors
import TrimodularIP.Sites.SupportRays

/-!
# Applying the earlier projection theory on an arbitrary coordinate face

The reduced chart keeps every row of D, including those that read
identically zero. Thus sites can retain their original index type.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ} {u : Fin s → S}


omit [Fintype ι] [Fintype κ] in
theorem restrict_rows (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin s) ℤ) :
    stacked (D * P) (F * realMat P) = stacked D F * realMat P := by
  ext i k
  rcases i with i|i
  · rw [show stacked (D * P) (F * realMat P) (.inl i) k = realMat (D*P) i k by rfl,
      realMat_product]
    rfl
  rfl

omit [Fintype ι] in
theorem restrict_eval (D : Matrix ι (Fin n) ℤ) (P : Matrix (Fin n) (Fin s) ℤ)
    (x : Fin s → ℝ) :
    realMat (D * P) *ᵥ x = realMat D *ᵥ (realMat P *ᵥ x) := by
  rw [realMat_product,mulVec_mulVec]

omit [Fintype ι] [Fintype κ] in
theorem restrict_slab (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin s) ℤ) (x : Fin s → ℝ) :
    InQ3 (D * P) (F * realMat P) x ↔ InQ3 D F (realMat P *ᵥ x) := by
  unfold InQ3
  rw [restrict_eval,← mulVec_mulVec]

omit [Fintype κ] in
theorem Local.restrict_eq (h : Local D F γ j S I)
    (c : Face.Chart D S P u) (x : Fin s → ℤ) :
    (3:ℤ) ∣ (∑ i ∈ I, ((D * P) *ᵥ x) i) - (γ ᵥ* P) ⬝ᵥ x := by
  obtain ⟨a,ha⟩ := h.rows.gain_eq (P *ᵥ x) j
  have he : On D S (realVec (P *ᵥ x)) := by rw [realVec_mulVec];exact c.supported _
  rw [h.eq _ he,sumAt,← realVec_mulVec] at ha
  simp only [realVec_apply] at ha
  have he' : (∑ i ∈ I, (D *ᵥ (P *ᵥ x)) i) = γ ⬝ᵥ (P *ᵥ x) + 3 * a := by exact_mod_cast ha
  rw [← mulVec_mulVec,← dotProduct_mulVec,he']
  omega


omit [Fintype κ] in
theorem Local.chart_data (h : Local D F γ j S I) (hi : I.Nonempty)
    (c : Face.Chart D S P u) (hb : SquareMinorBound (stacked D F * realMat P) 1) :
    Projection.LocalData (D * P) (F * realMat P) (γ ᵥ* P) I := by
  have hu (i) (hi : i ∈ I) : ∃ r : Fin s → ℤ, PositionRay D (P *ᵥ r) ∧
      ∀ k ∈ I, ((D * P) *ᵥ r) k = if k = i then 1 else 0 := by
    obtain ⟨r,hr,ho,he⟩ := h.lifts i hi
    have he' : support (D *ᵥ r) ⊆ S := by
      unfold On at ho
      rw [← realVec_mulVec] at ho; simpa using ho
    refine ⟨Face.read D u *ᵥ r,by rwa [c.lift _ he'],fun k hk ↦ ?_⟩
    rw [← mulVec_mulVec,c.lift _ he']
    have h' := he k hk
    rw [← realVec_mulVec,realVec_apply] at h'
    split_ifs at h' ⊢ <;> exact_mod_cast h'
  have hn : ∃ a, ¬ (3:ℤ) ∣ (γ ᵥ* P) a := by
    obtain ⟨i,hi⟩ := hi
    obtain ⟨r,_,he⟩ := hu i hi
    have hm := h.restrict_eq c r
    rw [sum_eq_single_of_mem i hi (fun k hk hn ↦ (he _ hk).trans (ite_eq_right hn)),
      he _ hi,ite_eq_left rfl] at hm
    by_contra! e
    have ht : (3:ℤ) ∣ (γ ᵥ* P) ⬝ᵥ r :=
      dvd_sum (fun a _ ↦ dvd_mul_of_dvd_left (e a) _)
    omega
  have hd : HasIdentityRows (D * P) :=
    fun i ↦ ⟨(u i).val,fun x ↦ by rw [restrict_eval]; exact c.section_eq x i⟩
  have hM : MassRows (D * P) (F * realMat P) (γ ᵥ* P) :=
    ⟨h.rows.loose,hd,by rwa [restrict_rows],Face.residue h.rows.rounding P,hn⟩
  refine ⟨hM,?_,h.restrict_eq c⟩
  intro i hi'
  obtain ⟨r,hr,he⟩ := hu i hi'
  refine ⟨r,?_,(he _ hi').trans (ite_eq_left rfl),fun k hk e ↦
    (he k hk).trans (ite_eq_right e)⟩
  rw [positionRay_iff hM.rounding]
  have he' := (c.extreme r).mpr ((positionRay_iff h.rows.rounding).mp hr)
  unfold PrimitiveExtremeRay at he' ⊢
  simp only [c.cone,restrict_eval] at he' ⊢
  exact he'

end GroupOptimization.TrimodularIP.Positive
