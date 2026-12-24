import TrimodularIP.Positive.ChangeBasis
import TrimodularIP.Sites.Hit

/-!
# Transporting the free and single-row hypotheses
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Finset Sites Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n s : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {j : κ} {S : Set ι} {I : Finset ι} {P : Matrix (Fin n) (Fin s) ℤ}
  {u : Fin s → S} {i k : ι} {m : κ → ℤ}

namespace Restriction
variable (c : Restriction D F γ S I P u)
include c

theorem free {g : (Fin n → ℝ) → ℝ} {R : Projection.Form s}
    (he : ∀ x, R x = g (realMat P *ᵥ x)) :
    Free D S I g ↔ Projection.Free (D * P) I R := by
  constructor
  · intro h x hx
    rw [he]
    refine h _ (c.chart.supported _) (by rw [← restrict_eval];exact hx.1) ?_
    rw [sumAt,← restrict_eval]
    exact sum_eq_zero fun i hi ↦ by rw [hx.2 i hi];simp [Projection.bit]
  intro h y hy hn hz
  let x := realMat (Face.read D u) *ᵥ y
  have ha : realMat P *ᵥ x = y := c.chart.inverse y hy
  have hb : realMat (D * P) *ᵥ x = realMat D *ᵥ y := by rw [restrict_eval,ha]
  have hu : x ∈ Projection.fiber (D * P) I ∅ := by
    unfold Projection.fiber
    simp only [Set.mem_ofPred_eq,hb]
    refine ⟨hn,fun i hi ↦ ?_⟩
    have he' := single_le_sum (f := realMat D *ᵥ y) (fun i _ ↦ hn i) hi
    rw [show (∑ i ∈ I, (realMat D *ᵥ y) i) = 0 from hz] at he'
    simpa [Projection.bit] using le_antisymm he' (hn i)
  have hh := h x hu
  rwa [he,ha] at hh

omit c in
theorem centered (F : Matrix κ (Fin n) ℝ) (P : Matrix (Fin n) (Fin s) ℤ)
    (k : κ) (x : Fin s → ℝ) :
    Projection.centered (F * realMat P) k x = -(F *ᵥ (realMat P *ᵥ x)) k := by
  rw [mulVec_mulVec]
  rfl

theorem single (hi : i ∈ I) (hk : k ∈ I) :
    Single D F S I i k ↔ Projection.Single (D * P) (F * realMat P) I {i,k} := by
  constructor
  · rintro ⟨a,hf,he⟩
    refine ⟨a,(c.free (g := fun y ↦ -(F *ᵥ y) a) (centered F P a)).mp hf,
      fun l hl r hr ↦ ?_⟩
    simp only [mem_insert,mem_singleton] at hl
    have hl' : l ∈ I := hl.elim (fun h ↦ h.symm ▸ hi) fun h ↦ h.symm ▸ hk
    rw [centered,← realVec_mulVec]
    exact he l hl _ ((c.lift hl').mp hr)
  rintro ⟨a,hf,he⟩
  refine ⟨a,(c.free (g := fun y ↦ -(F *ᵥ y) a) (centered F P a)).mpr hf,
    fun l hl r hr ↦ ?_⟩
  have hl' : l ∈ I := hl.elim (fun h ↦ h.symm ▸ hi) fun h ↦ h.symm ▸ hk
  obtain ⟨x,rfl⟩ := c.onto hr.2.1
  rw [realVec_mulVec,← centered]
  exact he l (by simp only [mem_insert,mem_singleton]; exact hl) x ((c.lift hl').mpr hr)

end Restriction

end GroupOptimization.TrimodularIP.Positive
