import GeneralDeltaChallenges.ReadProducts
import GeneralDeltaIP.CutSpace.Results
import GeneralDeltaIP.Complement.Results
import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaIP.ChartCode.Results

/-! # Restoring each child's columns to their original positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.ProductReader

open Matrix DisplayTree Replication Gain
open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

open private split_padded from GeneralDeltaIP.CutSpace.Results

variable {n r s m : ℕ}

def pad (f : Fin m → Fin n) (A : Matrix (Fin r) (Fin m) ℤ) :=
  A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix f id

private theorem pad_space (S : Set (Fin n)) (e : Fin m ≃ S) (A : Matrix (Fin r) (Fin m) ℤ) :
    Cap.rowSpace (pad (Subtype.val ∘ e) A) =
      Binary.padded S (copies (Cap.rowSpace A) e.symm) := by
  let extend : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x j ↦ if h : j ∈ S then x (e.symm ⟨j,h⟩) else 0
      map_add' := by intro x y; funext j; by_cases h : j ∈ S <;> simp [h]
      map_smul' := by intro a x; funext j; by_cases h : j ∈ S <;> simp [h] }
  have space : Cap.rowSpace (pad (Subtype.val ∘ e) A) = (Cap.rowSpace A).map extend := by
    rw [Cap.rowSpace,Cap.rowSpace,Submodule.map_span,← Set.range_comp]
    congr 2
    funext i j
    by_cases h : j ∈ S
    · have key (k : Fin m) : (e k).val = j ↔ k = e.symm ⟨j,h⟩ :=
        (Subtype.ext_iff (a1 := e k) (a2 := ⟨j,h⟩)).symm.trans e.eq_symm_apply.symm
      simp [pad,Matrix.mul_apply,Matrix.one_apply,key,extend,h]
    have off (k : Fin m) : (e k).val ≠ j := fun eq ↦ h (eq ▸ (e k).property)
    simp [pad,Matrix.mul_apply,off,extend,h]
  rw [space]
  ext x
  rw [Binary.padded,Binary.mem_cutSum,Submodule.mem_bot,mem_copies]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy,?_⟩,?_⟩
    · funext j
      simp [extend]
    funext j
    simp [extend,show j.val ∉ S from j.property]
  rintro ⟨⟨y,hy,he⟩,hz⟩
  refine ⟨y,hy,?_⟩
  funext j
  by_cases h : j ∈ S
  · simpa [extend,h] using congrFun he ⟨j,h⟩
  simpa [extend,h] using (congrFun hz ⟨j,h⟩).symm

def restore (X : Finset (Fin n)) (A : Matrix (Fin r) (Fin X.card) ℤ)
    (B : Matrix (Fin s) (Fin Xᶜ.card) ℤ) :=
  stack (pad (X.orderEmbOfFin rfl) A) (pad (Xᶜ.orderEmbOfFin rfl) B)

theorem restore_space (X : Finset (Fin n)) (A : Matrix (Fin r) (Fin X.card) ℤ)
    (B : Matrix (Fin s) (Fin Xᶜ.card) ℤ) :
    Cap.rowSpace (restore X A B) = assemble X (Cap.rowSpace A) (Cap.rowSpace B) := by
  rw [restore,Complement.stack_space,assemble,← split_padded]
  exact congrArg₂ (· ⊔ ·) (pad_space _ (X.orderIsoOfFin rfl).toEquiv A)
    (pad_space _ (outside X) B)

section

variable {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {X : ∀ i, Finset (Fin (n i))}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (X i).card) ℤ}

theorem padCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (data : Binary src (fun i ↦ .integerMatrix (A i))) :
    Binary src (fun i ↦ .integerMatrix (pad ((X i).orderEmbOfFin rfl) (A i))) := by
  refine Binary.map seed (mask.pair data) fun E g ↦ ?_
  have mat : SP E (fun i ↦ .mat (overQ (A i))) := g.snd
  have ids := g.fst.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  have sel := g.fst.len.identityMatrix.pickRows ids
  refine (mat.matrixMul sel g.fst.len).congr fun i ↦ ?_
  change Value.mat _ = Value.mat (overQ (pad _ (A i)))
  apply congrArg Value.mat
  rw [pad,overQ,overQ,Matrix.map_mul]
  congr 1
  ext a b
  simp [Matrix.one_apply]

end

end GroupOptimization.GeneralDeltaIP.Terminals.ProductReader
