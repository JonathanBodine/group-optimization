import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CharacterSumsOfPfaffiansHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Characters

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

private theorem characterSumsOfPfaffians_aux_expand [Field K] [CharZero K]
    [Fintype I] [LinearOrder I] [Fintype J] (M : Matrix J J K) (hM : Mᵀ = -M)
    (C : Matrix J I K) :
    Pf (Cᵀ * M * C) = ∑ f : I → J, (∏ i, C (f i) i) *
      (if Function.Injective f then Pf (M.submatrix f f) else 0) := by
  obtain ⟨A,hA⟩ := pfaffians_aux_alt (I := I) M hM
  let e : J → J → K := fun j ↦ Pi.single j 1
  have split : C.col = fun i ↦ ∑ j, C j i • e j := by
    ext i j
    simp [e,Pi.single_apply,Finset.sum_apply]
  rw [← hA,split]
  let L := A.toMultilinearMap
  refine (L.map_sum (α := fun _ ↦ J) (fun i j ↦ C j i • e j)).trans ?_
  apply Finset.sum_congr rfl
  intro f _
  rw [L.map_smul_univ (fun i ↦ C (f i) i) (fun i ↦ e (f i))]
  simp only [RingHom.id_apply,smul_eq_mul]
  apply congrArg (_ * ·)
  split
  · let P : Matrix J I K := Matrix.of fun j i ↦ e (f i) j
    have eq : Pᵀ * M * P = M.submatrix f f := by
      ext
      simp [P,e,Pi.single_apply,Matrix.mul_apply,ite_mul,mul_ite]
    exact (hA P).trans (congrArg Pf eq)
  · rename_i h
    exact A.map_eq_zero_of_not_injective _ fun inj ↦ h fun i j hij ↦
      inj (congrArg e hij)

private theorem characterSumsOfPfaffians_aux_unit [Fintype V] [Fintype E] [Fintype R]
    [AddCommGroup G] [Fintype G] (H : PortGraph V E R G) [LinearOrder (Node E R)]
    (ρ : G) (hρ : H.Missing ρ) (j : ℕ) (hj : j ≤ 2 * (Fintype.card G - 1))
    (f : Fin (2*j) ↪ R) (a : (Set.range f ∩ H.A).ncard = j)
    (b : (Set.range f ∩ H.B).ncard = j) :
    ∑ χ : AddChar G ℂ, algebraMap ℂ H.𝔽 (χ (-ρ)) * Pf (H.T χ) *
      Pf ((H.Ψ χ).submatrix f f) = 0 := by
  obtain ⟨sel,label,⟨s,expand⟩,_,comp,_⟩ := matchings H (Set.range f)
  obtain ⟨ε,ratio⟩ := comp _ f (even_two_mul j) rfl
  let m (M : Finset H.Link) := ∑ a ∈ M, H.linkLabel a
  let p (M : Finset H.Link) : H.𝔽 :=
    ((ε : ℤ) : H.𝔽) * ((s M : ℤ) : H.𝔽) * ∏ a ∈ M, z ℂ a
  have step (χ : AddChar G ℂ) :
      algebraMap ℂ H.𝔽 (χ (-ρ)) * Pf (H.T χ) * Pf ((H.Ψ χ).submatrix f f) =
      ∑ M ∈ Finset.univ.filter (H.Perfect (Set.range f)),
        p M * algebraMap ℂ H.𝔽 (χ (m M - ρ)) := by
    rw [mul_assoc,ratio,expand,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,map_mul]
    unfold p m
    ring
  simp_rw [step]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro M hM
  have perfect := (Finset.mem_filter.mp hM).2
  have ok : H.Selection (H.selected M) ∧ ports (H.selected M) = Set.range f :=
    (show H.selected M ∈ {D | H.Selection D ∧ ports D = Set.range f} by
      rw [← sel]; exact ⟨M,perfect,rfl⟩)
  have missing : m M ≠ ρ := by
    unfold m
    rw [← label _ perfect]
    exact hρ _ ok.1 (by rw [ok.2,a,b]) (by rw [ok.2,a]; exact hj)
  rw [← Finset.mul_sum,← map_sum,(characters G).2 _ (sub_ne_zero.mpr missing),map_zero,mul_zero]

/-- Lemma I.8 (Character sums of Pfaffians). A missing label gives a zero
character sum for every test with at most 2(|G| − 1) columns on each side,
with the same number on both sides in any order. -/
theorem characterSumsOfPfaffians [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) [LinearOrder (Node E R)] (ρ : G) (hρ : H.Missing ρ)
    (j : ℕ) (hj : j ≤ 2 * (Fintype.card G - 1)) («Π» : Matrix R (Fin (2 * j)) H.𝔽)
    (cols : H.BalancedColumns «Π») :
    ∑ χ : AddChar G ℂ, algebraMap ℂ H.𝔽 (χ (-ρ)) * Pf (H.T χ) * Pf («Π»ᵀ * H.Ψ χ * «Π») = 0 := by
  obtain ⟨S,size,supp⟩ := cols
  have sk (χ : AddChar G ℂ) : (H.Ψ χ)ᵀ = -H.Ψ χ := by
    rw [Ψ,transpose_submatrix,(characterSumsOfPfaffians_aux_inverse H χ).2]
    rfl
  simp_rw [fun χ ↦ characterSumsOfPfaffians_aux_expand (H.Ψ χ) (sk χ) «Π»,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  by_cases inj : Function.Injective f
  · simp only [inj,ite_true]
    by_cases zf : ∏ i, «Π» (f i) i = 0
    · simp [zf]
    have h (i) := supp i (f i) (show «Π» (f i) i ≠ 0 from
      fun h ↦ zf (Finset.prod_eq_zero (Finset.mem_univ i) h))
    have a : Set.range f ∩ H.A = f '' (S : Set _) := by
      ext x
      constructor
      · rintro ⟨⟨i,rfl⟩,hx⟩
        exact ⟨i,(h i).mpr hx,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,rfl⟩,(h i).mp hi⟩
    have b : Set.range f ∩ H.B = f '' (↑(Sᶜ) : Set _) := by
      ext x
      constructor
      · rintro ⟨⟨i,rfl⟩,hx⟩
        exact ⟨i,Finset.mem_compl.mpr (mt (h i).mp hx),rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,rfl⟩,mt (h i).mpr (Finset.mem_compl.mp hi)⟩
    have van := characterSumsOfPfaffians_aux_unit H ρ hρ j hj ⟨f,inj⟩
      (by change (Set.range f ∩ H.A).ncard = _; rw [a,inj.injOn.ncard_image,Set.ncard_coe_finset,size])
      (by change (Set.range f ∩ H.B).ncard = _
          rw [b,inj.injOn.ncard_image,Set.ncard_coe_finset,Finset.card_compl,size,Fintype.card_fin]
          omega)
    simp_rw [mul_left_comm _ (∏ i, «Π» (f i) i)]
    rw [← Finset.mul_sum]
    exact (congrArg ((∏ i, «Π» (f i) i) * ·) van).trans (mul_zero _)
  · simp [inj]

end GroupOptimization.DeltaModularIP.Cut
end
