import TrimodularIP.Sites.Change

/-! # Recharting the entire slab about a denominator-three vertex -/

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

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

theorem change_of_readings (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (f : ι' ⊕ κ' → ι ⊕ κ) (hf : Surjective f)
    (he : ∀ i, (∀ x, Positive.read D' F' x i = Positive.read D F (v + L x) (f i)) ∨
      ∀ x, Positive.read D' F' x i = 1 - Positive.read D F (v + L x) (f i)) :
    Nonempty (Change D F D' F' v) := by
  refine ⟨L,?_,?_⟩
  · rintro ⟨i,b⟩
    rcases he i with eq|eq
    · exact ⟨(f i,b),fun x ↦ by rw [slack_atom,slack_atom,eq]⟩
    exact ⟨(f i,!b),fun x ↦ by rw [slack_atom,slack_atom,eq];cases b <;> simp⟩
  rintro ⟨j,b⟩
  obtain ⟨i,rfl⟩ := hf j
  rcases he i with eq|eq
  · exact ⟨(i,b),fun x ↦ by rw [slack_atom,slack_atom,eq]⟩
  exact ⟨(i,!b),fun x ↦ by rw [slack_atom,slack_atom,eq];cases b <;> simp⟩

namespace NewChart

variable {X : UnitBox (ι ⊕ κ) n} {B A : Matrix (Fin n) (Fin n) ℤ}
  {M : Matrix (X.Tight x) (Fin n) ℤ} {u₀ : Fin n → ℤ}
  (g : Physical D F γ X B r) (he : realVec r + realMat B *ᵥ x = v)
  (hf : X.Frame x A M u₀ 3)

def direction (g : Physical D F γ X B r) (hf : X.Frame x A M u₀ 3) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun z := realMat B *ᵥ ((realMat A)⁻¹ *ᵥ z)
  invFun z := realMat A *ᵥ ((realMat B)⁻¹ *ᵥ z)
  map_add' _ _ := by simp [mulVec_add]
  map_smul' _ _ := by simp [mulVec_smul]
  left_inv z := by
    dsimp only
    rw [mulVec_mulVec ((realMat A)⁻¹ *ᵥ z),nonsing_inv_mul _ g.unit,one_mulVec,mulVec_mulVec,
      mul_nonsing_inv _ (det_isUnit hf.nonsing),one_mulVec]
  right_inv z := by
    dsimp only
    rw [mulVec_mulVec ((realMat B)⁻¹ *ᵥ z),nonsing_inv_mul _ (det_isUnit hf.nonsing),one_mulVec,
      mulVec_mulVec,mul_nonsing_inv _ g.unit,one_mulVec]

include g he hf

theorem frame_change (hx : X.Feasible x) :
    Nonempty (Change D F M (realMat (X.looseMatrix x) * (realMat A)⁻¹) v) := by
  let L := direction g hf
  let f : X.Tight x ⊕ X.Loose x → ι ⊕ κ := Sum.elim Subtype.val Subtype.val
  have hs : Surjective f := by
    intro i
    by_cases ht : X.slack x i = 0 ∨ X.slack x i = 1
    · exact ⟨.inl ⟨i,ht⟩,rfl⟩
    obtain ⟨hl,hu⟩ := hx.1 i
    exact ⟨.inr ⟨i,hl.lt_of_ne (Ne.symm (not_or.mp ht).1),hu.lt_of_ne (not_or.mp ht).2⟩,rfl⟩
  have hr (z : Fin n → ℝ) (a) : Positive.read D F (v + L z) a =
      X.slack x a + (realMat X.Q *ᵥ ((realMat A)⁻¹ *ᵥ z)) a := by
    rw [Positive.read_add,g.slack,he,g.slopes,← mulVec_mulVec]
    rfl
  refine change_of_readings L f hs ?_
  rintro (i|i)
  · have hM (z) : (realMat M *ᵥ z) i =
        realVec (X.tightMatrix x i) ⬝ᵥ ((realMat A)⁻¹ *ᵥ z) := by
      rw [hf.positions,← mulVec_mulVec]
      rfl
    rcases i.property with h0|h1
    · have hrow : realVec (X.tightMatrix x i) = realMat X.Q i.val := by
        ext j; simp [UnitBox.tightMatrix,h0,realMat]
      left
      intro z
      rw [read_old,hM,hrow,hr,show f (.inl i) = i.val from rfl,h0,zero_add]
      rfl
    have hrow : realVec (X.tightMatrix x i) = -realMat X.Q i.val := by
      ext j; simp [UnitBox.tightMatrix,h1,realMat]
    right
    intro z
    rw [read_old,hM,hrow,hr,show f (.inl i) = i.val from rfl,h1,neg_dotProduct]
    change -_ = 1 - (1 + realMat X.Q i.val ⬝ᵥ _)
    ring
  have hF (z) : ((realMat (X.looseMatrix x) * (realMat A)⁻¹) *ᵥ z) i =
      (X.looseSign x i : ℝ) * (realMat X.Q *ᵥ ((realMat A)⁻¹ *ᵥ z)) i.val := by
    rw [← mulVec_mulVec]
    simp [mulVec,dotProduct,realMat,UnitBox.looseMatrix,mul_sum,mul_assoc]
  have h3 : IntegralPoint ((3:ℝ) • x) := by simpa using hf.denominator.2.1
  rcases UnitBox.loose_thirds h3 i with e|e
  · left
    intro z
    rw [read_loose,hF,hr,show f (.inr i) = i.val from rfl,e]
    simp [UnitBox.looseSign,e]
  right
  intro z
  rw [read_loose,hF,hr,show f (.inr i) = i.val from rfl,e]
  norm_num [UnitBox.looseSign,e]
  ring

end NewChart


theorem change_exists (hm : MassRows D F γ) (hex : Excludes D F γ)
    (hv : Vertex D F v) (hc : Chart D F γ v 3) :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : Fintype κ')
      (D' : Matrix ι' (Fin n) ℤ) (F' : Matrix κ' (Fin n) ℝ) (γ' : Fin n → ℤ),
      MassRows D' F' γ' ∧ Nonempty (Change D F D' F' v) := by
  obtain ⟨X,B,r,g⟩ := physical_exists hm
  obtain ⟨x,hx,he⟩ := g.vertex hv
  have hn := no_grid hm hex hv.1
  have hx' : ¬IntegralPoint x := fun h ↦ hn ((physical_lattice hm).mpr (g.target he h))
  have hl : Nonempty (X.Loose x) := by
    by_contra h
    apply hn
    apply grid_iff.mpr
    intro i
    rw [← he,← g.slack]
    obtain ⟨h₁,h₂⟩ := hx.1.1 i
    rcases h₁.eq_or_lt with e|e
    · exact ⟨0,by simp [← e]⟩
    rcases h₂.eq_or_lt with e'|e'
    · exact ⟨1,by simp [e']⟩
    exact (h ⟨i,e,e'⟩).elim
  obtain ⟨b,hb⟩ := hx.basis_exists
  obtain ⟨M,u,m,hf⟩ := UnitBox.frame_of_basis (g.minor hm) hx' hb
  rcases hf.prime with rfl|rfl
  · exfalso
    apply hn
    apply grid_iff.mpr
    intro i
    obtain ⟨s,hs⟩ := hc.grid i
    obtain ⟨t,ht⟩ := (g.chart he hf hv.1 hx').grid i
    refine ⟨s-t,?_⟩
    norm_num at hs ht ⊢
    linarith
  obtain ⟨_,γ',hm',_⟩ := hf.thirds hl
  exact ⟨X.Tight x,X.Loose x,inferInstance,inferInstance,M,_,γ',hm',
    NewChart.frame_change g he hf hx.1⟩


end Projection
end GroupOptimization.TrimodularIP.Sites
