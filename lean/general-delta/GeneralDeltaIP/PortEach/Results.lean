import GeneralDeltaChallenges.PortProfile
import GeneralDeltaIP.PortAttain.Results
import GeneralDeltaIP.PortClear.Results
import GeneralDeltaIP.PortFundamental.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

/-! # Individual directions of residual columns -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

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

theorem residualSubset : ResidualSubset := by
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

theorem residualEach : ResidualEach := by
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

end GroupOptimization.GeneralDeltaIP.PortMinor
