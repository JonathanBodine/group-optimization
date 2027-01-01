import GeneralDeltaIP.FlowEquality.Lost
import GeneralDeltaIP.AstraWalks.VertexSets

/-! # Rank lost under object deletion with arbitrary port weights -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Equality Matrix Finset Module
open scoped Classical

open private loss from GeneralDeltaIP.FlowEquality.Loss

variable {V I P : Type} [Fintype V] [Fintype I] {f : I → Dart V}
  {τ : P → State V} {S : Finset (State V)} {X Y : Finset V} {s : P → ℂ} {d : Var V I}

def display (τ : P → State V) (A : Matrix (State V) (State V) (Fn V I)) (s : P → ℂ) :=
  Matrix.of fun i x ↦ algebraMap ℂ (Fn V I) (s i) * A (mate (τ i)) x

variable [Fintype P]

theorem display_loss (f : I → Dart V) (X : Finset V) (c : I ⊕ V → ℂ)
    (base : ∀ v, c (.inr v) = 1) (τ : P → State V) (s : P → ℂ) :
    (display τ (inv f c) s - display τ (inv f (trim f X c)) s).rank ≤ 4*X.card := by
  let A := generic f c
  let B := generic f (trim f X c)
  have ha : IsUnit A.det := generic_unit f _ base
  have hb : IsUnit B.det := generic_unit f _ (trim_base f X c base)
  have eq : inv f c - inv f (trim f X c) = B⁻¹ * (B-A) * A⁻¹ := by
    rw [Matrix.mul_sub,B.nonsing_inv_mul hb,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,A.mul_nonsing_inv ha,Matrix.mul_one]
    rfl
  have rank : (inv f c - inv f (trim f X c)).rank ≤ 4*X.card := by
    rw [eq]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [← neg_sub A,← neg_one_smul (Fn V I)]
    exact (rank_scale _ _).trans (loss f X c)
  have disp : display τ (inv f c) s - display τ (inv f (trim f X c)) s =
      diagonal (fun i ↦ algebraMap ℂ (Fn V I) (s i)) *
        (inv f c - inv f (trim f X c)).submatrix (mate ∘ τ) id := by
    ext
    simp [display,mul_sub]
  rw [disp]
  exact (rank_mul_le_right _ _).trans ((rank_submatrix_le _ _ _).trans rank)

omit [Fintype I] in
private theorem reach_hole (sub : ∀ i, τ i ∈ S) (i) :
    Arrives f S X (mate (mate (τ i))) := by
  rw [mate_twice]
  exact arrived (sub _)

theorem approx_display (sub : ∀ i, τ i ∈ S) (cut : Isolated f S X Y) (varies : Varies f Y d)
    (s : P → ℂ) (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1) :
    ∃ W : Submodule (Fn V I) (P → Fn V I), finrank (Fn V I) W ≤ 8*X.card ∧
      ∀ y, Arrives f S X (mate y) →
        ((display τ (inv f c) s).map d).col y ∈ W := by
  let A := display τ (inv f c) s
  let B := display τ (inv f (trim f X c)) s
  refine ⟨space ((A-B).map d),(derive_rank d (A-B)).trans
    ((Nat.mul_le_mul_left _ (display_loss f X c base τ s)).trans (by omega)),?_⟩
  intro y arrive
  have eq : ((display τ (inv f c) s).map d).col y = ((A-B).map d).col y := by
    ext i
    have z := ignore cut varies c base (reach_hole sub i) arrive
    simp [A,B,display,Derivation.leibniz,z]
  rw [eq]
  exact col_mem _ _

theorem accessible_display (sub : ∀ i, τ i ∈ S) :
    let c : I ⊕ V → ℂ := fun _ ↦ 1

    ∃ W : Submodule (Fn V I) (P → Fn V I), finrank (Fn V I) W ≤ 4*X.card ∧
      ∀ y, (display τ (inv f c) 1).col y ∉ W → Arrives f S X y := by
  intro c
  let B := display τ (inv f (trim f X c)) 1
  refine ⟨space (display τ (inv f c) 1 - B),display_loss f X c (fun _ ↦ rfl) τ 1,?_⟩
  intro y out
  by_contra no
  have zero (i) : B i y = 0 := by
    have z : inv f (trim f X c) (mate (τ i)) y = 0 :=
      by_contra (fun ne ↦ no (trim_reach c (fun _ ↦ rfl) (reach_hole sub i) ne))
    simp [B,display,z]
  have eq : (display τ (inv f c) 1 - B).col y = (display τ (inv f c) 1).col y := by ext; simp [zero]
  exact out (eq ▸ col_mem (display τ (inv f c) 1 - B) y)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
