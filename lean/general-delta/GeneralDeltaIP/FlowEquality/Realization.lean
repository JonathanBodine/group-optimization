import GeneralDeltaIP.FlowEquality.MinorBase
import GeneralDeltaIP.FlowEquality.Specialize

/-! # Specializing the variables to a prescribed supported skew matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I K : Type} [Fintype V] [Fintype I] (f : I → Dart V)

private def build : (I ⊕ V → ℂ) →+ Matrix (State V) (State V) ℂ where
  toFun := adjacency f
  map_zero' := by ext; simp [adjacency,Matrix.sum_apply,alt]
  map_add' := by
    intro a b
    ext x y
    simp only [adjacency,Matrix.add_apply,Matrix.sum_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [alt,of_apply,Pi.add_apply]
    split_ifs <;> ring

private theorem contains (e : I ⊕ V) (a : ℂ) :
    alt (leftEnd f e) (rightEnd f e) a ∈ (build f).range := by
  refine ⟨Pi.single e a,?_⟩
  change adjacency f _ = _
  rw [adjacency,sum_eq_single e]
  · rw [Pi.single_eq_same]
  · intro j _ ne
    ext
    simp [alt,ne]
  simp

private theorem make (x y : State V) (edge : Edge (directed f) x y) (a : ℂ) :
    alt x y a ∈ (build f).range := by
  have flip (x y : State V) : alt x y a = alt y x (-a) := by
    ext
    simp only [alt,of_apply,and_comm]
    split_ifs <;> ring
  rcases edge with rfl|⟨i,⟨rfl,e⟩|⟨rfl,e⟩⟩
  · obtain ⟨v,b⟩ := x
    cases b
    · rw [flip]
      exact contains f (.inr v) _
    exact contains f (.inr v) _
  · have eq : y = mate (f i).head := by rw [← e]; simp [mate]
    rw [eq]
    exact contains f (.inl i) _
  have eq : y = (f i).tail := by simpa [mate] using congrArg mate e
  rw [eq,flip]
  exact contains f (.inl i) _

theorem realize {A : Finset (State V)} {B : Matrix (State V) (State V) ℂ}
    (h : Based f A B) (c : I ⊕ V → ℂ) (nz : ∀ i, c i ≠ 0) :
    ∃ e : I ⊕ V → ℂ, (poly f c).map (MvPolynomial.eval e) = B := by
  have eq : B = ∑ x, ∑ y, alt x y (B x y / 2) := by
    ext x y
    have e : B y x = -B x y := congrArg (fun N ↦ N x y) h.1
    simp [Matrix.sum_apply,alt,sum_sub_distrib,ite_and,sum_ite_eq']
    rw [sum_eq_single y,sum_eq_single x]
    · simp [e]; ring
    · intro z _ h; simp [h]
    · simp
    · intro z _ h; simp [h]
    · simp
  have mem : B ∈ (build f).range := by
    rw [eq]
    refine AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.sum_mem _ fun j _ ↦ ?_
    by_cases z : B i j = 0
    · have van : alt i j (B i j / 2) = 0 := by ext; simp [alt,z]
      rw [van]
      exact AddSubgroup.zero_mem _
    exact make f i j (h.2 i j z).2.2 _
  obtain ⟨a,eq'⟩ := mem
  refine ⟨fun i ↦ a i / c i,?_⟩
  rw [poly,adjacency_map]
  simpa [div_mul_cancel₀ _ (nz _),build] using eq'

end GroupOptimization.GeneralDeltaIP.Flow.Equality
