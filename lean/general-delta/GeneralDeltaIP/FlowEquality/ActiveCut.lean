import GeneralDeltaIP.FlowEquality.Mix
import GeneralDeltaIP.FlowEquality.PlaneCut

/-! # A bounded deletion isolates the support of a mixing coefficient -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

theorem plain_eq [Fintype V] [Fintype I] (f : I → Dart V) (τ : Terminals V w) :
    plain f τ = (generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ τ) id := by
  ext
  simp [plain,expose,scale,inv,hole]

theorem active_mem [Fintype V] {f : I → Dart V} {δ : I ⊕ V → Var V I} {b : Fn V I} {v : V} :
    v ∈ active f δ b ↔ ∃ i, touches f v i ∧ δ (.inl i) b ≠ 0 := by
  simp [active]

theorem defect_skew [Fintype V] [Fintype I] (f : I → Dart V) (γ : I → G)
    (τ : Terminals V w) (j : AddChar G ℂ) (s : Fn V I) :
    (defect f γ τ j s)ᵀ = -defect f γ τ j s := by
  have eq (j : AddChar G ℂ) (x y) : response f γ τ j x y = -response f γ τ j y x :=
    congrArg (fun M ↦ M (hole τ y) (hole τ x))
      (skew_inverse _ (generic_skew f _) (generic_unit f _ (baseline γ j)))
  ext x y
  simp only [transpose_apply,Matrix.neg_apply,defect,residual_apply]
  rw [eq _ y x,eq j y x]
  ring

theorem Clears.base {f : I → Dart V} {τ : Terminals V w}
    {K : Type} [Field K] {P : Matrix (Port w) (State V) K} {W : Submodule K (Port w → K)}
    {X : Finset V} (cut : Clears f τ P W X) {y z : State V}
    (a : Access (directed f) (univ.image τ) (both X) y)
    (b : Access (directed f) (univ.image τ) (both X) (mate y)) (eq : y.1 = z.1) :
    Independent W (P.col z) (P.col (mate z)) := by
  obtain ⟨v,i⟩ := y
  obtain ⟨u,j⟩ := z
  change v = u at eq
  subst u
  cases i <;> cases j
  · exact (cut (.inr v) b a).swap
  · exact cut (.inr v) b a
  · exact (cut (.inr v) a b).swap
  exact cut (.inr v) a b

theorem activeCut : ActiveCut := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack Z low x a b c rep
  let P := plain f τ
  let W := space Z ⊔ plane (Fn V I) (P.col x) (P.col (mate x))
  have dim : Module.finrank (Fn V I) W ≤ n+2 :=
    (dim_sum _ _).trans (Nat.add_le_add low (dim_plane _ _))
  obtain ⟨X,size,cut⟩ := planeCut f p (n+2) τ W pack dim
  rw [← plain_eq] at cut
  have turns := edgeSwing f γ τ j s δ basis fixed
  let Q := colored f γ τ j s
  have ref (z : State V) : ∃ d : Var V I, Swing d P Q (inv f (fun _ ↦ 1)) (inv f (twist γ j))
      Z s z (P.col (mate z)) (Q.col (mate z)) := by
    obtain ⟨v,d⟩ := z
    have h := turns (.inr v)
    simp only [charge,char_zero,one_smul] at h
    cases d
    · exact ⟨_,h.2⟩
    exact ⟨_,h.1⟩
  have sk := defect_skew f γ τ j s
  refine ⟨X,size,?_⟩
  intro y ay by' active
  have base (z : State V) (eq : y.1 = z.1) := cut.base ay by' eq
  obtain ⟨i,touch,live⟩ := active_mem.mp active
  rcases touch with e|e
  · have free := base (f i).tail e.symm
    obtain ⟨_,k⟩ := ref (f i).tail
    exact change_block rep sk ns (turns (.inl i)).1 k live free
  have free := base (mate (f i).head) e.symm
  have neg : (-δ (.inl i)) b ≠ 0 := by simp [live]
  obtain ⟨_,k⟩ := ref (mate (f i).head)
  exact change_block rep sk ns (turns (.inl i)).2 k neg free

end GroupOptimization.GeneralDeltaIP.Flow.Equality
