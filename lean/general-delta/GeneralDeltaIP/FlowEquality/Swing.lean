import GeneralDeltaChallenges.FlowEqualitySwing
import GeneralDeltaIP.FlowEquality.Scale

/-! # Turning a single edge and combining incident turns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {K U J : Type} [Field K] [Algebra ℂ K] {d e : Derivation ℂ K K}
  {P Q : Matrix U J K} {A B : Matrix J J K} {Z : Matrix U U K}
  {s : K} {x : J} {u v a b : U → K}

theorem Pivot.combine (h : Pivot d P A x v) (k : Pivot e P A x a) (c : K) :
    Pivot (d + c • e) P A x (v + c • a) := by
  intro i
  obtain ⟨r,hr⟩ := h i
  obtain ⟨t,ht⟩ := k i
  refine ⟨r + c*t,?_⟩
  have eq : (P.map (d + c • e)).col i = (P.map d).col i + c • (P.map e).col i := by
    ext; simp
  rw [eq,hr,ht]
  ext
  simp
  ring

theorem Swing.combine (h : Swing d P Q A B Z s x v u) (k : Swing e P Q A B Z s x a b)
    (c : K) : Swing (d + c • e) P Q A B Z s x (v + c • a) (u + c • b) := by
  refine ⟨h.left.combine k.left c,h.right.combine k.right c,?_⟩
  have eq : Z.map (d + c • e) = Z.map d + c • Z.map e := by ext; simp
  rw [eq,h.turn,k.turn]
  ext
  simp [wedge,vecMulVec_apply]
  ring

theorem Swing.rule [Fintype U] (h : Swing d P Q A B Z s x v u) (sk : Zᵀ = -Z) :
    Rule (space Z) s (P.col x) v (Q.col x) u := by
  intro z hz
  rw [← h.turn]
  exact derive_project d Z sk z hz

variable {V : Type} {w : ℕ} (τ : Terminals V w)

theorem scale_fixed (ds : d s = 0) (b : Bool) : d (scale s b) = 0 := by
  cases b <;> simp [scale,ds]

private theorem pivot_of (M : Matrix (State V) (State V) K)
    (ds : d s = 0) (x y : State V) (c : K)
    (der : M.map d = c • wedge (M.col x) (M.col y)) :
    Pivot d (expose τ M s) M x (c • (expose τ M s).col y) := by
  intro i
  refine ⟨c * M i y,?_⟩
  ext z
  have entry := congrArg (fun N ↦ N (hole τ z) i) der
  simp [wedge,vecMulVec_apply] at entry
  simp [expose,Derivation.leibniz,scale_fixed ds,entry]
  ring

private theorem turn_of (M N : Matrix (State V) (State V) K) (ds : d s = 0)
    (x y : State V) (c : K)
    (m : M.map d = wedge (M.col x) (M.col y))
    (n : N.map d = c • wedge (N.col x) (N.col y)) :
    Swing d (expose τ M 1) (expose τ N s) M N
      (residual (M.submatrix (hole τ) (hole τ)) (N.submatrix (hole τ) (hole τ)) s) s x
      ((expose τ M 1).col y) (c • (expose τ N s).col y) := by
  refine ⟨?_,pivot_of τ N ds x y c n,?_⟩
  · simpa using pivot_of τ M (show d 1 = 0 by simp) x y 1 (by simpa using m)
  ext i j
  have dm := congrArg (fun T ↦ T (hole τ i) (hole τ j)) m
  have dn := congrArg (fun T ↦ T (hole τ i) (hole τ j)) n
  simp [wedge,vecMulVec_apply] at dm dn
  simp [residual_apply,wedge,vecMulVec_apply,expose,Derivation.leibniz,ds,scale_fixed ds,dm,dn]
  simp only [show ∀ b, scale (1:K) b = 1 by simp [scale]]
  ring

theorem edgeSwing : EdgeSwing := by
  intro V I G _ _ _ w f γ τ j s δ basis fixed e
  have h := partial_inv basis f (twist γ 1) (baseline γ 1) e
  have k := partial_inv basis f (twist γ j) (baseline γ j) e
  have iden : twist γ (1 : AddChar G ℂ) (V := V) = fun _ ↦ 1 := by ext; simp [twist]
  rw [iden,show fieldConst V I 1 = 1 by simp [fieldConst],one_smul] at h
  simp only [defect,response,iden]
  constructor
  · exact turn_of τ _ _ (fixed e) _ _ _ h k
  apply turn_of τ _ _ (by simp [fixed e])
  · ext i j
    have t := congrArg (fun T ↦ T i j) h
    simp [wedge,vecMulVec_apply] at t ⊢
    rw [t,neg_sub]
  ext i l
  have t := congrArg (fun T ↦ T i l) k
  simp [wedge,vecMulVec_apply] at t ⊢
  rw [t]
  change -(char V I j (charge γ e) * _) = _
  ring

end GroupOptimization.GeneralDeltaIP.Flow.Equality
