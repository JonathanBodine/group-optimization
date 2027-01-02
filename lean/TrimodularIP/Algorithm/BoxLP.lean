import TrimodularChallenges.Bits
import TrimodularIP.Algorithm.Vertex

/-!
# LP branches of Lemma 3.3

Compactness gives an optimum on a nonempty face. An extreme point of
its maximizing set is a vertex of the whole box. This certifies the
mathematical specification for the LP calls, independently of a choice
of implementation.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Set
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n} {x d : Fin n → ℝ}
  {J : Finset ι} {b : ι → ℤ}

theorem slack_continuous (X : UnitBox ι n) (i : ι) :
    Continuous (fun x ↦ X.slack x i) := by
  unfold slack
  exact continuous_const.add
    ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id))

theorem feasible_closed (X : UnitBox ι n) : IsClosed {x | X.Feasible x} := by
  simp only [Feasible,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun i ↦ ?_)
  · exact (isClosed_le continuous_const (X.slack_continuous i)).inter
      (isClosed_le (X.slack_continuous i) continuous_const)
  · exact isClosed_iInter fun _ ↦ isClosed_eq (X.slack_continuous i) continuous_const

theorem face_closed (X : UnitBox ι n) (J : Finset ι) (b : ι → ℤ) :
    IsClosed {x | X.Face J b x} := by
  simp only [Face,Set.ofPred_and,Set.ofPred_forall]
  exact X.feasible_closed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (X.slack_continuous i) continuous_const)

theorem Face.segment (h : X.Face J b x) (hp : Pattern J b)
    (hy : X.Feasible (x + d)) (hz : X.Feasible (x - d)) :
    X.Face J b (x + d) ∧ X.Face J b (x - d) := by
  have e (i) : X.slack (x + d) i + X.slack (x - d) i = 2 * X.slack x i := by
    simp only [slack,mulVec_add,mulVec_sub,Pi.add_apply,Pi.sub_apply]
    ring
  have eq (i) (hi : i ∈ J) :
      X.slack (x + d) i = b i ∧ X.slack (x - d) i = b i := by
    have h1 := e i
    rw [h.2 i hi] at h1
    rcases hp i hi with he|he <;> rw [he] at h1 ⊢ <;> norm_num at h1 ⊢ <;>
      constructor <;> linarith [hy.1 i,hz.1 i]
  exact ⟨⟨hy,fun i hi ↦ (eq i hi).1⟩,⟨hz,fun i hi ↦ (eq i hi).2⟩⟩

variable [Fintype ι]

theorem feasible_compact (h : Full X.Q) : IsCompact {x | X.Feasible x} := by
  obtain ⟨f,hf⟩ := full_iff.mp h
  let B := X.Q.submatrix f id
  let g := fun w : ι → ℝ ↦ (realMat B)⁻¹ *ᵥ fun i ↦ w (f i) - X.a (f i)
  have hg : Continuous g := continuous_const.matrix_mulVec (continuous_pi fun i ↦
    (continuous_apply _).sub continuous_const)
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1) |>.image hg).of_isClosed_subset
    X.feasible_closed ?_
  intro x hx
  refine ⟨X.slack x,⟨fun i ↦ (hx.1 i).1,fun i ↦ (hx.1 i).2⟩,?_⟩
  have he : (fun i ↦ X.slack x (f i) - X.a (f i)) = realMat B *ᵥ x := by
    ext i
    exact add_sub_cancel_left _ _
  unfold g
  rw [he,mulVec_mulVec,nonsing_inv_mul _ (det_isUnit (B := B) hf),one_mulVec]

theorem face_compact (h : Full X.Q) (J : Finset ι) (b : ι → ℤ) :
    IsCompact {x | X.Face J b x} :=
  (feasible_compact h).of_isClosed_subset (X.face_closed J b) (fun _ hx ↦ hx.1)

theorem face_answer_exists (h : Full X.Q) (ℓ : Fin n → ℤ) (hp : Pattern J b) :
    ∃ a, X.FaceAnswer ℓ J b a := by
  let S := {x | X.Face J b x}
  by_cases hn : S.Nonempty
  · let f := fun x : Fin n → ℝ ↦ realVec ℓ ⬝ᵥ x
    have hc : Continuous f := continuous_const.dotProduct continuous_id
    have hs : IsCompact S := face_compact h J b
    obtain ⟨m,hm,hmax⟩ := hs.exists_isMaxOn hn hc.continuousOn
    let T := S ∩ {x | f x = f m}
    have ht : IsCompact T := hs.inter_right (isClosed_eq hc continuous_const)
    obtain ⟨v,⟨hvs,hve⟩,he⟩ := ht.extremePoints_nonempty ⟨m,hm,rfl⟩
    change f v = f m at hve
    refine ⟨some v, hvs, ⟨hvs.1,?_⟩,fun x hx ↦ (hmax hx).trans_eq hve.symm⟩
    intro d hy hz
    obtain ⟨hys,hzs⟩ := Face.segment hvs hp hy hz
    have ha : f (v + d) + f (v - d) = 2 * f m := by
      rw [← hve]
      unfold f
      rw [dotProduct_add,dotProduct_sub]; ring
    have hyt : v + d ∈ T := ⟨hys,by
      change f (v + d) = f m
      linarith [show f (v + d) ≤ f m from hmax hys,show f (v - d) ≤ f m from hmax hzs]⟩
    have hzt : v - d ∈ T := ⟨hzs,by
      change f (v - d) = f m
      linarith [show f (v + d) ≤ f m from hmax hys,show f (v - d) ≤ f m from hmax hzs]⟩
    exact add_eq_left.mp (he hyt hzt ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩)
  exact ⟨none,fun x hx ↦ hn ⟨x,hx⟩⟩

end GroupOptimization.TrimodularIP.UnitBox
