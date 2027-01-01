import GeneralDeltaChallenges.AstraWalksAlternating
import GeneralDeltaIP.FlowEquality.Border

/-! # Block elimination in the prescribed index order -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K I J G : Type} [Field K]

private theorem commute_pf (B : I → I → K) (sk : Skew B) (L R : List I)
    (h : (-1 : K)^L.length = 1) : pf B (L ++ R) = pf B (R ++ L) := by
  have go (N : List I) (x : I) (L M : List I) :
      pf B (N ++ L ++ x :: M) = (-1 : K)^L.length * pf B (N ++ x :: (L ++ M)) := by
    induction L generalizing N with
    | nil => simp
    | cons z L ih =>
      rw [show N ++ z :: L = (N ++ [z]) ++ L by simp,ih]
      simp only [List.append_assoc,List.singleton_append]
      rw [swap sk N z x _]
      simp [pow_succ]
  suffices ∀ N, pf B (N ++ L ++ R) = pf B (N ++ R ++ L) from this []
  induction R with
  | nil => simp
  | cons x R ih =>
    intro N
    rw [go N x L R,h,one_mul]
    simpa using ih (N ++ [x])

theorem schur [Fintype I] [DecidableEq I] [CharZero K] (T : Matrix I I K) (F : Matrix I J K)
    (L : List I) (R : List J) (sk : Tᵀ = -T) (unit : IsUnit T.det)
    (nd : L.Nodup) (all : ∀ x, x ∈ L) :
    pf (border T F.col) (L.map Sum.inr ++ R.map Sum.inl) =
      pf (fun i j ↦ T i j) L * pf (fun i j ↦ (Fᵀ * T⁻¹ * F) i j) R := by
  have even : (-1 : K)^L.length = 1 := by
    have len : L.length = Fintype.card I := by
      rw [← List.toFinset_card_of_nodup nd,
        show L.toFinset = univ from eq_univ_of_forall (by simpa),card_univ]
    rw [len]
    apply mul_right_cancel₀ unit.ne_zero
    rw [one_mul,← Matrix.det_neg,← sk,Matrix.det_transpose]
  have s : Skew (border T F.col) := by
    intro x y
    cases x <;> cases y <;> simp [border]
    exact (congrFun (congrFun sk _ ) _)
  rw [commute_pf _ s _ _ (by simpa),borderSchur T _ L sk unit all R,mul_comm,Matrix.mul_assoc]
  rfl

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
