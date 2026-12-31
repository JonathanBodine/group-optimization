import GeneralDeltaChallenges.MatesSynchronize

/-! # Each omitted run contributes zero to the equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

variable {M : Matching n} {N : Matching m} {D : Book n S T d} {E' : Book m S T d}
  {g : Label n → Label m}

private theorem oneShore (sum : GapSum) (co : Shores)
    (h : Embeds M N D E' g) (skip : ∀ i, ¬primary N i → E'.weight i = 0)
    (v w : Bits (Label m)) (kept : ∀ i, w (g i) = v (g i))
    (same : ∀ b (i : Fin m), (i.succ,b) ∉ Set.range g → w (i.castSucc,b) = w (i.succ,b))
    (valid : ∀ i, primary N i → w i = v i) (t : Fin d) (z : Bits T) (b : Bool) :
    (∑ j, residual E' v t z (j,b) • E'.weight (j,b)) =
      ∑ i, residual D (v ∘ g) t z (i,b) • D.weight (i,b) := by
  obtain ⟨_,_,mono,eq,mem⟩ := co h.toAligned
  have letters (i : Fin (n+1)) := h.same (i,b)
  simp only [eq,letter,Prod.mk.injEq] at letters
  have total := congrFun (congrArg (fun p ↦ p.2.2) h.head) b
  let u (j : Fin (m+1)) : Arg T d := (w (j,b),t,z)
  have zero := sum (shore g b) (fun i ↦ charge D (i,b)) (fun j ↦ charge E' (j,b)) u (mono b)
    (fun i ↦ by unfold charge; rw [(letters i).1,(letters i).2.1]) (fun i ↦ (letters i).2.2)
    total (fun i hi ↦ by
      unfold u
      rw [same b i (mt (mem b i.succ).mp hi)])
  refine Eq.trans ?_ (zero.trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : primary N (j,b)
    · simp only [charge,u,valid _ hj,residual]
    simp only [charge,u,skip _ hj,smul_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [charge,u,← eq,kept,residual,Function.comp_apply]

theorem conservedOf (sum : GapSum) (co : Shores) (pad : Fill) : Conserved := by
  intro S T n m d M N D E g h skip v t z join
  obtain ⟨w,kept,same,valid⟩ := pad h.toAligned v
  unfold balance
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm, sum_comm (s := univ (α := Fin (n+1)))]
  exact Finset.sum_congr rfl fun b _ ↦ oneShore sum co h skip v w kept same (valid join) t z b

end GroupOptimization.GeneralDeltaIP.Mates
