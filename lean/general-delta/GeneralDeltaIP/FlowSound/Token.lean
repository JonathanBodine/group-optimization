import GeneralDeltaIP.FlowSound.Front

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

variable {X Y : J.Level}

theorem token_effect (ok : Valid J.A J.T r) (le : Y ⊆ X) (p : J.Word) (v : Fin J.n) :
    J.effect (J.token X Y p) v = (if newAt (J := J) X Y v then J.effect p v else 0) +
      delta J Y (J.front Y p) v - delta J X (J.front X p) v := by
  rw [delta_front ok,delta_front ok]
  simp only [effect,Finset.sum_apply,delta]
  have sum (c : Prop) [Decidable c] :
      (if c then ∑ i, J.contrib i (p i) v else 0) =
        ∑ i, if c then J.contrib i (p i) v else 0 := by by_cases h : c <;> simp [h]
  rw [sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hp : J.paid X i → J.paid Y i := paid_of le
  have hv : pending Y v → pending X v := pending_of (J := J) le
  simp only [token,payNow,newAt,past,mem_filter,mem_univ,true_and]
  by_cases a : J.paid X i <;> by_cases b : J.paid Y i <;>
    by_cases c : pending X v <;> by_cases d : pending Y v <;>
    first | exact absurd (hp a) b | exact absurd (hv d) c | simp [a,b,c,d]

end Sound

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
