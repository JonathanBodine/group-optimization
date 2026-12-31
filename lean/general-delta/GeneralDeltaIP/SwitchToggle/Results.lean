import GeneralDeltaIP.SwitchExchange.Results
import GeneralDeltaIP.SwitchStar.Results

/-! # Two independent endpoint choices for each reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

theorem toFrame : ToFrame := by
  intro E V _ _ p q a z A x y even sx sy inj move
  obtain ⟨B,all⟩ := exchange a z A _ _ inj move
  refine ⟨B,?_⟩
  intro b c
  obtain ⟨t,star,eq⟩ := all (Sum.elim b c)
  have collapse : grouped A t = toggle B b c := by
    funext i j
    rw [eq,Fintype.sum_sum_type]
    have swap (w : Rect p q × Bool → V) (s : Units A id w) (k) :
        A i (w (k,false)) - A i (w (k,true)) = if i = k then 1 else 0 := by
      by_cases eq : i = k <;> simpa only [id_eq,eq,ite_true,ite_false] using s.2 i k
    simp only [both,branch,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,
      swap x sx,swap y sy,toggle,Pi.add_apply]
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · simp [Pi.single_apply,eq_comm,add_assoc]
    · intro k _ ne
      simp [Ne.symm ne]
    · simp
    · intro k _ ne
      simp [Ne.symm ne]
    · simp
  rw [← collapse]
  exact starMinor _ _ _ _ even star

end GroupOptimization.GeneralDeltaIP.Switch
