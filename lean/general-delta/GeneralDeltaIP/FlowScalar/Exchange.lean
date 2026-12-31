import GeneralDeltaChallenges.FlowScalarNetwork

/-! # Tracing one unit in the difference of two binary flows -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {V E : Type} [DecidableEq V] (t h : E → V)

private theorem next (e : E) (u : V) (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1)
    (pos : 0 < inc t h e u * d) :
    ∃ v, ∀ w, inc t h e w * d = unit u w - unit v w := by
  unfold inc unit at pos
  by_cases he : h e = u <;> by_cases te : t e = u <;> simp [he,te] at pos
  · have : d = 1 := by omega
    exact ⟨t e,fun _ ↦ by simp [inc,he,this]⟩
  have : d = -1 := by omega
  exact ⟨h e,fun _ ↦ by simp [inc,te,this]⟩

private theorem trace [DecidableEq E] (d : E → ℤ) (hd : ∀ e, -1 ≤ d e ∧ d e ≤ 1)
    (b : V → ℤ) (T : Finset E) (u : V)
    (res : ∀ w, ∑ e ∈ T, inc t h e w * d e = b w + unit u w) :
    ∃ (v : V) (S : Finset E), b v < 0 ∧ S ⊆ T ∧
      ∀ w, ∑ e ∈ S, inc t h e w * d e = unit u w - unit v w := by
  by_cases neg : b u < 0
  · exact ⟨u,∅,neg,empty_subset _,fun _ ↦ by simp⟩
  have pos : 0 < ∑ e ∈ T, inc t h e u * d e := by rw [res]; simp [unit]; omega
  have some : ∃ e ∈ T, 0 < inc t h e u * d e := by
    by_contra! no
    exact pos.not_ge (sum_nonpos no)
  obtain ⟨e,he,step⟩ := some
  obtain ⟨v,eq⟩ := next t h e u _ (hd e) step
  have sub : ∀ w, ∑ f ∈ T.erase e, inc t h f w * d f = b w + unit v w := by
    intro w
    have g := res w
    rw [← add_sum_erase _ _ he,eq] at g
    omega
  obtain ⟨a,S,ha,st,hs⟩ := trace d hd b (T.erase e) v sub
  have bad : e ∉ S := fun g ↦ notMem_erase _ _ (st g)
  refine ⟨a,insert e S,ha,insert_subset he (st.trans (erase_subset _ _)),fun w ↦ ?_⟩
  rw [sum_insert bad,eq,hs]
  omega
termination_by T.card
decreasing_by exact card_erase_lt_of_mem he

theorem binaryExchange : BinaryExchange := by
  intro E V _ _ t h x y u bx by' lt
  classical
  let d := fun e ↦ x e - y e
  let b := fun w ↦ net t h x w - net t h y w - unit u w
  have hd (e) : -1 ≤ d e ∧ d e ≤ 1 := by
    have a := bx e
    have c := by' e
    unfold Bit at a c
    unfold d
    omega
  have res (w) : ∑ e, inc t h e w * d e = b w + unit u w := by
    simp [b,d,net,mul_sub,sum_sub_distrib]
  obtain ⟨v,S,hv,_,eq⟩ := trace t h d hd b univ u res
  have ne : u ≠ v := by
    rintro rfl
    simp [b,unit] at hv
    omega
  simp [b,unit,ne] at hv
  let z := fun e ↦ if e ∈ S then d e else 0
  have netz (w) : net t h z w = unit u w - unit v w := by
    simpa [net,z,mul_ite,← sum_filter] using eq w
  refine ⟨v,fun e ↦ x e - z e,fun e ↦ y e + z e,hv,?_,?_,fun e ↦ by ring,?_,?_⟩
  · intro e
    by_cases g : e ∈ S <;> simp [z,d,g,bx,by']
  · intro e
    by_cases g : e ∈ S <;> simp [z,d,g,bx,by']
  · intro w
    have r := netz w
    simp only [net,mul_sub,sum_sub_distrib] at r ⊢
    omega
  intro w
  have r := netz w
  simp only [net,mul_add,sum_add_distrib] at r ⊢
  omega

end GroupOptimization.GeneralDeltaIP.FlowScalar
