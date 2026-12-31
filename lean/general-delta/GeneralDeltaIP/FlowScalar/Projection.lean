import GeneralDeltaIP.FlowScalar.Numbering

/-! # Exact projection from open slots to the three terminals -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

open Finset FlowPrivate ResiduePatterns

variable (L : Layout) (z : Fin L.mArcs → ℤ)

def expand := z ∘ arcId L.p L.m

theorem addr_net (v : Fin (3+L.n)) :
    net L.gadget.tail L.gadget.head z v =
      net (L.addr ∘ tail) (L.addr ∘ head) (L.expand z) v := by
  unfold net
  erw [← (arcId L.p L.m).sum_comp]
  simp [gadget,expand,inc]

theorem private_net (b : Bool) (r : Fin L.p) (a : Fin L.m) :
    net L.gadget.tail L.gadget.head z ((cellId L.p L.m (r,a,b)).natAdd 3) =
      net tail head (L.expand z) (.inr (b,r.val,a.val)) := by
  rw [addr_net]
  exact sum_congr rfl fun e _ ↦ by
    simp only [inc,unit,Function.comp_apply,L.private_eq (endpoints e).1,
      L.private_eq (endpoints e).2.1]

theorem allowed :
    L.gadget.Allowed z ↔ (∀ e, Bit (L.expand z e)) ∧
      ∀ b r a, net tail head (L.expand z) (.inr (b,r,a)) = 0 := by
  constructor
  · rintro ⟨hx,eq⟩
    refine ⟨fun _ ↦ hx _,fun b r a ↦ ?_⟩
    by_cases valid : r < L.p ∧ a < L.m
    · exact (L.private_net z b ⟨r,valid.1⟩ ⟨a,valid.2⟩).symm.trans (eq _)
    have zero (i j k) (hr : r ≤ i) (ha : a ≤ j) : line (L.expand z) i j k = 0 :=
      outside _ _ _ _ (by omega)
    cases b
    · rw [net_input,zero _ _ _ le_rfl le_rfl,zero _ _ _ (by omega) le_rfl,
        zero _ _ _ le_rfl le_rfl]
      simp
    rw [net_output,zero _ _ _ le_rfl le_rfl,zero _ _ _ le_rfl le_rfl,zero _ _ _ le_rfl (by omega)]
    simp
  rintro ⟨hx,eq⟩
  constructor
  · intro e
    obtain ⟨f,rfl⟩ := (arcId L.p L.m).surjective e
    exact hx f
  intro i
  obtain ⟨⟨r,a,b⟩,rfl⟩ := (cellId L.p L.m).surjective i
  exact (L.private_net z b r a).trans (eq _ _ _)

theorem public_net (i : Fin 3) :
    net L.gadget.tail L.gadget.head z (i.castAdd L.n) = ∑ k ∈ range (L.p+L.m),
      net tail head (L.expand z) (.inl k) * unit (L.block k) i := by
  rw [addr_net]
  simp only [net,sum_mul]
  rw [sum_comm (s := range (L.p+L.m))]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [inc,Function.comp_apply,L.terminal_unit (endpoints e).1,
    L.terminal_unit (endpoints e).2.1,← sum_sub_distrib,sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem filled {p m : ℕ} {S : Finset ℕ} (h : S ⊆ range (p+m)) (g : ℕ → ℤ) :
    (∑ k ∈ range (p+m), (if k ∈ S then (1:ℤ) else 0) * g k) = ∑ k ∈ S, g k := by
  have eq : (range (p+m)).filter (· ∈ S) = S := by
    ext k
    rw [mem_filter]
    exact ⟨And.right,fun a ↦ ⟨h a,a⟩⟩
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,eq]

theorem key_eq {S : Finset ℕ} (h : Slots L.p L.m S)
    (eq : net tail head (L.expand z) = demand L.p S) : L.gadget.key z = L.key S := by
  funext i
  unfold Gadget.key
  erw [L.public_net,eq]
  change L.key (range L.p) i + _ = _
  have sub : range L.p ⊆ range (L.p+L.m) := range_mono (by omega)
  have full := filled sub (fun k ↦ unit (L.block k) i)
  simp only [mem_range] at full
  simp only [key_sum,demand,sub_mul,sum_sub_distrib,full,filled h.1]
  ring

theorem price_eq :
    L.gadget.price z = L.val (range L.p) + value L.val (L.expand z) := by
  unfold Gadget.price
  erw [← (arcId L.p L.m).sum_comp]
  simp [gadget,value,expand]

end GroupOptimization.GeneralDeltaIP.FlowScalar.Layout
