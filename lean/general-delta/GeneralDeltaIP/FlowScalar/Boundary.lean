import GeneralDeltaIP.FlowScalar.Integrate

/-! # Reading the selected slots of every balanced binary grid flow -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m : ℕ} {S : Finset ℕ} {x : Arc p m → ℤ} {H : Height}

theorem line_bit (hx : ∀ e, Bit (x e)) (r a i) : Bit (line x r a i) := by
  unfold line
  split_ifs <;> first | exact hx _ | exact ⟨le_rfl,zero_le_one⟩

theorem Integrates.boundary (h : Integrates x H) (hx : ∀ e, Bit (x e))
    (netx : net tail head x = demand p S) : Admissible p m S H := by
  have west (k : ℕ) (g : k ≤ p) : H (p-k) 0 = rim p S k := by
    induction k with
    | zero => simp [h.1 p 0 (.inl le_rfl),rim,rank]
    | succ k ih =>
      have e := congrFun netx (.inl k)
      rw [net_west _ _ g,demand_west _ _ g,(h.2 _ _).1,
        show p-1-k+1 = p-k by omega,ih (by omega),show p-1-k = p-(k+1) by omega] at e
      omega
  refine ⟨h.1,?_,?_,?_⟩
  · intro r a
    rw [← (h.2 _ _).1,← (h.2 _ _).2.1,← (h.2 _ _).2.2]
    exact ⟨line_bit hx _ _ _,line_bit hx _ _ _,line_bit hx _ _ _⟩
  · intro r hr
    rw [← west _ (by omega),show p-(p-r) = r by omega]
  intro a ha
  clear ha
  induction a with
  | zero => simpa using west p le_rfl
  | succ a ih =>
    have e := congrFun netx (.inl (p+a))
    rw [net_south,demand_south,(h.2 _ _).2.1,ih] at e
    rw [← Nat.add_assoc]
    omega

theorem gridFlows : GridFlows := by
  intro p m S x h
  constructor
  · rintro ⟨hx,netx⟩
    obtain ⟨H,g⟩ := integrate (x := x) fun b r a ↦ by rw [netx,demand]
    exact ⟨H,g.boundary hx netx,g.wire_eq⟩
  rintro ⟨H,g,rfl⟩
  refine ⟨?_,(of_wire g).net_eq g h⟩
  rintro ⟨r,a,i⟩
  obtain ⟨u,v,w⟩ := g.2.1 r a
  fin_cases i <;> simp [wire,u,v,w]

theorem read_slots (hx : ∀ e, Bit (x e)) (cons : ∀ b r a, net tail head x (.inr (b,r,a)) = 0) :
    ∃ S, Slots p m S ∧ net tail head x = demand p S := by
  let S := (range (p+m)).filter fun k ↦
    net tail head x (.inl k) + (if k < p then 1 else 0) = 1
  have sub : S ⊆ range (p+m) := filter_subset _ _
  have eq : net tail head x = demand p S := by
    funext u
    rcases u with k | ⟨b,r,a⟩
    · by_cases small : k < p
      · have bit := line_bit hx (p-1-k) 0 0
        simp only [S,demand,mem_filter,mem_range,net_west x k small]
        unfold Bit at bit
        split_ifs <;> omega
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
      have bit := line_bit hx 0 a 1
      simp only [S,demand,mem_filter,mem_range,net_south]
      unfold Bit at bit
      by_cases ha : a < m
      · split_ifs <;> omega
      rw [outside _ _ _ _ (.inr (le_of_not_gt ha))]
      split_ifs <;> omega
    exact cons b r a
  obtain ⟨H,u⟩ := integrate cons
  have endp := (u.boundary hx eq).2.2.2 m le_rfl
  rw [u.1 _ _ (.inr le_rfl),rim,rank,inter_eq_left.mpr sub] at endp
  exact ⟨S,⟨sub,by omega⟩,eq⟩

end GroupOptimization.GeneralDeltaIP.FlowScalar
