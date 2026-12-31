import GeneralDeltaIP.FlowScalar.Net
import GeneralDeltaIP.FlowScalar.Rank

/-! # Integrating a balanced flow to a corner height function -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m : ℕ} {S : Finset ℕ} {x : Arc p m → ℤ} {H : Height}

def Integrates (x : Arc p m → ℤ) (H : Height) : Prop :=
  (∀ r a, p ≤ r ∨ m ≤ a → H r a = 0) ∧
  ∀ r a, line x r a 0 = H r a - H (r+1) a ∧ line x r a 1 = H r a - H r (a+1) ∧
    line x r a 2 = H r a - H (r+1) (a+1)

theorem integrate (cons : ∀ b r a, net tail head x (.inr (b,r,a)) = 0) :
    ∃ H, Integrates x H := by
  let U := fun r a ↦ ∑ i ∈ range r, line x i a 0
  let H := fun r a ↦ U p a - U r a
  have west (r a) : line x r a 0 = H r a - H (r+1) a := by simp [H,U,sum_range_succ]
  have bound (r a) (g : p ≤ r ∨ m ≤ a) : H r a = 0 := by
    rcases g with g | g
    · induction r, g using Nat.le_induction with
      | base => simp [H]
      | succ r hr ih =>
        have e := west r a
        rw [outside _ _ _ _ (.inl hr),ih] at e
        omega
    simp [H,U,outside x _ _ _ (.inr g)]
  have south (r a) : line x r a 1 = H r a - H r (a+1) := by
    let G := fun r ↦ H r a - H r (a+1) - line x r a 1
    have same (r) : G r = G 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [← ih]
        have i := cons false r a
        have o := cons true r a
        rw [net_input,west] at i
        rw [net_output,west] at o
        unfold G
        omega
    have g := (same r).trans (same p).symm
    unfold G at g
    rw [outside _ _ _ _ (.inl (le_refl p)),bound _ _ (.inl (le_refl p)),
      bound _ _ (.inl (le_refl p))] at g
    omega
  refine ⟨H,bound,fun r a ↦ ⟨west r a,south r a,?_⟩⟩
  have i := cons false r a
  rw [net_input,west,south] at i
  omega

theorem Integrates.wire_eq (h : Integrates x H) : wire H = x := by
  funext e
  rcases e with ⟨r,a,i⟩
  obtain ⟨g,b,c⟩ := h.2 r a
  simp only [line_at] at g b c
  fin_cases i <;> simp [wire,g,b,c]

theorem of_wire (h : Admissible p m S H) : Integrates (wire H : Arc p m → ℤ) H := by
  refine ⟨h.1,fun r a ↦ ?_⟩
  by_cases u : p ≤ r ∨ m ≤ a
  · simp [outside _ r a _ u,h.1 r a u,h.1 (r+1) a (by omega),h.1 r (a+1) (by omega),
      h.1 (r+1) (a+1) (by omega)]
  simp [line,wire,show r < p by omega,show a < m by omega]

theorem demand_west (S : Finset ℕ) (k : ℕ) (h : k < p) :
    demand p S (.inl k) = rim p S k - rim p S (k+1) := by
  simp only [demand,rim,rank_step]
  split_ifs <;> omega

theorem demand_south (p : ℕ) (S : Finset ℕ) (a : ℕ) :
    demand p S (.inl (p+a)) = rim p S (p+a) - rim p S (p+a+1) := by
  simp only [demand,rim,rank_step]
  split_ifs <;> omega

theorem Integrates.net_eq (h : Integrates x H) (g : Admissible p m S H) (s : Slots p m S) :
    net tail head x = demand p S := by
  funext v
  rcases v with k | ⟨b,r,a⟩
  · by_cases small : k < p
    · rw [net_west _ _ small,demand_west _ _ small,(h.2 _ _).1,
        g.2.2.1 _ (by omega),g.2.2.1 _ (by omega),
        show p - (p-1-k) = k+1 by omega,show p - (p-1-k+1) = k by omega]
      ring
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [net_south]
    by_cases u : a < m
    · rw [(h.2 _ _).2.1,g.2.2.2 _ u.le,g.2.2.2 _ u,demand_south,Nat.add_assoc]
    have ne : p+a ∉ S := fun i ↦ by have := mem_range.mp (s.1 i); omega
    simp [demand,ne,outside x 0 a 1 (.inr (by omega))]
  cases b
  · rw [net_input,(h.2 _ _).1,(h.2 _ _).2.1,(h.2 _ _).2.2,demand]
    ring
  rw [net_output,(h.2 _ _).2.2,(h.2 _ _).2.1,(h.2 _ _).1,demand]
  ring

end GroupOptimization.GeneralDeltaIP.FlowScalar
