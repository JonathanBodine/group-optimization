import GeneralDeltaIP.FlowScalar.Exchange

/-! # Cell and slot balances of a split grid -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m : ℕ} (x : Arc p m → ℤ)

def line (r a : ℕ) (i : Fin 3) : ℤ :=
  if hr : r < p then if ha : a < m then x (⟨r,hr⟩,⟨a,ha⟩,i) else 0 else 0

@[simp] theorem line_at (r : Fin p) (a : Fin m) (i : Fin 3) :
    line x r a i = x (r,a,i) := by simp [line]

theorem outside (r a : ℕ) (i : Fin 3) (h : p ≤ r ∨ m ≤ a) : line x r a i = 0 := by
  unfold line
  split_ifs <;> omega

private def atNode (u : Node) (f : ℕ → ℕ → Node) (i : Fin 3) :=
  ∑ r : Fin p, ∑ a : Fin m, unit (f r a) u * x (r,a,i)

private theorem off {u : Node} {f : ℕ → ℕ → Node} (i : Fin 3)
    (ne : ∀ r < p, ∀ a < m, f r a ≠ u) : atNode x u f i = 0 :=
  sum_eq_zero fun r _ ↦ sum_eq_zero fun a _ ↦ by simp [unit,ne _ r.isLt _ a.isLt]

private theorem one {u : Node} {f : ℕ → ℕ → Node} (i : Fin 3) (s b : ℕ)
    (eq : ∀ r < p, ∀ a < m, f r a = u ↔ r = s ∧ a = b) :
    atNode x u f i = line x s b i := by
  unfold atNode line
  split_ifs with hs hb
  · rw [sum_eq_single (⟨s,hs⟩ : Fin p),sum_eq_single (⟨b,hb⟩ : Fin m)]
    · simp [unit,eq s hs b hb]
    · exact fun c _ ne ↦ by simp [unit,eq s hs c c.isLt,show c.val ≠ b from
        fun e ↦ ne (Fin.ext e)]
    · simp
    · exact fun t _ ne ↦ sum_eq_zero fun c _ ↦ by simp [unit,eq t t.isLt c c.isLt,
        show t.val ≠ s from fun e ↦ ne (Fin.ext e)]
    simp
  all_goals
    exact sum_eq_zero fun r _ ↦ sum_eq_zero fun a _ ↦ by
      have ne : ¬(r.val = s ∧ a.val = b) := by omega
      simp [unit,eq r r.isLt a a.isLt,ne]

private def atCell (b : Bool) (r a : ℕ) : Node := .inr (b,r,a)
private def down (p r a : ℕ) := south r a p

private theorem split_net (u : Node) :
    net tail head x u =
      atNode x u (atCell false) 0 - atNode x u (west p) 0 +
      (atNode x u (down p) 1 - atNode x u (atCell true) 1) +
      (atNode x u (atCell true) 2 - atNode x u (atCell false) 2) := by
  simp [net,inc,tail,head,atNode,atCell,down,Fintype.sum_prod_type,Fin.sum_univ_three,
    sub_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem net_input (r a : ℕ) :
    net tail head x (.inr (false,r,a)) = line x r a 0 + line x (r+1) a 1 - line x r a 2 := by
  rw [split_net,one x 0 r a,off x 0,one x 1 (r+1) a,off x 1,off x 2,one x 2 r a]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  omega

theorem net_output (r a : ℕ) :
    net tail head x (.inr (true,r,a)) = line x r a 2 - line x r a 1 - line x r (a+1) 0 := by
  rw [split_net,off x 0,one x 0 r (a+1),off x 1,one x 1 r a,one x 2 r a,off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  omega

theorem net_west (k : ℕ) (h : k < p) :
    net tail head x (.inl k) = -line x (p-1-k) 0 0 := by
  rw [split_net,off x 0,one x 0 (p-1-k) 0,off x 1,off x 1,off x 2,off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  all_goals omega

theorem net_south (k : ℕ) :
    net tail head x (.inl (p+k)) = line x 0 k 1 := by
  rw [split_net,off x 0,off x 0,one x 1 0 k,off x 1,off x 2,off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  omega

end GroupOptimization.GeneralDeltaIP.FlowScalar
