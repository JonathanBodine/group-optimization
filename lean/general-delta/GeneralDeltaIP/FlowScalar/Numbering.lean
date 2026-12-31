import GeneralDeltaIP.FlowScalar.Plucker
import GeneralDeltaIP.FlowScalar.Mesh

/-! # Numbering arcs and identifying slots of a common block -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset ResiduePatterns FlowPrivate

def gridId (p m k : ℕ) : (Fin p × Fin m × Fin k) ≃ Fin (p * (m*k)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def arcId (p m : ℕ) := gridId p m 3

def cellId (p m : ℕ) : (Fin p × Fin m × Bool) ≃ Fin (p * (m*2)) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm)).trans
    (gridId p m 2)

def Visible (p m : ℕ) : Node → Prop
  | .inl k => k < p+m
  | .inr (_,r,a) => r < p ∧ a < m

theorem endpoints {p m : ℕ} (e : Arc p m) : Visible p m (tail e) ∧ Visible p m (head e) ∧
    tail e ≠ head e ∧ (∃ u, tail e = .inr u ∨ head e = .inr u) := by
  rcases e with ⟨r,a,i⟩
  fin_cases i <;> simp [tail,head,west,south,Visible]
  all_goals split_ifs <;> simp <;> omega

namespace Layout

variable (L : Layout)

abbrev n := L.p * (L.m * 2)
abbrev mArcs := L.p * (L.m * 3)

def addr : Node → Fin (3+L.n)
  | .inl k => (L.block k).castAdd L.n
  | .inr (b,r,a) => if h : r < L.p ∧ a < L.m then
      ((cellId L.p L.m) (⟨r,h.1⟩,⟨a,h.2⟩,b)).natAdd 3 else 0

def gadget : Gadget where
  n := L.n
  m := L.mArcs
  tail i := L.addr (tail ((arcId L.p L.m).symm i))
  head i := L.addr (head ((arcId L.p L.m).symm i))
  cost i := prices L.p L.m L.val ((arcId L.p L.m).symm i)
  base := L.key (range L.p)
  offset := L.val (range L.p)

theorem addr_at (b : Bool) (r : Fin L.p) (a : Fin L.m) :
    L.addr (.inr (b,r.val,a.val)) = (cellId L.p L.m (r,a,b)).natAdd 3 := by
  simp [addr]

theorem private_eq {u : Node} (hu : Visible L.p L.m u)
    (b : Bool) (r : Fin L.p) (a : Fin L.m) :
    L.addr u = (cellId L.p L.m (r,a,b)).natAdd 3 ↔ u = .inr (b,r.val,a.val) := by
  rcases u with k | ⟨c,t,d⟩
  · simp [addr,Fin.ext_iff]; omega
  change t < L.p ∧ d < L.m at hu
  rw [addr,dite_eq_left hu]
  simp [Fin.ext_iff]
  rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  simp [Fin.ext_iff,and_comm,and_left_comm]

theorem loopless (i) : L.gadget.tail i ≠ L.gadget.head i := by
  let e := (arcId L.p L.m).symm i
  change L.addr (tail e) ≠ L.addr (head e)
  obtain ⟨ht,hh,ne,⟨⟨b,r,a⟩,g|g⟩⟩ := endpoints e
  · rw [g] at ht ne ⊢
    change r < L.p ∧ a < L.m at ht
    rw [L.addr_at b ⟨r,ht.1⟩ ⟨a,ht.2⟩]
    exact fun h ↦ ne ((L.private_eq hh _ _ _).mp h.symm).symm
  rw [g] at hh ne ⊢
  change r < L.p ∧ a < L.m at hh
  rw [L.addr_at b ⟨r,hh.1⟩ ⟨a,hh.2⟩]
  exact fun h ↦ ne ((L.private_eq ht _ _ _).mp h)

theorem terminal_unit {u : Node} (hu : Visible L.p L.m u) (i : Fin 3) :
    unit (L.addr u) (i.castAdd L.n) =
      ∑ k ∈ range (L.p+L.m), unit u (.inl k) * unit (L.block k) i := by
  rcases u with k | ⟨b,r,a⟩
  · change k < L.p + L.m at hu
    rw [sum_eq_single_of_mem k (mem_range.mpr hu)]
    · simp [unit,addr]
    exact fun a _ ne ↦ by simp [unit,ne.symm]
  change r < L.p ∧ a < L.m at hu
  rw [addr,dite_eq_left hu]
  simp [unit,Fin.ext_iff]
  omega

end Layout
end GroupOptimization.GeneralDeltaIP.FlowScalar
