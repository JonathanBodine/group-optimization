import GeneralDeltaIP.Paper6.ArityPass

/-! # Clique anchors and their endpoint readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

abbrev Node (m : ℕ) := Fin (m+1)
abbrev Edge (m : ℕ) := {p : Node m × Node m // p.1 < p.2}

variable {E : Type} {U : Space E} {K D : Set E} {m : ℕ}

namespace Edge

def src (e : Edge m) := e.val.1
def dst (e : Edge m) := e.val.2

theorem lt (e : Edge m) : src e < dst e := e.property

theorem ext {i j : Edge m} (eq : src i = src j) (eq' : dst i = dst j) : i = j :=
  Subtype.ext (Prod.ext eq eq')

theorem many (n : 3 ≤ m) : 6 ≤ Nat.card (Edge m) := by
  let f := Fin.castLE (Nat.succ_le_succ n)
  let h : Edge 3 → Edge m := fun i ↦ ⟨(f (src i),f (dst i)),by
    exact show (f (src i)).val < (f (dst i)).val from i.property⟩
  have inj : Function.Injective h := by
    intro i j eq
    exact ext (Fin.ext (congrArg (fun e : Edge m ↦ (src e).val) eq))
      (Fin.ext (congrArg (fun e : Edge m ↦ (dst e).val) eq))
  exact (show 6 ≤ Nat.card (Edge 3) by rw [Nat.card_eq_fintype_card]; decide).trans
    (Nat.card_le_card_of_injective h inj)

def voltage (a : Node m → F) (e : Edge m) := a (src e) - a (dst e)

theorem sep {a b : Node m → F} {e f : Edge m}
    (ha : voltage a e ≠ 0) (hb : voltage b f ≠ 0) :
    ∃ d : Edge m, voltage a d ≠ 0 ∧ voltage b d ≠ 0 := by
  have i : a (src e) ≠ a (dst e) := sub_ne_zero.mp ha
  have j : b (src f) ≠ b (dst f) := sub_ne_zero.mp hb
  have find : ∃ x y, a x ≠ a y ∧ b x ≠ b y := by
    by_cases hit : b (src e) ≠ b (dst e)
    · exact ⟨_,_,i,hit⟩
    have same := not_not.mp hit
    obtain ⟨z,ne⟩ : ∃ z, b (src e) ≠ b z := by
      by_cases eq : b (src e) = b (src f)
      · exact ⟨dst f,eq.trans_ne j⟩
      exact ⟨src f,eq⟩
    by_cases h : a (src e) = a z
    · exact ⟨dst e,z,Ne.symm (h.symm.trans_ne i),same.symm.trans_ne ne⟩
    exact ⟨_,_,h,ne⟩
  obtain ⟨x,y,ax,bx⟩ := find
  rcases lt_or_gt_of_ne (show x ≠ y from fun eq ↦ ax (congrArg a eq)) with lt|gt
  · exact ⟨⟨(x,y),lt⟩,sub_ne_zero.mpr ax,sub_ne_zero.mpr bx⟩
  exact ⟨⟨(y,x),gt⟩,sub_ne_zero.mpr ax.symm,sub_ne_zero.mpr bx.symm⟩

theorem simple {e f : Edge m} (same : ∀ a, voltage a e = voltage a f) : e = f := by
  have seen {i j : Edge m} (eq : ∀ a, voltage a i = voltage a j) :
      src i = src j ∨ src i = dst j := by
    by_contra! ne
    have test := eq (Pi.single (src i) 1)
    simp [voltage,Pi.single_eq_of_ne (lt i).ne',Pi.single_eq_of_ne ne.1.symm,
      Pi.single_eq_of_ne ne.2.symm] at test
  obtain a|a := seen same
  · apply ext a
    by_contra ne
    have eq := same (Pi.single (dst e) 1)
    simp [voltage,← a,Pi.single_eq_of_ne (lt e).ne,Pi.single_eq_of_ne (Ne.symm ne)] at eq
  exfalso
  obtain b|b := seen (fun a ↦ (same a).symm)
  · exact (lt f).ne (b.trans a)
  exact (lt e).not_ge (show dst e ≤ src e by rw [a,← b]; exact (lt f).le)

end Edge

structure Complete (U : Space E) (m : ℕ) (t : Edge m → E) : Prop where
  large : 3 ≤ m
  inj : Injective t
  view : ∀ x ∈ U, ∃ a : Node m → F, ∀ e, x (t e) = Edge.voltage a e
  all : ∀ a : Node m → F, ∃ x ∈ U, ∀ e, x (t e) = Edge.voltage a e

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
