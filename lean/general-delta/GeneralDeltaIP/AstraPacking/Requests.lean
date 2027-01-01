import GeneralDeltaIP.AstraPacking.Edge
import GeneralDeltaIP.AstraPacking.Books
import GeneralDeltaIP.ArmComposition.Results

/-! # The two coupling rules on the menu of an arm -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}

variable {Q : Transfer → Prop} {c : Transfer →+ G}

theorem compose (quiet : A.Quiet) (zero : priced A 0 c)
    {a b : G} (left : offer A t a) (right : offer A s b) (small : Tiny (t+s)) :
    offer A (t+s) (a+b) := by
  have priv : A.privateGroup ≤ ⊥ := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,hx,tx,rfl⟩
    exact show A.label x = 0 from (zero _ ⟨_,hx,tx,rfl⟩).trans (map_zero _)
  obtain ⟨x,hx,rfl,rfl⟩ := left
  obtain ⟨y,hy,rfl,rfl⟩ := right
  obtain ⟨a,⟨u,hu,tu,pu,_⟩,hz⟩ := Arm.Attains.add_tiny (A := A)
    (v := A.value x) (w := A.value y) ⟨x,hx,rfl,rfl,rfl⟩ ⟨y,hy,rfl,rfl,rfl⟩ quiet small
  exact ⟨_,hu,tu,pu.trans (sub_eq_zero.mp (priv hz)).symm⟩

def page (quiet : A.Quiet) (zeroCost : priced A 0 c)
    (rate : ∀ t, Root t → Q t → ∀ i : ℤ, priced A (i • t) c) : Page G where
  allow t a := Tiny t ∧ offer A t a
  high := {t | t = 0 ∨ Q t}
  price := c
  zero := ⟨by simp [Tiny],zero A⟩
  trivial a ha := (zeroCost a ha.2).trans (map_zero _)
  free := Or.inl rfl
  small _ _ h := h.1
  balanced _ _ h := by
    obtain ⟨x,hx,rfl,_⟩ := h.2
    exact A.balance x hx.ker
  add _ _ _ _ h k tiny := ⟨tiny,compose quiet zeroCost h.2 k.2 tiny⟩
  unique t ht a ha := by
    by_cases z : t = 0
    · subst t; exact zeroCost _ ha.2
    have bal : t 0 + t 1 + t 2 = 0 := by
      obtain ⟨x,hx,tx,_⟩ := ha.2
      rw [← tx]; exact A.balance x hx.ker
    have h := rate t ⟨ha.1,bal,z⟩ (Or.resolve_left ht z) 1
    rw [one_smul] at h
    exact h _ ha.2

theorem realize (quiet : A.Quiet) (zeroCost : priced A 0 c)
    (rate : ∀ t, Root t → Q t → ∀ i : ℤ, priced A (i • t) c)
    (supply : ∀ t, Root t → Q t → A.Can ((m : ℤ) • t)) (room : 2*(J+1) < m)
    (req : (page quiet zeroCost rate).Request J t z) : offer A t z := by
  let P := page quiet zeroCost rate
  obtain ⟨s,b,base,E,inst,U,x,y,size,allowed,high,rfl,rfl⟩ := req
  have ok : ∀ i ∈ U, P.allow (x i) (y i) := allowed
  have hi : ∀ i ∈ U, x i ∈ P.high := high
  clear allowed high
  induction U using Finset.induction_on with
  | empty => simpa using base.2
  | @insert i U fresh ih =>
    rw [sum_insert fresh,sum_insert fresh,add_left_comm,add_left_comm b]
    have sz := card_insert_of_notMem fresh
    have rest := ih (by omega) (fun j hj ↦ ok j (mem_insert_of_mem hj))
      (fun j hj ↦ hi j (mem_insert_of_mem hj))
    have h := ok i (mem_insert_self _ _)
    have free := hi i (mem_insert_self _ _)
    have eq : y i = c (x i) := P.unique _ free _ h
    rw [eq,add_comm (x i),add_comm (c (x i))]
    by_cases zero : x i = 0
    · simpa [zero] using rest
    have root : Root (x i) := ⟨P.small _ _ h,P.balanced _ _ h,zero⟩
    have q : Q (x i) := Or.resolve_left free zero
    apply more root (supply _ root q) (rate _ root q) _ room rest
    intro j
    rw [Pi.add_apply,Finset.sum_apply]
    have bound (l) (hl : l ∈ U) : |x l j| ≤ 1 :=
      P.small _ _ (ok l (mem_insert_of_mem hl)) j
    have le := (abs_sum_le_sum_abs (fun i ↦ x i j) U).trans (sum_le_sum bound)
    have card : |∑ i ∈ U, x i j| ≤ (U.card : ℤ) := by simpa using le
    have unit : |s j| ≤ 1 := base.1 j
    exact (abs_add_le _ _).trans ((add_le_add unit card).trans (by omega))

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
