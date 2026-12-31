import GeneralDeltaIP.FlowFixed.Branch
import GroupOptimization.Minimization.Selection

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Marks

variable {G : Type} [AddCommGroup G] {s g : ℕ} {T : Fin s → Menu G}

structure Bid (T : Fin s → Menu G) where
  yes : Prop
  x : Pick T

def Bid.data (z : Bid T) := output T z.yes z.x

def past (s k : ℕ) := (univ : Finset (Fin s)).filter fun j ↦ j.val < k

theorem next (j : Fin s) : past s (j.val+1) = insert j (past s j.val) := by
  ext k
  simp [past,Fin.ext_iff]
  omega

theorem fresh (j : Fin s) : j ∉ past s j.val := by simp [past]

def price (T : Fin s → Menu G) (k : ℕ) (x : Pick T) := ∑ j ∈ past s k, (T j).c (x j)

def valid (M : Limits T) (k : ℕ) (a : G) (x : Pick T) :=
  (∀ j ∈ past s k, x j ∈ M j) ∧ (∑ j ∈ past s k, (T j).h (x j)) = a

def correct (M : Limits T) (k : ℕ) (U : G → Bid T) :=
  ∀ a, ((U a).yes → valid M k a (U a).x) ∧
    ∀ y, valid M k a y → (U a).yes ∧ price T k (U a).x ≤ price T k y

def branch (M : Limits T) (U : G → Bid T) (j : Fin s) (a : G) (l : Fin (T j).size) :
    Bid T :=
  let z := U (a - (T j).h l)
  ⟨l ∈ M j ∧ z.yes,Function.update z.x j l⟩

def beats (k : ℕ) (x y : Bid T) :=
  y.yes → x.yes ∧ price T k x.x ≤ price T k y.x

omit [AddCommGroup G] in
theorem winner {n : ℕ} (k : ℕ) (v : Fin n → Bid T) (pos : 0 < n) :
    ∃ j, ∀ l, beats k (v j) (v l) := by
  by_cases h : (univ.filter fun j ↦ (v j).yes).Nonempty
  · obtain ⟨j,hj,best⟩ := exists_min_image _ (fun j ↦ price T k (v j).x) h
    exact ⟨j,fun l hl ↦ ⟨(mem_filter.mp hj).2,best _ (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩⟩
  exact ⟨⟨0,pos⟩,fun l hl ↦ False.elim (h ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩)⟩

variable (M : Limits T) (ne : ∀ j, 0 < (T j).size)

def advance (U : G → Bid T) (j : Fin s) (a : G) :=
  let v := branch M U j a
  v (pick (winner (j.val+1) v (ne j)))

omit [AddCommGroup G] in
theorem price_step (j : Fin s) (y : Pick T) :
    price T (j.val+1) y = (T j).c (y j) + price T j.val y := by
  rw [price,next,sum_insert (fresh _),price]

theorem valid_step (j : Fin s) (a : G) (y : Pick T) :
    valid M (j.val+1) a y ↔ y j ∈ M j ∧ valid M j.val (a - (T j).h (y j)) y := by
  unfold valid
  rw [next,sum_insert (fresh _),forall_mem_insert,and_assoc,eq_sub_iff_add_eq,add_comm]

theorem old (j : Fin s) (x : Pick T) (l : Fin (T j).size) (a : G) :
    (valid M j.val a (Function.update x j l) ↔ valid M j.val a x) ∧
    price T j.val (Function.update x j l) = price T j.val x := by
  have eq (i) (hi : i ∈ past s j.val) : Function.update x j l i = x i :=
    Function.update_of_ne (show i ≠ j by rintro rfl; exact fresh _ hi) _ _
  refine ⟨and_congr (forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [eq i hi]) ?_,
    sum_congr rfl fun i hi ↦ by rw [eq i hi]⟩
  exact iff_of_eq (congrArg (· = a) (sum_congr rfl fun i hi ↦ congrArg (T i).h (eq i hi)))

theorem advance_ok {U : G → Bid T} (j : Fin s) (ok : correct M j.val U) :
    correct M (j.val+1) (advance M ne U j) := by
  intro a
  let v := branch M U j a
  let idx := pick (winner (j.val+1) v (ne j))
  change ((v idx).yes → valid M (j.val+1) a (v idx).x) ∧ _
  constructor
  · intro yes
    rw [valid_step]
    simp only [v,branch,Function.update_self]
    exact ⟨yes.1,(old M _ _ _ _).1.mpr ((ok _).1 yes.2)⟩
  intro y hy
  obtain ⟨allowed,before⟩ := (valid_step M _ _ _).mp hy
  obtain ⟨yes,le⟩ := (ok _).2 _ before
  obtain ⟨win,best⟩ := pick_spec (winner (j.val+1) v (ne j)) (y j) ⟨allowed,yes⟩
  refine ⟨win,best.trans ?_⟩
  rw [price_step,price_step]
  simp only [v,branch,Function.update_self]
  rw [(old M _ _ _ a).2]
  exact add_le_add_right le _

def scan : ℕ → G → Bid T
  | 0 => fun a ↦ ⟨0 = a, fun j ↦ ⟨0,ne j⟩⟩
  | k+1 => if h : k < s then advance M ne (scan k) ⟨k,h⟩ else scan k

theorem scan_ok {k : ℕ} (le : k ≤ s) : correct M k (scan M ne k) := by
  induction k with
  | zero => simp [correct,scan,valid,past,price]
  | succ k ih =>
    rw [scan,dite_eq_left (show k < s from le)]
    exact advance_ok M ne ⟨k,le⟩ (ih (by omega))

theorem result (target : G) :
    markAnswer T M target (scan M ne s target).yes (scan M ne s target).x := by
  have full : past s s = univ := by ext i; simp [past]
  simpa [valid,markAnswer,price,mark,cost,full] using scan_ok M ne le_rfl target

end Marks

end GroupOptimization.GeneralDeltaIP.Flow.Tables
