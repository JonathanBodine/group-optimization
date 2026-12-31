import GeneralDeltaChallenges.FlowOrder

/-! # Directed distance and bounded Boolean combinations of balls -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Space (n : ℕ) where
  dist : Fin n → Fin n → ℚ
  self : ∀ x, dist x x = 0
  nn : ∀ x y, 0 ≤ dist x y
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}

def near (d : Space n) (x : Fin n) :=
  univ.filter fun y ↦ d.dist x y ≤ 1/4 ∧ d.dist y x ≤ 1/4

def ball (d : Space n) (b : Bool) (x : Fin n) (r : ℚ) :=
  univ.filter fun y ↦ (if b then d.dist x y else d.dist y x) ≤ r

def below (x : Fin n) := univ.filter fun y ↦ y < x

inductive Form (d : Space n) : ℕ → Finset (Fin n) → Prop where
  | empty : Form d 0 ∅
  | full : Form d 0 univ
  | low (x) : Form d 0 (below x)
  | disk (b x r) : Form d 0 (ball d b x r)
  | union  {k : ℕ} {A B : Finset (Fin n)} : Form d k A → Form d k B → Form d (k+1) (A ∪ B)
  | inter  {k : ℕ} {A B : Finset (Fin n)} : Form d k A → Form d k B → Form d (k+1) (A ∩ B)
  | diff  {k : ℕ} {A B : Finset (Fin n)} : Form d k A → Form d k B → Form d (k+1) (A \ B)

theorem Form.up (h : Form d k A) (le : k ≤ l := by omega) : Form d l A := by
  induction le with
  | refl => exact h
  | step _ ih => simpa using ih.union ih

theorem Form.all : Form d k univ := Form.full.up (Nat.zero_le _)
theorem Form.none : Form d k ∅ := Form.empty.up (Nat.zero_le _)

theorem Form.join {I : Type} (s : Finset I) (a : I → Finset (Fin n))
    (h : ∀ i ∈ s, Form d k (a i)) : Form d (k+s.card) (s.biUnion a) := by
  induction s using Finset.induction_on with
  | empty => simp [Form.none]
  | @insert i s hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,← Nat.add_assoc]
    exact ((h i (by simp)).up (Nat.le_add_right ..)).union
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

def meet {I : Type} (s : Finset I) (a : I → Finset (Fin n)) :=
  univ.filter fun v ↦ ∀ i ∈ s, v ∈ a i

@[simp] theorem mem_meet {I : Type} {s : Finset I} {a : I → Finset (Fin n)} {v} :
    v ∈ meet s a ↔ ∀ i ∈ s, v ∈ a i := by simp [meet]

theorem Form.meetAll {I : Type} (s : Finset I) (a : I → Finset (Fin n))
    (h : ∀ i ∈ s, Form d k (a i)) : Form d (k+s.card) (meet s a) := by
  induction s using Finset.induction_on with
  | empty => simpa [meet] using (Form.all : Form d k univ)
  | @insert i s hi ih =>
    have eq : meet (insert i s) a = a i ∩ meet s a := by ext; simp
    rw [eq,card_insert_of_notMem hi,← Nat.add_assoc]
    exact ((h i (by simp)).up (Nat.le_add_right ..)).inter
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem near_form (u : Fin n) : Form d 1 (near d u) := by
  have eq : near d u = ball d true u (1/4) ∩ ball d false u (1/4) := by
    ext; simp [near,ball]
  rw [eq]
  exact (Form.disk ..).inter (Form.disk ..)

end GroupOptimization.GeneralDeltaIP.Flow.Orders
