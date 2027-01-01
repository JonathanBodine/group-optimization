import GeneralDeltaIP.Paper6.PackingFlow
import GeneralDeltaIP.WalkGap.Results

/-! # A polynomial menu of edges and simple odd cycles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open WalkLP

variable {n m : ℕ} {G : Stable.Graph (Fin n)} {w : Fin n → ℤ} {Z : Solution (Fin n)}

def slotCount (n : ℕ) := (states n).n * (states n).n
abbrev Slot (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin (slotCount n))

def slots (n : ℕ) : Stable.Numbering (Slot n) :=
  ((vertices n).prod (vertices n)).sum ((vertices n).prod (vertices (slotCount n)))

def blank : Item (Fin n) := ⟨false,∅⟩
def edge (u v : Fin n) : Item (Fin n) := ⟨false,{((u,false),(v,true))}⟩

def circuit (z : Fin n) (f : Node (Fin n) → Node (Fin n) → ℤ) :=
  Item.mk true (extract (vertices n) (Peel.path (vertices n) z f))

def entry (G : Stable.Graph (Fin n)) (Z : Solution (Fin n)) : Slot n → Item (Fin n)
  | .inl (u,v) => if G.adj u v then edge u v else blank
  | .inr (z,j) =>
    let a := Peel.state (vertices n) z (amount Z z) (traffic G univ Z z) j
    if 0 < a.1 then circuit z a.2 else blank

def menu (G : Stable.Graph (Fin n)) (Z : Solution (Fin n)) :=
  fun j ↦ entry G Z ((slots n).e j)

theorem edge_ok (u v) (adj : G.adj u v) : (edge u v).valid G := by
  simp [edge,Item.valid,arc,adj]

theorem traffic_arc (G : Stable.Graph (Fin n)) (Z : Solution (Fin n)) z
    (e) (he : e ∈ Peel.live (traffic G univ Z z)) : arc G univ e.1 e.2 := by
  have h := Peel.mem_live.mp he
  by_contra bad
  simp [traffic,bad] at h

theorem menu_ok (cert : (model G univ w).Cert Z) (j) :
    (menu G Z j).valid G ∨ menu G Z j = blank := by
  unfold menu
  rcases (slots n).e j with ⟨u,v⟩|⟨z,t⟩
  · rw [entry]
    split
    · exact .inl (edge_ok u v ‹_›)
    exact .inr rfl
  rw [entry]
  split
  · next h =>
      have fl := (routed G univ w Z cert).1 z
      obtain ⟨thin,sub⟩ := (Peel.residual thinRoute (vertices n) fl t).2.2.2 h
      exact .inl (extract_ok _ _ G ⟨z,false,thin.1⟩ fun e he ↦
        traffic_arc G Z z e (sub he))
  exact .inr rfl

theorem edge_index (Z : Solution (Fin n)) {u v} (h : G.adj u v) :
    ∃ j, menu G Z j = edge u v :=
  ⟨(slots n).e.symm (.inl (u,v)),by simp [menu,entry,h]⟩

theorem edge_charge (p : Fin n → ℚ) {u v} (h : u ≠ v) :
    charge p (edge u v) = p u + p v := by
  have cast : univ.filter (edge u v).visits = {u,v} := by
    ext
    rw [mem_filter]
    simp [Item.visits,edge,eq_comm]
  rw [charge,← sum_filter,cast]
  simp [h]

def reward (I : Item (Fin n)) : ℚ := if I.cycle then 1 else 0

def Covers (T : Fin m → Item (Fin n)) (p : Fin n → ℚ) :=
  ∀ j, reward (T j) ≤ charge p (T j)

theorem entry_le {p : Fin n → ℚ} (ok : Covers (menu G Z) p) (k) :
    reward (entry G Z k) ≤ charge p (entry G Z k) := by
  simpa [menu] using ok ((slots n).e.symm k)

theorem edge_le {p : Fin n → ℚ} (ok : Covers (menu G Z) p) (simple : ∀ v, ¬ G.adj v v)
    {u v} (h : G.adj u v) : 0 ≤ p u + p v := by
  have ne : u ≠ v := by rintro rfl; exact simple _ h
  have t := entry_le ok (.inl (u,v))
  rw [entry,ite_eq_left h,edge_charge p ne] at t
  exact t

theorem route_le {p : Fin n → ℚ} (ok : Covers (menu G Z) p) (simple : ∀ v, ¬ G.adj v v)
    (cert : (model G univ w).Cert Z) (z) :
    2 * amount Z z ≤ fare p (traffic G univ Z z) := by
  refine fare_bound (vertices n) (slotCount n) ?_ ((routed G univ w Z cert).1 z) ?_ ?_
  · exact (card_le_univ _).trans_eq (by simp [Node,slotCount,states,vertices,
      Stable.Numbering.node,Stable.Numbering.prod,Stable.Numbering.binary,Stable.Numbering.fin])
  · exact fun e he ↦ edge_le ok simple (traffic_arc G Z z e he).2.2.1
  intro j hj
  dsimp only
  intro pos
  simpa [entry,pos,reward,circuit] using entry_le ok (.inr (z,⟨j,hj⟩))

theorem menu_le {p : Fin n → ℚ} (ok : Covers (menu G Z) p) (simple : ∀ v, ¬ G.adj v v)
    (cert : (model G univ w).Cert Z) :
    2 * ∑ z, (amount Z z : ℚ) ≤ Z.q * ∑ x, p x * w x := by
  rw [← fare_total G w cert,mul_sum]
  exact sum_le_sum fun z _ ↦ route_le ok simple cert z

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
