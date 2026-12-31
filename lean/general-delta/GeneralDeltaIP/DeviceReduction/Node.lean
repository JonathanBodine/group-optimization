import GeneralDeltaChallenges.Devices
import GeneralDeltaIP.TreeGates.Results
import GeneralDeltaIP.PortTree.Join

/-! # Ownership of real and auxiliary coordinates at a centre -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n e : ℕ}

structure Node (G : Type) [AddCommGroup G] (D : Arena N n e) (b l : ℕ) where
  L : Layout D b l
  R : Finset (Fin n)
  u : Fin b
  sink : L.Sink R u
  label : (Fin N → ℤ) →+ G

namespace Node

variable {b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e} (P : Node G D b l)

def hub : Hub P.L.S :=
  ⟨P.u, P.L.home, univ, P.L.J, P.L.valid, P.L.own, P.L.aux⟩

def slots : Slots (Fin N ⊕ Fin l) (P.L.S.cols P.u) :=
  ⟨P.hub.slot, P.hub.distinct, P.hub.apart, P.hub.cover⟩

def zone (a : Fin n) : Fin N ⊕ Fin l :=
  Sum.elim P.hub.owner (fun z ↦ .inr (P.hub.link z.1)) (P.L.ρ.symm a)

@[simp] theorem orig_zone (i) : P.zone (D.π i) = P.hub.owner i := by
  simp [zone, P.L.orig]

@[simp] theorem mark_zone (j i) : P.zone (P.L.trace j i) = .inr (P.hub.link j) := by
  simp [zone, Layout.trace]

theorem link_incident (j) : P.L.S.incident P.u (P.hub.link j) := by
  unfold Hub.link
  split
  · assumption
  · exact (P.hub.edge_spec _).1

theorem owner_incident {a j} (h : P.zone a = .inr j) : P.L.S.incident P.u j := by
  obtain ⟨x,rfl⟩ := P.L.ρ.surjective a
  rcases x with i|⟨m,i⟩
  · simp only [zone, Equiv.symm_apply_apply, Sum.elim_inl] at h
    exact (P.hub.own_right.mp h).1
  · change P.zone (P.L.trace m i) = _ at h
    rw [P.mark_zone, Sum.inr.injEq] at h
    rw [← h]
    exact P.link_incident _

theorem zone_side {j} (hj : P.L.S.incident P.u j) (a : Fin n) :
    a ∈ P.L.side (wing P.L.S P.u j) j ↔ P.zone a = .inr j ∧ ∀ i, a ≠ P.L.trace j i := by
  obtain ⟨x,rfl⟩ := P.L.ρ.surjective a
  rcases x with i|⟨m,i⟩
  · simp [zone, Layout.trace]
    rw [P.hub.own_right]
    exact ⟨fun h ↦ ⟨hj,h⟩, And.right⟩
  rw [Layout.right_mem]
  change _ ↔ P.zone (P.L.trace m i) = _ ∧ _
  rw [P.mark_zone, Sum.inr.injEq]
  simp only [Layout.trace, EmbeddingLike.apply_eq_iff_eq, ne_eq, Sum.inr.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨ne,mem⟩
    exact ⟨P.hub.at_wing hj mem (Or.inl rfl), fun _ h ↦ ne h.1⟩
  · rintro ⟨eq,hn⟩
    have ne : m ≠ j := fun h ↦ hn i ⟨h,rfl⟩
    refine ⟨ne,?_⟩
    have off : ¬ P.L.S.incident P.u m := fun h ↦ ne ((P.hub.at_center h).symm.trans eq)
    change ¬ P.L.S.incident P.hub.u m at off
    unfold Hub.link at eq
    rw [dite_eq_right off] at eq
    exact eq ▸ (P.hub.edge_spec (v := P.L.S.tree.parent m) (fun e ↦ off (Or.inl e))).2

def bits (r : Fin N ⊕ Fin l) : Finset (Fin n) :=
  (univ.filter fun i ↦ P.hub.owner i = r).image D.π

def pins (r : Fin N ⊕ Fin l) : Finset (Fin n) :=
  univ.filter fun i ↦ P.zone i = r ∧ i ∉ P.R

def clip (r : Fin N ⊕ Fin l) : (Fin n → ℤ) →+ (Fin N → ℤ) where
  toFun x i := if P.hub.owner i = r then x (D.π i) else 0
  map_add' x y := by ext i; by_cases h : P.hub.owner i = r <;> simp [h]
  map_zero' := by ext; simp

def signal (r : Fin N ⊕ Fin l) (x : Fin n → ℤ) : Transfer :=
  match r with
  | .inl i => ![P.L.sign (D.π i) * P.clip r x i, -(P.L.sign (D.π i) * P.clip r x i), 0]
  | .inr j => if P.L.S.incident P.u j then x ∘ P.L.trace j else 0

def cost : (Fin N → ℤ) →+ ℤ where
  toFun x := D.c ⬝ᵥ x
  map_zero' := dotProduct_zero _
  map_add' x y := dotProduct_add _ x y

def pay (r : Fin N ⊕ Fin l) (x : Fin n → ℤ) : Tag G :=
  (P.label (P.clip r x), cost (D := D) (P.clip r x))

abbrev Legal (r : Fin N ⊕ Fin l) := ArmLift D.E (P.bits r) (P.pins r)

def realize (r : Fin N ⊕ Fin l) (t : Transfer) (a : G) (v : ℤ) : Prop :=
  ∃ x, P.Legal r x ∧ P.signal r x = t ∧ P.pay r x = (a,v)

end Node

end GroupOptimization.GeneralDeltaIP.Packing
