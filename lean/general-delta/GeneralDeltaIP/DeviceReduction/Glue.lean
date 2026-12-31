import GeneralDeltaIP.DeviceReduction.Read
import GeneralDeltaIP.DeviceReduction.Branch

/-! # Joining solutions without changing the selected labels and values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l)

abbrev Inputs (N n l : ℕ) := (Fin N ⊕ Fin l) → Fin n → ℤ

def combine (x : Inputs N n l) (a : Fin n) := x (P.zone a) a

theorem projection (x : Inputs N n l) : P.combine x ∘ D.π = ∑ r, P.clip r (x r) := by
  ext a
  simp [Finset.sum_apply, clip, combine]

theorem binary {x : Inputs N n l} (legal : ∀ r, P.Legal r (x r)) (i) :
    P.combine x (D.π i) = 0 ∨ P.combine x (D.π i) = 1 :=
  (legal _).bits _ (P.idx (P.orig_zone i).symm)

theorem outside {x : Inputs N n l} (legal : ∀ r, P.Legal r (x r)) (a) (ha : a ∉ P.R) :
    P.combine x a = 0 := (legal _).pins a (mem_filter.mpr ⟨mem_univ _, rfl, ha⟩)

theorem together {x : Inputs N n l} (legal : ∀ r, P.Legal r (x r))
    {z : Fin (P.L.S.cols P.u) → ℤ} (ker : Assembly.Kernel (P.L.S.display P.u) z)
    (eq : ∀ r, P.signal r (x r) = P.slots.read z r) :
    D.E *ᵥ P.combine x = 0 := by
  rw [P.L.read]
  refine ⟨?_, fun i hi ↦ ((P.L.read _).mp (legal _).ker).2 _ hi⟩
  change Joint P.L.S univ (P.decode (P.combine x))
  intro v hv
  by_cases h : v = P.u
  · subst v
    refine ⟨z, ker, ?_, ?_⟩
    · intro a i he
      have own := (P.L.own a _).mp (by simp [he] : (P.L.S.pos P.u a).isSome)
      have ha : P.hub.owner a = .inl a := P.hub.own_left.mpr ⟨rfl,own⟩
      have slot : P.slots.slot (.inl a) = .single i := by
        change P.hub.slot (.inl a) = _
        simp [Hub.slot, hub, he]
      have hx := (congrFun (eq (.inl a)) 0).symm
      simpa [Slots.read, slot, Assembly.Slot.trace, signal, clip, ha, combine] using hx
    · intro j hj i
      have slot : P.slots.slot (.inr j) = P.L.S.slot P.u j := rfl
      have hz : P.zone (P.L.trace j i) = .inr j := by
        rw [P.mark_zone, P.hub.at_center hj]
      simpa [Slots.read, slot, signal, hj, combine, hz] using (congrFun (eq (.inr j)) i).symm
  let j := P.hub.edge v h
  have hj : P.L.S.incident P.u j := (P.hub.edge_spec h).1
  have mem : v ∈ wing P.L.S P.u j := (P.hub.edge_spec h).2
  have sub : Joint P.L.S univ (P.decode (x (.inr j))) :=
    ((P.L.read _).mp (legal _).ker).1
  obtain ⟨y,hy,lab,link⟩ := sub v hv
  refine ⟨y,hy,?_,?_⟩
  · intro a i he
    have own := (P.L.own a _).mp (by simp [he] : (P.L.S.pos v a).isSome)
    have ha : P.hub.owner a = .inr j := P.hub.own_right.mpr
      ⟨hj, by change P.L.home a ∈ wing P.L.S P.u j; rwa [own]⟩
    simp [lab a i he, combine, ha]
  · intro m hm i
    have hl : P.hub.link m = j := P.hub.at_wing hj mem hm
    simp [link m hm i, combine, hl]

end GroupOptimization.GeneralDeltaIP.Packing.Node
