import GeneralDeltaIP.DeviceReduction.Node
import GeneralDeltaIP.BitArm.Results

/-!
# A device for an incident side

A signed side can use the entire equation matrix. Only the binary
coordinates owned by the side and its excluded positions are constrained.
A private motion restricts to a feasible global motion of the same value.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l)

theorem idx {i : Fin N} {r} (h : P.hub.owner i = r) : D.π i ∈ P.bits r :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

def arm (j : Fin l) : Arm G where
  n := n
  e := e
  E := D.E
  tu := D.tu
  full := D.full
  F := P.bits (.inr j)
  J := P.pins (.inr j)
  σ := P.L.trace j
  balance := P.L.balanced j
  label := P.label.comp (P.clip (.inr j))
  value := (cost (D := D)).comp (P.clip (.inr j))

theorem branch_quiet {j : Fin l} (hj : P.L.S.incident P.u j) : (P.arm j).Quiet := by
  intro x pos zero
  change Fin n → ℤ at x
  change x ∘ P.L.trace j = 0 at zero
  let U := wing P.L.S P.u j
  let v := P.L.mask U j x
  have proj : v ∘ D.π = P.clip (.inr j) x := by
    ext i
    have mem : D.π i ∈ P.L.side U j ↔ P.hub.owner i = .inr j := by
      rw [P.hub.own_right, P.L.orig, Function.comp_apply, Layout.left_mem]
      exact ⟨fun h ↦ ⟨hj,h⟩, And.right⟩
    simp [v, Layout.mask, clip, mem]
  have work : D.Work (P.R ∩ P.L.side U j) v := by
    refine ⟨P.L.mask_ker U j (fun _ ne ↦ P.hub.cut ne) pos.ker zero, ?_, ?_⟩
    · intro a ha
      by_cases he : a ∈ P.L.side U j
      · have owner := ((P.zone_side hj _).mp he).1
        have pin : a ∈ P.pins (.inr j) :=
          mem_filter.mpr ⟨mem_univ _, owner, fun h ↦ ha (mem_inter.mpr ⟨h, he⟩)⟩
        exact (ite_eq_left he).trans (pos.pins _ pin)
      · exact P.L.mask_on U j x a he
    · intro i
      change 0 ≤ (v ∘ D.π) i
      rw [proj]
      by_cases h : P.hub.owner i = .inr j
      · simpa [clip, h] using (pos.pos _ (P.idx h) : 0 ≤ x (D.π i))
      · simp [clip, h]
  have hv := P.sink j hj v work
  unfold Arena.val at hv
  rw [proj] at hv
  exact hv

theorem idle {j : Fin l} (hj : ¬ P.L.S.incident P.u j) (x : Fin n → ℤ) :
    P.clip (.inr j) x = 0 := by
  ext i
  have hn : P.hub.owner i ≠ .inr j := fun h ↦ hj (P.hub.own_right.mp h).1
  simp [clip, hn]

theorem branch (j : Fin l) : ∃ A : Arm G, A.Quiet ∧
    ∀ t a v, A.Attains t a v ↔ P.realize (.inr j) t a v := by
  by_cases hj : P.L.S.incident P.u j
  · refine ⟨P.arm j, P.branch_quiet hj, ?_⟩
    intro t a v
    unfold realize
    simp [Arm.Attains, arm, Arm.Lift, signal, hj, pay, Legal]
    rfl
  obtain ⟨A, hq, spec⟩ := bitArm (G := G) 1 (by decide) 0 0 False
  refine ⟨A, hq, ?_⟩
  intro t a v
  rw [spec]
  constructor
  · rintro ⟨x, _, hx, rfl, rfl, rfl⟩
    have eq : x = 0 := by_contra hx
    subst x
    refine ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [signal,hj]
    · simp [pay]
  · rintro ⟨x, _, rfl, h⟩
    simp [pay, P.idle hj] at h
    refine ⟨0, Or.inl rfl, fun nz ↦ nz rfl, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [signal,hj]
    · simpa using h.1.symm
    · simpa using h.2.symm

end GroupOptimization.GeneralDeltaIP.Packing.Node
