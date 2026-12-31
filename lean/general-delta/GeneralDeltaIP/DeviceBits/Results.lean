import GeneralDeltaIP.DeviceReduction.Node
import GeneralDeltaIP.BitArm.Results

/-!
# Realizing an original coordinate as a bit arm

Only label `i` can be owned by the corresponding original port. Its
clipped vector is therefore a single binary entry. Activate the arm
exactly when some legal lift selects this entry. Zero always has a lift.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l) (i : Fin N)

private theorem clip_single (x : Fin n → ℤ) :
    P.clip (.inl i) x = Pi.single i (P.clip (.inl i) x i) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp
  have off : P.hub.owner j ≠ .inl i := fun h ↦ eq (P.hub.own_left.mp h).1
  simp [clip, off, eq]

private theorem clip_bit {x : Fin n → ℤ} (hx : P.Legal (.inl i) x) :
    P.clip (.inl i) x i = 0 ∨ P.clip (.inl i) x i = 1 := by
  by_cases own : P.hub.owner i = .inl i
  · have mem : D.π i ∈ P.bits (.inl i) :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, own⟩)
    simpa [clip, own] using hx.bits _ mem
  · simp [clip, own]

theorem original : ∃ A : Arm G, A.Quiet ∧
    ∀ t a v, A.Attains t a v ↔ P.realize (.inl i) t a v := by
  let put : ℤ →+ (Fin N → ℤ) :=
    { toFun := fun x : ℤ ↦ (Pi.single i x : Fin N → ℤ)
      map_zero' := by simp
      map_add' := by intros; rw [Pi.single_add] }
  let live := ∃ x, P.Legal (.inl i) x ∧ P.clip (.inl i) x i = 1
  obtain ⟨A, quiet, spec⟩ := bitArm _ (P.L.unit (D.π i)) (P.label.comp put)
    ((cost (D := D)).comp put) live
  refine ⟨A, quiet, ?_⟩
  intro t a v
  rw [spec]
  constructor
  · rintro ⟨r, bits, enabled, rfl, rfl, rfl⟩
    have lift : ∃ x, P.Legal (.inl i) x ∧ P.clip (.inl i) x i = r := by
      rcases bits with rfl | rfl
      · exact ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, by simp⟩
      · exact enabled one_ne_zero
    obtain ⟨x, hx, eq⟩ := lift
    refine ⟨x, hx, ?_, ?_⟩
    · rw [signal, eq]
    · rw [pay, P.clip_single i x, eq]
      rfl
  · rintro ⟨x, hx, rfl, payEq⟩
    have bits := P.clip_bit i hx
    rw [pay, P.clip_single i x] at payEq
    exact ⟨_, bits, fun nz ↦ ⟨x, hx, bits.resolve_left nz⟩, rfl,
      (congrArg Prod.fst payEq).symm, (congrArg Prod.snd payEq).symm⟩

end GroupOptimization.GeneralDeltaIP.Packing.Node
