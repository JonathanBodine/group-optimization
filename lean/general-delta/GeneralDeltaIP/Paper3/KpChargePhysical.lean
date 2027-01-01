import GeneralDeltaIP.Paper3.KpChargeRows

/-!
# Theorem 3.14, step 3. Physical clique prices with simultaneous large charge
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


theorem physical (j z q : ℕ) : ∃ a : ℕ,
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I] {n : ℕ}
      (W X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin j)) (R Y : Set M) (P : Set E) (e : Edge n → E)
      (π : M → M) (r : Fin n → M) (L : Fin n → Set (M ⊕ E)) (w : I → Bits E),
    Y.ncard ≤ z → Ready W X t f g R Y P e π r L → a ≤ n → Fintype.card I ≤ 2^q →
    (∀ i, ¬Routing.Low (stars (sees X t f R)) L (Sum.inl '' locations X t f R (w i)) a) →
    ∃ (m : ℕ) (J : Set E) (B : Relations.Rel E (Fin m)) (e' : Arc (Fin m) → E)
      (A : Bits E →ₗ[ZMod 2] Bits (Fin m)),
    2*q+5 ≤ m ∧ Potentials (center W J) B e' ∧
    finrank (ZMod 2) ↥(B ⊓ LinearMap.ker (marks E (Fin m))) ≤ 1+z+j ∧
    (∀ v : Bits (Fin m), ∃ x ∈ B, marks E _ x = v ∧
      ∀ h, h ⬝ᵥ phys E _ x = A h ⬝ᵥ v) ∧
    (∀ e, wt (A (Pi.single e 1)) ≤ 4) ∧ ∀ i, 4*q < wt (A (w i)) := by
  obtain ⟨N,route⟩ := partition_bound q
  let a := 4 * (2^q * (N+1)) + N + 1
  refine ⟨a,?_⟩
  intro E M I _ _ _ n W X t f g R Y P e π r L w few model size count high
  have cap := Nat.mul_le_mul_right (N+1) count
  have room : 4 * (Fintype.card I * (N+1)) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    unfold a at size
    omega
  obtain ⟨c,hard⟩ := simultaneous model.visible model.full w room
    (fun i low ↦ high i (Toggle.low_up (by unfold a; omega) low))
  let T := sees X t f R
  have large : N ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    unfold a at size
    omega
  obtain ⟨m,many,D,d,part,wide⟩ := route (stars T) (body T R) L (fun i ↦ response c (w i))
    model.full large model.robust (leaves fun _ ↦ Set.inter_subset_right) model.kept
    count (fun _ ↦ lives _ _) hard
  let s := fun i ↦ Classical.choice (make_legs model.visible part (by omega) c i)
  obtain ⟨e',lab⟩ := labels s part
  let i : Fin n := ⟨0,by unfold a at size; omega⟩
  have bound := kernel_rank model.visible model.duality part lab (model.reps i)
  exact ⟨m,pins s,rows W (pins s) e',e',output c d,many,potentials model.duality part lab,
    bound.trans (by omega),realize model.visible model.duality part lab,
    fun a ↦ (collapse_wt d _).trans (column model.visible c a),wide⟩

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
