module

public import GroupOptimization.Wall.Blocks

/-!
# Prescribing gains in a rectangular return band

Prescribing gains for Theorem 1.3. Only the labels and the generation property
inside the chosen rectangle are used. We may temporarily set the
other labels to zero. All paths and cycles in the conclusion use
the original arcs with their original gains.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess PackingTransversals Sizes
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {w b n h c m : ℕ}
  [AddCommGroup G] [Fintype E] [Fintype G] {K : AddSubgroup G}

omit [Fintype G] [AddCommGroup G] [Fintype E] in
theorem onArcs_agree (D : GainMultidigraph V E G) (f : E → G)
    (s : Finset E) (hf : ∀ e ∈ s, f e = D.gain e) :
    onArcs (PackingTransversals.reweight D f) s = onArcs D s := by
  have hg : (fun e : s ↦ f e.val) = (fun e : s ↦ D.gain e.val) :=
    funext fun e ↦ hf _ e.property
  exact congrArg (fun g ↦ GainMultidigraph.mk
    ⟨(fun e : s ↦ D.src e.val), (fun e : s ↦ D.dst e.val)⟩ g) hg

theorem returns_on [Fintype V] (W : InteriorWall D w)
    (hK : K ≠ ⊤) (hh : K ≠ ⊥ → 2 ≤ h)
    (room : 2 * (Fintype.card (G ⧸ K)-1) + 5 ≤ w)
    (hb : b + returnHeight K h ≤ w)
    (hk : ∀ e ∈ bandArcs W b (returnHeight K h), D.gain e ∈ K)
    (gen : Uniform W b (returnHeight K h) h K) :
    Returns W K b (returnHeight K h) := by
  let n := returnHeight K h
  let f (e : E) := if e ∈ bandArcs W b n then D.gain e else 0
  let R := PackingTransversals.reweight D f
  let W' := changeWall W f
  have hg : ∀ e ∈ wallArcs W', R.gain e ∈ K := by
    intro e _
    change f e ∈ K
    unfold f
    split
    · exact hk e ‹_›
    · exact K.zero_mem
  have he : ∀ e ∈ bandArcs W b n, f e = D.gain e := fun e hm ↦ ite_eq_left hm
  have gen' : Uniform W' b n h K := by
    intro c hc ht
    unfold Window
    rw [change_band,onArcs_agree D f _ (fun _ h' ↦ he _ (band_subset W hc ht h'))]
    exact gen c hc ht
  have hret := local_returns W' K hK hh room hg hb gen'
  unfold Returns Window at hret
  rw [change_band,onArcs_agree D f _ he] at hret
  exact hret

theorem return_size (K : AddSubgroup G) (hm : 2 ≤ m) (hj : Fintype.card G ≤ m) (h : ℕ) :
    returnHeight K h ≤ 2*m^2 + m*h := by
  let k := Fintype.card K
  let l := Fintype.card (G ⧸ K) - 1
  have hl : l ≤ m := (Nat.sub_le ..).trans
    ((Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective K)).trans hj)
  have hk : k ≤ m := (Fintype.card_le_of_injective _ Subtype.val_injective).trans hj
  have hp : 0 < k := Fintype.card_pos
  have h₁ : (k-1)*(l+h+l) ≤ (k-1)*(m+h+m) := Nat.mul_le_mul_left _ (by omega)
  have h₂ := Nat.mul_le_mul_right (m+h+m) hk
  rw [show k = (k-1)+1 by omega,add_mul,one_mul] at h₂
  unfold returnHeight blockHeight
  change (if K = ⊥ then l else l + (k-1)*(l+h+l) + l) ≤ _
  split <;> nlinarith

theorem margin_space (K : AddSubgroup G) (hm : 2 ≤ m) (hj : Fintype.card G ≤ m)
    (hh : 1 ≤ h) : returnHeight K h + 10 ≤ 100 * m^2 * h := by
  have hx : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have h₁ := Nat.mul_le_mul_right h hx
  have h₂ : m^2 ≤ m^2*h := Nat.le_mul_of_pos_right _ hh
  nlinarith [return_size K hm hj h]

theorem candidate_space (K : AddSubgroup G) (hm : 2 ≤ m) (hj : Fintype.card G ≤ m)
    (hh : 1 ≤ h) : (J m+1)*(returnHeight K h+10) ≤ U m * h := by
  apply (Nat.mul_le_mul_left _ (margin_space K hm hj hh)).trans_eq
  unfold U
  ring

end GroupOptimization.Wall
