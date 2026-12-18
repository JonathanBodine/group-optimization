module

public import GroupOptimization.FirstAppendices.Enumeration

/-!
# Ring families, rewards and enumeration

The paper uses the sublattice and least-element formulations. The set calculations
use the corresponding inequalities and closure under binary unions and intersections.
-/

@[expose] public section

namespace GroupOptimization.Positive

variable {V G : Type*} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℝ}

/-- Section 1. A sublattice of finite sets is closed under union and intersection. -/
theorem RingFamily.closed (h : RingFamily L) : UnionInterClosed L :=
  ⟨fun _ _ hx hy ↦ h.1 hx hy, fun _ _ hx hy ↦ h.2 hx hy⟩

/-- Theorem 1.2. Write the inequality for −F as the supermodular inequality for F. -/
theorem Supermodular.reward (h : Supermodular L F) : RewardSupermodular L F :=
  fun X Y hx hy ↦ by simpa only [Pi.neg_apply, ← neg_add, neg_le_neg_iff] using h hx hy

variable [AddCommGroup G] {b : ℕ}

/-- Proposition 4.1. Apply the sublattice bound to a family given by binary closure. -/
theorem TransversalBound.reward (h : TransversalBound V G b) : RewardBound V G b :=
  fun L F g hL he hs ↦ h L F g ⟨fun _ hx _ hy ↦ hL.union hx hy, fun _ hx _ hy ↦ hL.inter hx hy⟩ he
    (fun X Y hx hy ↦ by simpa only [Pi.neg_apply, ← neg_add, neg_le_neg_iff] using hs hx hy)

end GroupOptimization.Positive

namespace GroupOptimization.CongruencySubmodular

open GroupSFM

/-- Propositions A.1 and A.2. A unique optimum missed by every pair of requirements
with at most five exclusions witnesses the failure of Enum(5). -/
theorem enumerationFailure {V : Type} [DecidableEq V] [Fintype V] {L : Finset (Finset V)}
    {f : Finset V → ℤ} {S : Finset V} {r : ℕ}
    (opt : UniqueCongruent L f S r 6) (miss : Misses L f S 5) : EnumerationFailsModSix L f r := by
  refine ⟨⟨S, opt.1, opt.2.1⟩, ?_⟩
  rintro X ⟨P, Q, _, _, hQ, hX⟩ hx
  refine ⟨S, opt.1, opt.2.1, opt.2.2 X (mem_pin.mp hX.1.1).1 hx ?_⟩
  rintro rfl
  exact miss.1 P Q hQ ⟨hX.1.1, fun _ h ↦ hX.1.2 h⟩

end GroupOptimization.CongruencySubmodular
