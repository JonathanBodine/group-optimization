module

public import GroupOptimization.Positive.Transversal
public import GroupOptimization.Minimization.AllLabels

/-!
# Isolation and simultaneous recovery at depth 12(m−1)

Paper I, Section 2. This is the reduction to *ordinary* minimization. Its call count
is exact for the implementation with padding. Implementing each call and accounting
for the arithmetic and register sizes are separate obligations of Appendix D.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V G : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
variable {L : Finset (Finset V)} {g : V → G}

/-- The depth depends only on the order of the label group. -/
def depth (G : Type*) [Fintype G] : ℕ := 12 * (Fintype.card G - 1)

/-- With a vertex listing without repetitions, the count is in the ground set size.
The single list is valid simultaneously for all labels. Every ordinary reply is used
only on the request list, with at most h inclusions and at most h+1 exclusions. -/
theorem enumerate [DecidableEq G] {vs : List V} {f : Finset V → ℚ}
    {call : Ordinary V ℚ} (all : ∀ v, v ∈ vs) (once : vs.Nodup)
    (hL : UnionInterClosed L) (hf : SubmodularOn L f)
    (hc : CorrectCalls vs (depth G) L f call) (g : V → G) :
    let h := depth G
    let n := Fintype.card V
    let xs := candidates vs h call
    (requests vs h).length = (n + 1) ^ (2 * h + 1) ∧
    (∀ a ∈ requests vs h, a.1.card ≤ h ∧ a.2.card ≤ h + 1) ∧
    xs.length ≤ (n + 1) ^ (2 * h) ∧ Covers L f g xs ∧
    ∀ r, OptimalReply (fiber L g r) f (best (matching g r) xs) := by
  have len : vs.length = Fintype.card V := by
    have hu : vs.toFinset = Finset.univ := by ext; simp [all]
    rw [← List.toFinset_card_of_nodup once, hu, Finset.card_univ]
  have cov : Covers L f g (candidates vs (depth G) call) :=
    covers_all (transversalBound V G) all hL hf hc
  refine ⟨?_, fun a ha ↦ requests_card ha, ?_, cov, cov.allLabels⟩
  · rw [requests_length, len]
  · simpa only [len] using candidates_length vs (depth G) call

end GroupOptimization.GroupSFM
