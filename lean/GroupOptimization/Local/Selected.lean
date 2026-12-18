module

public import GroupOptimization.Local.Anchors

/-!
# One selected option for each pattern

For Paper I, Proposition C.3, choose the optimal option at its own
pattern and the free default at every other pattern. Pointwise each
selected penalty is at most the corresponding penalty at the optimum.
The unrestricted degree test therefore applies on both whole families.
No initial pins, reversion list or penalty uncrossing is required.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset GroupOptimization.Positive.Local.Prime
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {d p N : ℕ} {L D : Finset (Finset V)} {M : Menu V G ι d} {J : Finset ι}
variable {f F : Finset V → ℝ} {X S : Finset V} {a : ι → G} {q : ι → ℝ} {r : G}

/-- Recover a feasible choice whenever the selected label test vanishes. -/
theorem Minimum.selected (hs : M.Minimum L J f r S a q) (h : M.Admissible L J)
    (hx : X ∈ L) (hz : M.relative J S a r X = 0) :
    ∃ b t, M.Choices J X b t ∧ M.value J X b = r ∧ ∀ j ∈ J, t j ≤ q j := by
  let t := fun j ↦ if M.Same j X S then q j else 0
  refine ⟨fun j ↦ M.anchored S a j X, t, ?_, ?_, ?_⟩
  · intro j hj
    by_cases he : M.Same j X S
    · have hv := hs.choices j hj
      rw [← (h.depends j hj hx hs.member he).2] at hv
      simpa [anchored,t,he] using hv
    simpa [t,anchored,he] using h.defaults j hj hx
  · rw [relative, sub_add_eq_add_sub] at hz
    exact sub_eq_zero.mp hz
  intro j hj
  unfold t
  split
  · exact le_rfl
  exact h.nonneg _ hj hs.member (hs.choices _ hj)

variable [Fact p.Prime]

theorem Minimum.selected_cover (hs : M.Minimum L J f r S a q) (h : M.Admissible L J)
    (H : Filtration p G N) (hd : 1 ≤ d) (hD : UnionInterClosed D) (h0 : ∅ ∈ D)
    {u : Finset V → Finset V} (hp : Pullback L D (-f) F u) (hF : RewardSupermodular L (-f))
    (hz : u ∅ = S)
    (hc : ∀ X ∈ D, ∀ b t, M.Choices J (u X) b t → M.value J (u X) b = r →
      (∑ j ∈ J, t j) ≤ (∑ j ∈ J, q j) → F X ≤ 0) :
    ∃ A : Finset V, A.card ≤ d * N ∧
      ∀ X ∈ D, 0 < F X → (X ∩ A).Nonempty := by
  have hb := h.relative_degree (S := S) (a := a) (r := r) H hd hD h0 hp
  apply hb.transversal hD h0 (hp.supermodular hF) (by rw [hz, hs.relative_zero])
  intro X hx hpos heq
  obtain ⟨b,t,ht,hr,hcost⟩ := hs.selected h (hp.maps hx) heq
  exact hpos.not_ge (hc X hx b t ht hr (sum_le_sum hcost))

end GroupOptimization.Positive.Local.Menu
