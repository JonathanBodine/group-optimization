import GeneralDeltaChallenges.BagPacking
import GeneralDeltaIP.SignedModel.Results

/-! # Separating a subtree by its incoming trace

Keep the originals owned below the chosen node and the traces whose
parent lies below it. At either end of every internal edge this keeps
the same trace. The only edge where the two rules can disagree is the
incoming edge, whose trace is assumed to vanish.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset Assembly GroupConstrainedIP Gain

variable {N h b k n e : ℕ} {S : SignedTree N b k} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {ρ : Coordinates N k ≃ Fin n}
  {J : Finset (Coordinates N k)} {home : Fin N → Fin b}

/-- Select the three positions of the incoming trace, or none at the root. -/
private theorem boundary (S : SignedTree N b k) (ρ : Coordinates N k ≃ Fin n) (u : Fin b) :
    ∃ Z : Finset (Fin n), Z.card ≤ 3 ∧
      ∀ j, S.tree.child j = u → ∀ i, ρ (.inr (j, i)) ∈ Z := by
  by_cases root : u = S.tree.root
  · exact ⟨∅, by simp, fun j hj ↦ (S.tree.not_root j (hj.trans root)).elim⟩
  obtain ⟨j, rfl⟩ := S.tree.incoming root
  refine ⟨univ.image (fun i : Fin 3 ↦ ρ (.inr (j, i))), ?_, ?_⟩
  · exact card_image_le.trans (by simp)
  intro l hl i
  rw [S.tree.injective hl]
  exact mem_image_of_mem _ (mem_univ i)

/-- Restrict a joint solution using its local witnesses inside the
subtree and witnesses for the all-zero solution outside it. -/
private theorem restrict_joint (own : Owns S home) (u : Fin b)
    {x : Coordinates N k → ℝ} (hx : Joint S univ x) (zero : Joint S univ (0 : Coordinates N k → ℝ))
    (cut : ∀ j, S.tree.child j = u → ∀ i, x (.inr (j, i)) = 0) :
    ∃ z : Coordinates N k → ℝ, Joint S univ z ∧
      z ∘ Sum.inl = fun a ↦ if a ∈ below S home u then x (.inl a) else 0 := by
  let z : Coordinates N k → ℝ := Sum.elim
    (fun a ↦ if a ∈ below S home u then x (.inl a) else 0)
    (fun p ↦ if S.tree.parent p.1 ∈ S.tree.down u then x (.inr p) else 0)
  refine ⟨z, ?_, rfl⟩
  intro v hv
  have orig (a i) (ha : S.pos v a = some i) :
      z (.inl a) = if v ∈ S.tree.down u then x (.inl a) else 0 := by
    have he := (own a v).mp (by simp [ha])
    simp [z, below, he]
  have trace (j) (hj : S.incident v j) (i) :
      z (.inr (j, i)) = if v ∈ S.tree.down u then x (.inr (j, i)) else 0 := by
    by_cases eq : S.tree.child j = u
    · simp [z, cut j eq i]
    rcases hj with rfl | rfl
    · rfl
    · simp only [z, Sum.elim_inr, S.tree.down_cut eq]
  by_cases h : v ∈ S.tree.down u
  · obtain ⟨y, ker, pos, tr⟩ := hx v hv
    refine ⟨y, ker, fun a i ha ↦ ?_, fun j hj i ↦ ?_⟩
    · rw [orig a i ha, ite_eq_left h, pos a i ha]
    · rw [trace j hj i, ite_eq_left h, tr j hj i]
  obtain ⟨y, ker, pos, tr⟩ := zero v hv
  refine ⟨y, ker, fun a i ha ↦ ?_, fun j hj i ↦ ?_⟩
  · rw [orig a i ha, ite_eq_right h, pos a i ha]
    rfl
  · rw [trace j hj i, ite_eq_right h, tr j hj i]
    rfl

/-- Vanishing on at most three trace coordinates allows restriction of
the projected kernel vector to the originals below a given node. -/
theorem separated_below (model : SignedModel T S) (extn : TreeExtension T S E ρ J)
    (own : Owns S home) (u : Fin b) :
    ∃ Z : Finset (Fin n), Z.card ≤ 3 ∧ Separated T E (ρ ∘ Sum.inl) (below S home u) Z := by
  obtain ⟨Z, small, mem⟩ := boundary S ρ u
  refine ⟨Z, small, ?_⟩
  intro y hy vanish
  have zero : Joint S univ (0 : Coordinates N k → ℝ) :=
    ((extn.real 0).mp (mulVec_zero _)).1
  apply (model.real_image _).mpr
  exact restrict_joint own u ((extn.real y).mp hy).1 zero
    (fun j hj i ↦ vanish _ (mem j hj i))

end GroupOptimization.GeneralDeltaIP.Packing
