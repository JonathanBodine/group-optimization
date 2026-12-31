import GeneralDeltaChallenges.RegularMin
import GeneralDeltaIP.RegularIncidence.Results
import GeneralDeltaIP.RegularPeel.Results
import GeneralDeltaIP.MarkClassify.Results

/-! # Small cuts shared by a stalled input and its regular comparison -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary Finset
open scoped Classical

variable {n b : ℕ} {U W : Space n} {S : Finset (Fin n)}

theorem order_compl (U : Space n) (S : Finset (Fin n)) : order U Sᶜ = order U S :=
  complement U S

theorem small_compl (h : small U S) : small U Sᶜ := by
  rw [small,order_compl,compl_compl]
  exact ⟨h.1,h.2.2,h.2.1⟩

theorem least_compl (h : least U S) : least U Sᶜ :=
  ⟨small_compl h.1,fun T ht ↦ (order_compl U S).trans_le (h.2 T ht)⟩

theorem same.order_eq (h : same U W S) : order U S = order W S := by
  rw [← (shores U S).2.2.2.2.1,← (shores W S).2.2.2.2.1,h.1,h.2]

private theorem common_order (stop : stuck U b) (reg : Regular W) (cost : codimSum U W ≤ b+1)
    (short : order U S ≤ 2 ∨ order W S ≤ 2) :
    order U S = order W S ∧ (same U W S ∨ same U W Sᶜ) := by
  have limit : order U S ≤ width (b+1) := by
    have near := (distance_le_codimSum _ _).trans cost
    have bound : order U S ≤ order W S + 2 * distance U W :=
      cutOrder_le_add_two_mul_distance U W (↑S)
    unfold width
    omega
  have either : same U W S ∨ same U W Sᶜ := by
    by_contra! no
    exact stop W reg cost ⟨S,limit,no⟩
  refine ⟨?_,either⟩
  rcases either with h|h
  · exact h.order_eq
  exact (order_compl U S).symm.trans (h.order_eq.trans (order_compl W S))

private theorem connected (large : 11 ≤ n) (none : ¬ ∃ S, small W S) : InternalFour W := by
  refine ⟨by rw [Fintype.card_fin]; omega,?_⟩
  intro A
  let S := A.toFinset
  have left : Nat.card A = S.card := by rw [Nat.card_eq_fintype_card,← Set.toFinset_card]
  have right : Nat.card ↥(Aᶜ : Set (Fin n)) = Sᶜ.card := by
    rw [Nat.card_eq_fintype_card,← Set.toFinset_card]
    exact congrArg Finset.card (by ext; simp [S])
  have cut : cutOrder W A = order W S := by simp [order,S]
  rw [left,right,cut]
  have bad : ¬ small W S := fun h ↦ none ⟨S,h⟩
  unfold small at bad
  by_cases low : order W S ≤ 2
  · generalize order W S = t at *
    interval_cases t <;> simp only [pow_zero,pow_one,pow_two] at bad <;> omega
  omega

theorem minTransfer : MinTransfer := by
  intro n b U W stop reg cost
  have both (S) : small U S ↔ small W S := by
    constructor
    · intro hs
      rw [small,← (common_order stop reg cost (Or.inl hs.1)).1]
      exact hs
    intro hs
    rw [small,(common_order stop reg cost (Or.inr hs.1)).1]
    exact hs
  constructor
  · intro S
    refine ⟨both S,fun hs ↦ common_order stop reg cost (.inl hs.1),?_⟩
    constructor
    · rintro ⟨hs,minimal⟩
      refine ⟨(both S).mp hs,fun T ht ↦ ?_⟩
      rw [← (common_order stop reg cost (Or.inl hs.1)).1,
        ← (common_order stop reg cost (Or.inr ht.1)).1]
      exact minimal T ((both T).mpr ht)
    rintro ⟨hs,minimal⟩
    refine ⟨(both S).mpr hs,fun T ht ↦ ?_⟩
    rw [(common_order stop reg cost (Or.inr hs.1)).1,
      (common_order stop reg cost (Or.inl ht.1)).1]
    exact minimal T ((both T).mp ht)
  intro none
  by_cases tiny : n ≤ 10
  · exact .inl tiny
  have conn : InternalFour W := connected (by omega) fun ⟨S,h⟩ ↦ none ⟨S,(both S).mpr h⟩
  obtain ⟨v,G,g|g⟩ := Mark.classify W reg conn (by rw [Fintype.card_fin]; omega)
  · exact .inr (.inl ⟨W,⟨v,G.tail,G.head,g⟩,cost⟩)
  exact .inr (.inr ⟨dual W,⟨v,G.tail,G.head,g⟩,(dualCost U W).trans_le cost⟩)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
