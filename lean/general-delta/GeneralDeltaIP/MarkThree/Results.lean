import GeneralDeltaChallenges.MarkThree
import GeneralDeltaIP.MarkSimple.Results
import GeneralDeltaIP.MarkExact.Results
import GeneralDeltaIP.MarkLink.Results
import GeneralDeltaIP.BlockSimple.Results

/-! # Three-connectivity of a smallest linked frame

At order zero or one, exact rounding produces a clean cut with a bare
shore. If the order is k, linking retains any k labels on that shore.
These labels are movable, so minimality rules out a larger shore.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Finset Block
open scoped Classical

namespace Connected

variable {ι C : Type} [Fintype ι] [Fintype C] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι} {k : ℕ} {X : Set ι}

def Lower (B : Submodule (ZMod 2) (ι → ZMod 2)) (k : ℕ) : Prop :=
  ∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S

theorem exclude (h : Smallest B e) (low : Lower B k) (few : k ≤ 1)
    (eq : cutOrder B X = k) (left : k < rk B X) (right : k < rk B Xᶜ)
    (clean : Clean e univ X) (none : (side e univ X).card = 0) : False := by
  have bare : Bare e X := by
    intro c j hit
    have vote : c ∈ side e univ X :=
      mem_filter.mpr ⟨mem_univ _,(clean c (mem_univ _) j).mp hit⟩
    rw [card_eq_zero.mp none] at vote
    exact notMem_empty _ vote
  have size := left.trans_le (Rounding.size B X)
  rw [Nat.card_coe_set_eq] at size
  obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq size.le
  have small : Q.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (card.trans_le few)
  have bound (S : Set ι) (qs : Q ⊆ S) (sx : S ⊆ X) : k ≤ cutOrder B S := by
    apply low
    · rw [Nat.card_coe_set_eq]
      exact card.symm.trans_le (Set.ncard_le_ncard qs)
    apply (right.le.trans (Rounding.size B Xᶜ)).trans
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (Set.compl_subset_compl.mpr sx)
  obtain ⟨H,inside,holds⟩ := link B X Q k sub bound
  have move : Movable B e X Q H := by
    refine Or.inr ⟨fun c j hit ↦ bare c j (sub hit),?_⟩
    rintro i hi j hj ⟨x,_,ne⟩
    exact (ne (congrArg x (small hi hj))).elim
  have keep := stop B e X Q H h sub inside (fun c j hit ↦ bare c j hit.1) move
    (by rw [eq]; exact holds)
  exact size.not_ge ((Set.ncard_le_ncard keep).trans_eq card)

theorem raise (h : Smallest B e) (low : Lower B k) (few : k ≤ 1) : Lower B (k + 1) := by
  intro S size opp
  have ord := low S (by omega) (by omega)
  by_contra! fail
  have eq : cutOrder B S = k := by omega
  have power : 2 ^ k = k + 1 := by interval_cases k <;> decide
  have simple := simpleFrame B e h
  have left : k < rk B S := by
    rw [← eq]
    exact simple.rank_gap (by rw [eq,power]; exact size)
  have right : k < rk B Sᶜ := by
    rw [← eq,← cutOrder_compl B S]
    exact simple.rank_gap (by rw [cutOrder_compl,eq,power]; exact opp)
  obtain ⟨T,clean,order,l,r,_,_⟩ := exactRound B e S k h.toFrame eq left right low
  have link := h.links T
  have lt : k < rk B T := l.symm ▸ left
  have rt : k < rk B Tᶜ := r.symm ▸ right
  by_cases empty : (side e univ T).card = 0
  · exact exclude h low few order lt rt clean empty
  exact exclude h low few ((cutOrder_compl B T).trans order) rt (by simpa using lt)
    (Thinning.clean_compl clean) (by omega)

end Connected

theorem three : Three := by
  intro ι C _ _ B e h
  have one := Connected.raise (k := 0) h (fun _ _ _ ↦ Nat.zero_le _) (by decide)
  have two := Connected.raise h one (by decide)
  refine ⟨(by have := h.toFrame.size; omega),fun S ↦ ?_⟩
  by_cases a : 1 ≤ Nat.card S ∧ 1 ≤ Nat.card ↥(Sᶜ : Set ι)
  · have := one S a.1 a.2
    by_cases b : 2 ≤ Nat.card S ∧ 2 ≤ Nat.card ↥(Sᶜ : Set ι)
    · exact (min_le_left _ _).trans (two S b.1 b.2)
    omega
  omega

end GroupOptimization.GeneralDeltaIP.Mark
