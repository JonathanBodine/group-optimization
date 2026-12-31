import GeneralDeltaIP.TestLists.Exterior
import GeneralDeltaIP.SignalLine.Obstruction
import GeneralDeltaIP.SignalBlocks.Results

/-! # A smallest failing family gives a heavy elementary exterior

Distinct subsets give the signal coordinates, with one copy per test.
Deleting any copies strictly reduces the number of tests. Restricting
exterior support only adds pins at identically zero positions.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Listing
open scoped Classical

namespace Listing

variable {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    {T L : Rel E M} {s r : ℕ} {g : M → I} {C : Space I}
    {D Z : Set E} {P : E → Set M}

theorem testbed (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (valid : Valid L g D Z P) (small : Smaller T s r C D.ncard)
    (blocks : Blocks (Subtype.val : ↥(P '' D) → Set M)) :
    Testbed (pinned T Z) (exterior L) (listed P D) (listMap P D) := by
  constructor
  · rintro ⟨_,d,hd,rfl⟩
    exact ⟨⟨d,hd⟩,rfl⟩
  · intro x hx zero
    have old := (in_section grp.sectioned (mem_pinned.mp hx).1).mpr zero
    funext d
    exact reads_iff.mp (valid.typed d.property).1 x old
  intro S A ne
  apply ((blockSums _ blocks).2 _).mp
  rw [← translate T all Z P S A]
  have inside : Subtype.val '' A ⊂ D := by
    constructor
    · rintro _ ⟨d,_,rfl⟩
      exact d.property
    intro rev
    apply ne
    refine Set.eq_univ_of_forall fun d ↦ ?_
    obtain ⟨e,he,eq⟩ := rev d.property
    exact (show e = d from Subtype.ext eq) ▸ he
  refine small L g grp all _ _ P ⟨?_,fun _ hd ↦ valid.2 _ (inside.1 hd)⟩
    (Set.ncard_lt_ncard inside)
  rintro d (hd|hd)
  · exact valid.1 hd
  exact hd.1

end Listing

theorem listedTests : ListedTests := by
  intro E M I _ _ _ T L s r g C D Z P _ _ grp all valid small blocks even fail
  have test := Listing.testbed grp all valid small blocks
  have bad : ¬Generated (signals (pinned T Z) (exterior L) (listed P D) (listMap P D)
      Set.univ Set.univ) := by
    intro gen
    have old := ((blockSums _ blocks).2 _).mpr gen
    rw [← translate T all Z P Set.univ (Set.univ : Set D)] at old
    exact fail (by simpa [pins] using old)
  have card : Fintype.card ↥(P '' D) = (P '' D).ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  obtain ⟨large,y,hy,elem,read⟩ := listObstruction _ _ _ _ test (card.symm ▸ even) bad
  exact ⟨large.trans_eq card,y,Listing.step grp.sectioned valid.1 hy elem,
    fun d hd ↦ read ⟨d,hd⟩⟩

end GroupOptimization.GeneralDeltaIP.Relations
