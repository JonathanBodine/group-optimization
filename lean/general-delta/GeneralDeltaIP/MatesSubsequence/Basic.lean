import GeneralDeltaChallenges.MatesWords
import GeneralDeltaIP.MatesExtend.Results
import GeneralDeltaIP.MatesBlocks.Results

/-! # Subsequence comparison of two matched paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem pairWords_of_ordered (select : OrderedWords) : PairWords := by
  intro I J _ _ n M k w head few
  choose B _hB using fun i ↦ pieces (M i) (few i)
  let V (i : ℕ) := First (M i)
  let pos (i : ℕ) (x : V i) := index x.val
  let label (i : ℕ) (x : V i) := (pairTag (M i) (B i) x,w i x)
  let num (i : ℕ) : Fin (2*(k+2)+1) :=
    ⟨(heads (M i)).ncard,Nat.lt_succ_of_le (startCount (M i) (B i)).2⟩
  have live (i : ℕ) : Nonempty (V i) :=
    Fintype.card_pos_iff.mp (by change 0 < Fintype.card (First (M i)); rw [(firstSide _).2]; omega)
  have inj (i : ℕ) : Injective (pos i) :=
    (coordinates (n := n i)).1.comp Subtype.val_injective
  obtain ⟨i,j,lt,h,e,order,same⟩ :=
    select V pos label (fun i ↦ (num i,head i)) live inj
  have size : (heads (M i)).ncard = (heads (M j)).ncard :=
    congrArg Fin.val (congrArg Prod.fst h)
  obtain ⟨g,hg,agree⟩ := extendPairs (M i) (M j) (B i) (B j) e size order
    (fun x ↦ congrArg Prod.fst (same x))
  exact ⟨i,j,lt,congrArg Prod.snd h,g,e,hg,fun x ↦ ⟨agree x,congrArg Prod.snd (same x)⟩⟩

end GroupOptimization.GeneralDeltaIP.Mates
