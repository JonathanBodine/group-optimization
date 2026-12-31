import GeneralDeltaIP.DeckCode.Interface
import GeneralDeltaIP.SmallSets.Results
import GeneralDeltaIP.StableBranch.Masks

/-! # Enumerating triples of bounded vertex sets -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

open Graphic.Grid

/-- The first coordinate is restricted to active vertices. It can
still realize any requested pin set by enumerating that very set. -/
private theorem packed_deck {K n : ℕ} {G : Graph (Fin n)} {A : Finset (Fin n)}
    {w : Fin n → ℤ} {a : Fin ((n+1)^K * ((n+1)^K * (n+1)^K)) → Proposal (Fin n)}
    (valid : ∀ j, Deal G A w (A ∩ smallSet (Numbering.fin n) K (row j))
      (smallSet (Numbering.fin n) K (row (col j)))
      (smallSet (Numbering.fin n) K (col (col j))) (a j)) :
    Deck K G A w a := by
  intro P inside size Y U sy su
  obtain ⟨p,hp⟩ := smallSet_covers (Numbering.fin n) K P size
  obtain ⟨y,hy⟩ := smallSet_covers (Numbering.fin n) K Y sy
  obtain ⟨u,hu⟩ := smallSet_covers (Numbering.fin n) K U su
  refine ⟨pack p (pack y u), ?_⟩
  have h := valid (pack p (pack y u))
  simp only [row_pack, col_pack, hp, hy, hu, inter_eq_right.mpr inside] at h
  exact h

theorem deckCode {K r : ℕ} (one : DealCode K r) {Ω : Type} {src : Ω → Value}
    {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i))) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Proposal (Fin (n i)),
      (∀ i, Deck K (G i) (A i) (w i) (a i)) ∧
      Binary src (fun i ↦ catalogue (Numbering.fin (n i)) (a i)) := by
  let k := fun i ↦ (n i + 1)^K
  let m := fun i ↦ k i * (k i * k i)
  have count : Binary src (fun i ↦ .idx (m i)) := by
    refine Binary.map arg.fst arg.snd.snd.fst fun E bits ↦ ?_
    have size := smallCount K bits.len
    exact size.mul (size.mul size)
  let L := fun i : Steps m ↦ Numbering.fin (n i.1)
  let guess := fun i : Steps m ↦ smallSet (L i) K
  let P := fun i : Steps m ↦ A i.1 ∩ guess i (row i.2)
  let Y := fun i : Steps m ↦ guess i (row (col i.2))
  let U := fun i : Steps m ↦ guess i (col (col i.2))
  have step := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have request := step.fst.seq (arg.pull Sigma.fst)
  have data : Binary (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ Value.pair ((L i).bits (P i)) (.pair ((L i).bits (Y i)) ((L i).bits (U i)))) := by
    refine Binary.map request.fst (request.snd.snd.fst.pair step.snd) fun E h ↦ ?_
    have size : SP E (fun i ↦ .idx (k i.1)) := smallCount K h.fst.len
    have pair := size.mul size
    have p := size.gridRow pair h.snd
    have rest := pair.unpackVertex size h.snd
    have y := size.gridRow size rest
    have u := size.unpackVertex size rest
    have read (j : ∀ i : Steps m, Fin (k i.1)) (key : SP E (fun i ↦ .idx (j i).val)) :
        SP E (fun i ↦ (L i).bits (guess i (j i))) :=
      smallCode K (L := L) (a := j) h.fst.len key
    exact (interCode h.fst (read _ p)).both ((read _ y).both (read _ u))
  obtain ⟨a, valid, code⟩ := one (P := P) (Y := Y) (U := U) request
    data.fst data.snd.fst data.snd.snd (fun i ↦ pack i.1) (fun _ ↦ inter_subset_left)
    (fun i ↦ (card_le_card inter_subset_right).trans (smallSet_card (L i) K (row i.2)))
  refine ⟨m, fun i j ↦ a ⟨i,j⟩, ?_, Binary.tab count code⟩
  exact fun i ↦ packed_deck (fun j ↦ valid ⟨i,j⟩)

end GroupOptimization.GeneralDeltaIP.Stable
