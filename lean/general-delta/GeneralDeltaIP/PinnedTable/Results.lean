import GeneralDeltaChallenges.Improve
import GeneralDeltaIP.PinnedSets.Results
import GeneralDeltaIP.SmallSets.Results

/-! # Tabulating optimal completions of bounded pin patterns

Intersecting each tuple with the pins makes every request well formed.
If a pattern is infeasible its entry is still independent. Every realizable
pattern occurs because the enumeration contains the pattern itself.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

theorem covers_of_pinned {V : Type} [DecidableEq V] {m : ℕ}
    {G : Graph V} {A P : Finset V} {w : V → ℤ} {T S : Fin m → Finset V}
    (all : ∀ X ⊆ P, ∃ j, T j = X)
    (solve : ∀ j, pinned G A w P (T j) (S j) ∧
      (Independent G (T j) → S j ∩ P = T j)) :
    Covers G A w P S := by
  refine ⟨fun j ↦ ⟨(solve j).1.1, (solve j).1.2.1⟩, ?_⟩
  intro Y sub ind
  obtain ⟨j, eq⟩ := all (Y ∩ P) inter_subset_right
  have valid : Independent G (T j) := by
    rw [eq]
    exact fun _ hi _ hj ↦ ind (mem_inter.mp hi).1 (mem_inter.mp hj).1
  refine ⟨j, ((solve j).2 valid).trans eq, (solve j).1.2.2 Y sub ind ?_⟩
  have inst : (fun a b : V ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  rw [inst, eq]

theorem tableCode (K r : ℕ) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A P : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (pack : ∀ i, Pack (G i) (A i) r) (inside : ∀ i, P i ⊆ A i)
    (size : ∀ i, (P i).card ≤ K) :
    ∃ S : ∀ i, Fin ((n i + 1)^K) → Finset (Fin (n i)),
      (∀ i, Covers (G i) (A i) (w i) (P i) (S i)) ∧
      Binary src (fun i ↦ Value.vec ((n i + 1)^K) fun j ↦ (Numbering.fin (n i)).bits (S i j)) := by
  let m := fun i ↦ (n i + 1)^K
  let T := fun i (j : Fin (m i)) ↦ smallSet (Numbering.fin (n i)) K j ∩ P i
  have count : Binary src (fun i ↦ .idx (m i)) :=
    Binary.map arg.fst pins fun _ data ↦ smallCount K data.len
  have row := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have request := row.fst.seq (arg.pull Sigma.fst)
  have fixed := row.fst.seq (pins.pull Sigma.fst)
  have target : Binary (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i : Steps m ↦ (Numbering.fin (n i.1)).bits (T i.1 i.2)) := by
    refine Binary.map request.fst (fixed.pair row.snd) fun E data ↦ ?_
    have guess := smallCode K (L := fun i : Steps m ↦ Numbering.fin (n i.1))
      (a := fun i ↦ i.2) data.fst.len data.snd
    exact interCode guess data.fst
  obtain ⟨S, valid, code⟩ := pinnedCode r request fixed target (fun i ↦ pack i.1)
    (fun i ↦ inside i.1) (fun _ ↦ inter_subset_right)
  refine ⟨fun i j ↦ S ⟨i,j⟩, ?_, Binary.tab count code⟩
  intro i
  refine covers_of_pinned (T := T i) ?_ (fun j ↦ valid ⟨i,j⟩)
  intro X sub
  obtain ⟨j, hj⟩ := smallSet_covers (Numbering.fin (n i)) K X
    ((card_le_card sub).trans (size i))
  exact ⟨j, by simp only [T, hj, inter_eq_left.mpr sub]⟩

end GroupOptimization.GeneralDeltaIP.Stable.Bid
