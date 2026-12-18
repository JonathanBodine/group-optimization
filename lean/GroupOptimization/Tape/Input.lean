import GroupOptimization.Tape.Bits
import GroupOptimization.RAM.Input

/-!
# The binary TreePaths input on ternary matrices

Only three rational words can occur. Comparing a register with zero
and one suffices to assemble the row-major block. No binary expansion
of an arbitrary rational register is used.
-/

namespace GroupOptimization.GroupSFM.Machine

open Turing.MultiTapeTM Polyhedra

namespace Tape

def trit (a : ℚ) : List Bool :=
  if a = 0 then RationalTape.ratWord 0 else if a = 1 then RationalTape.ratWord 1 else RationalTape.ratWord (-1)

def block (x : List ℚ) := encList encBits (x.map trit)

theorem trit_length (a : ℚ) : (frame (trit a)).length ≤ 13 := by
  unfold trit
  split_ifs <;> decide

theorem block_length (x : List ℚ) : (block x).length ≤ 13*x.length := by
  induction x with
  | nil => exact le_rfl
  | cons a x h =>
    change (frame (trit a) ++ block x).length ≤ _
    rw [List.length_append, List.length_cons]
    have := trit_length a
    omega

theorem block_eq {m n : ℕ} {A : Mat ℤ m n} (h : ∀ i j, Ternary (A i j)) :
    block (TreePaths.entries A) = encList encBits ((TreePaths.entries A).map RationalTape.ratWord) := by
  unfold block
  congr 1
  apply List.map_congr_left
  intro a ha
  obtain ⟨row, hr, hm⟩ := List.mem_flatten.mp ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
  rcases h i j with ht | ht | ht <;> norm_num [trit, ht]

end Tape

namespace Run

open Tape

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {x : Ω → List ℚ}
  {A : ∀ u, Mat ℤ (m u) (n u)}

theorem ternaryBlock (h : SP E (fun u ↦ .list .rat (x u))) :
    SP E (fun u ↦ bits (block (x u))) := by
  refine h.scan (g := fun _ xs ↦ bits (block xs)) (fixedBits E []) ⟨?_, ?_⟩ ?_
  · refine ((((Small.const 26).mul h.len.idx_time).add (.const 1)).pull Sigma.fst).mono
      fun i ↦ ?_
    have := block_length ((x i.1).drop ((x i.1).length - i.2.val))
    simp only [bits_words, List.length_drop] at this ⊢
    omega
  · simp only [bits_width]
    exact .const 0
  · intro D _ a xs ha hs
    have hv := (ha.eqQ (oneQ D)).ite (fixedBits D (RationalTape.ratWord 1))
      (fixedBits D (RationalTape.ratWord (-1)))
    have ht : SP D (fun i ↦ bits (trit (a i))) :=
      ((ha.eqQ (zeroQ D)).ite (fixedBits D (RationalTape.ratWord 0)) hv).congr fun i ↦ by
        unfold trit
        split_ifs <;> rfl
    exact ht.bitFrame.append hs

theorem matrixWord (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .mat ((A u).map Int.cast)))
    (ht : ∀ u i j, Ternary (A u i j)) :
    SP E (fun u ↦ bits (TreePaths.inputBits (A u))) := by
  have hd := ha.len.bitHeader.bitFrame.append hn.bitHeader
  have hr := ha.toList (e := fun _ ↦ .rats) (x := fun u i ↦ (A u).map Int.cast i)
  have he : SP E (fun u ↦ .list .rat (TreePaths.entries (A u))) :=
    (hr.flattenRows hn).congr fun _ ↦ by
      simp only [Value.entries, TreePaths.entries, RationalSolve.rowMajor, List.map_ofFn, Function.comp_def]
  refine (hd.bitFrame.append he.ternaryBlock.bitFrame).congr fun u ↦ ?_
  simp only [TreePaths.inputBits, RationalTape.inputWord, encPair_apply, List.map_cons, List.map_nil,
    encList_cons, encList_nil, List.append_nil, block_eq (ht u)]

end Run
end GroupOptimization.GroupSFM.Machine
