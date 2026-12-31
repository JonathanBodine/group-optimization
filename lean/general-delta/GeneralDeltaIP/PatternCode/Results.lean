import GeneralDeltaIP.PatternCode.Transitions

/-! # Computing touched vertices and the recovered pattern -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine WalkLP
open scoped Classical

open PatternCode

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {D H : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}
    {z : ∀ i, Fin (n i)} {b : Ω → Bool}

private theorem encodeSet {S : ∀ i, Finset (Fin (n i))}
    (h : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ S i)))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  refine h.congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  apply congrArg Value.bit
  apply congrArg (@decide (j ∈ S i))
  exact Subsingleton.elim _ _

theorem touchedCode (data : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (D i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (touched (D i))) := by
  have size := vertexCount data
  refine encodeSet (size.vec fun F l j ↦ ?_)
  let Q := fun i : Steps n ↦ fun a b : Node (Fin (n i.1)) ↦ a.1 = i.2 ∨ b.1 = i.2
  refine (someArc (data.pull l) Q ?_).iff fun _ ↦ mem_touched.symm
  intro Ξ M π a b r p q
  have count := size.pull (r.trans l)
  exact ((nodeParts count p).1.eqFin (j.pull r)).disj ((nodeParts count q).1.eqFin (j.pull r))

private theorem startKey (hz : SP E (fun i ↦ .idx (z i).val))
    (bit : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ (states (n i)).key (z i,b i)) := by
  refine (bit.holds.ite (nodeKey hz true) (nodeKey hz false)).congr fun i ↦ ?_
  cases h : b i <;> simp

private theorem visited {W : Ω → Type} [∀ i, Fintype (W i)] {L : ∀ i, Numbering (W i)}
    {B : ∀ i, Finset (W i × W i)} {s t : ∀ i, W i}
    (seen : SP E (fun i ↦ (L i).bits (visit (B i) (s i) (L i).n)))
    (last : SP E (fun i ↦ (L i).key (t i))) :
    SP E (fun i ↦ .bit (decide (CanReach (B i) (s i) (t i)))) := by
  refine (seen.get (i := fun i ↦ (L i).e.symm (t i)) last).iff fun i ↦ ?_
  rw [Equiv.apply_symm_apply, visitAll]

theorem patternCode (data : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (D i)))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (holes : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (H i)))
    (bit : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (pattern (D i) (z i) (H i) (b i))) := by
  have seen := Numbering.visitCode (transitionsCode data holes) (startKey hz bit)
  have touch := touchedCode data
  refine encodeSet ((vertexCount data).vec fun F l j ↦ ?_)
  have mem := Relax.CoreCode.memCode (touch.pull l) j
  have hit := visited (seen.pull l) (nodeKey j true)
  refine (mem.conj hit).iff fun i ↦ ?_
  rw [pattern, mem_filter]

end GroupOptimization.GeneralDeltaIP.Stable
