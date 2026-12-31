import GeneralDeltaIP.FlowPrivate.Scan

/-! # Encoding all answers and compacting the successful ones -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


namespace Query

open Terrain.Sorted.Exc
open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {g : ℕ} {n r p : Ω → ℕ}
  {D : ∀ i, Board (Fin (n i)) (r i)} {b : ∀ i, Fin (r i) → ℤ}
  {I : ∀ i, Gain.Box (n i)} {c : ∀ i, Fin (n i) → ℤ}
  {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i, Fin (n i) → (L i).G}
  {y : ∀ i, Fin (N (n i) (L i).m) → Reply (n i)}

theorem pairCode {j : ∀ i, Fin (N (n i) (L i).m)}
    (size : SP E (fun i ↦ .idx (n i))) (lab : SP E (fun i ↦ (L i).input))
    (i : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .pair (.integerVector (heights (2*n i) (L i).m (j i)))
      (.groupIndex (L i).e (target (2*n i) (L i) (j i)))) := by
  have B := (Run.const E 2).mul size
  have M := orderCode (L := L) lab
  have r := radius B
  have key : SP E (fun i ↦ .groupIndex (L i).e (target (2*n i) (L i) (j i))) := by
    refine (M.unpackVertex ((r.mul r).mul r) i).congr fun i ↦ ?_
    change Value.idx (Graphic.Grid.col (j i)).val =
      Value.idx ((L i).e.symm (target (2*n i) (L i) (j i))).val
    rw [Terrain.Sorted.Exc.target,Equiv.symm_apply_apply]
  exact (heightCode (v := j) B M i).both key

theorem compact (lab : SP E (fun i ↦ (L i).input))
    (cost : SP E (fun i ↦ .integerVector (c i)))
    (replies : SP E (fun i ↦ .vec (N (n i) (L i).m) fun j ↦ (y i j).input))
    (ok : ∀ i, Valid (D i) (b i) (I i) (L i) (γ i) (c i) (y i)) :
    SP E (fun i ↦ (assemble (ok i)).output (L i).e fun j ↦ (y i (idx (y i) j)).x) := by
  have mask : SP E (fun i ↦ .mask (good (y i))) := by
    refine replies.len.mask fun _ l j ↦ ?_
    have flag := ((replies.pull l).get (i := fun i ↦ i.2) j).fst
    exact flag.holds.iff fun i ↦ by simp [good]
  have selected := mask.orderedIndices (r := fun i ↦ (good (y i)).card) fun _ ↦ rfl
  have words : SP E (fun i ↦ .vec (good (y i)).card fun j ↦
      .integerVector (y i (idx (y i) j)).x) := by
    refine selected.len.vec fun _ l j ↦ ?_
    have key := (selected.pull l).get (i := fun i ↦ i.2) j
    exact ((replies.pull l).get (i := fun i ↦ idx (y i.1) i.2) key).snd
  have rows : SP E (fun i ↦ (assemble (ok i)).input (L i).e) := by
    refine selected.len.vec fun _ l j ↦ ?_
    have key := (selected.pull l).get (i := fun i ↦ i.2) j
    have pair := pairCode (L := fun i ↦ L i.1) (j := fun i ↦ idx (y i.1) i.2)
      (cost.len.pull l) (lab.pull l) key
    have word := (words.pull l).get (i := fun i ↦ i.2) j
    have value := (cost.pull l).dot word
    refine (pair.fst.both (pair.snd.both value)).congr fun i ↦ ?_
    simp [assemble,dotProduct]
  exact rows.both words

theorem batch (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ PortChart.boardData (D i)))
    (right : Binary src (fun i ↦ .integerVector (b i)))
    (box : Binary src (fun i ↦ (I i).input))
    (price : Binary src (fun i ↦ .integerVector (c i)))
    (lab : Binary src (fun i ↦ (L i).input))
    (tags : Binary src (fun i ↦ .labels (L i).e (γ i)))
    (valid : ∀ i, (D i).Valid) (ord : ∀ i, (L i).m ≤ g) :
    ∃ y : ∀ i, Fin (N (n i) (L i).m) → Reply (n i),
      Binary src (fun i ↦ .vec (N (n i) (L i).m) fun j ↦ (y i j).input) ∧
      ∀ i, Valid (D i) (b i) (I i) (L i) (γ i) (c i) (y i) := by
  let m := fun i ↦ N (n i) (L i).m
  have size : Binary src (fun i ↦ .idx (m i)) := by
    refine Binary.map seed (price.pair lab) fun E h ↦ ?_
    exact widthCode ((Run.const E 2).mul h.fst.len) (orderCode (L := L) h.snd)
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start := key.fst.seq (seed.pull Sigma.fst)
  have input := key.fst.seq ((price.pair lab).pull Sigma.fst)
  have pair := Binary.map start (input.pair key.snd) fun E arg ↦
    pairCode (E := E) (n := fun i ↦ n i.1) (p := fun i ↦ p i.1)
      (L := fun i ↦ L i.1) (j := fun i ↦ i.2) arg.fst.fst.len arg.fst.snd arg.snd
  obtain ⟨z,code,ok⟩ := one (g := g) (D := fun i : Steps m ↦ D i.1)
    (b := fun i ↦ b i.1) (I := fun i ↦ I i.1) (c := fun i ↦ c i.1)
    (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (q := fun i ↦ heights (2*n i.1) (L i.1).m i.2)
    (a := fun i ↦ target (2*n i.1) (L i.1) i.2)
    start (key.fst.seq (mat.pull Sigma.fst)) (key.fst.seq (right.pull Sigma.fst))
    (key.fst.seq (box.pull Sigma.fst)) input.fst input.snd (key.fst.seq (tags.pull Sigma.fst))
    pair.fst pair.snd (fun i ↦ valid i.1) (fun i ↦ ord i.1)
  exact ⟨fun i j ↦ z ⟨i,j⟩,Binary.tab size code,fun i j ↦ ok ⟨i,j⟩⟩

end Query
end GroupOptimization.GeneralDeltaIP.FlowPrivate
