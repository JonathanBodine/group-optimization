import GeneralDeltaIP.FlowGlue.Sound
import GeneralDeltaIP.FlowScalar.Results
import GeneralDeltaIP.FlowMoves.Residual

/-! # Running the scalar network construction on all menu entries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GeneralDeltaIP.FarmLP.Numbering

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

def data {s : ℕ} (D : Fin s → Gadget) : Value := .vec s fun i ↦ (D i).input

theorem batch {r : ℕ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (m : Binary src (fun i ↦ menus (T i) (L i).e))
    (ok : ∀ i, Valid (A i) (T i) r) :
    ∃ D : ∀ i, Fin (s i) → Gadget, Binary src (fun i ↦ data (D i)) ∧
      ∀ i j, (D i j).Valid (T i j) := by
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have unit := key.fst.seq (seed.pull Sigma.fst)
  have all := key.fst.seq (m.pull Sigma.fst)
  have menu := Binary.map unit (all.pair key.snd) fun _ h ↦
    h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨U,enc,good⟩ := scalarPricing (e := fun i : Steps s ↦ (L i.1).e)
    (T := fun i ↦ T i.1 i.2) unit.finish menu.finish
    (fun i ↦ (ok i.1).nonempty i.2) (fun i ↦ (ok i.1).exchange i.2)
  have count := Binary.map seed m fun _ h ↦ h.len
  exact ⟨fun i j ↦ U ⟨i,j⟩,Binary.tab count (bitData_iff.mp enc),fun i j ↦ good ⟨i,j⟩⟩

theorem sizesCode (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ Pricing.widths (sizes (D i))) :=
  h.len.vec fun K l j ↦ (Run.const K 3).add ((h.pull l).get (i := fun i ↦ i.2) j).fst

theorem widthsCode (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ Pricing.widths (widths (D i))) :=
  h.len.vec fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).snd.fst.len

theorem lenCode (num : SP F (fun i ↦ .idx (n i)))
    (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ .idx (full (n i) (sizes (D i))).n) :=
  num.add (totalCode (sizesCode h))

theorem edgeCode (f : ∀ i, E (D i) → Value) (h : SP F (fun i ↦ data (D i)))
    (grid : SP F (fun i ↦ .vec (s i) fun j ↦ .vec (D i j).m fun k ↦ f i (addr (D i) j k))) :
    SP F (fun i ↦ .vec (blocks (widths (D i))).n (f i)) := by
  have sizes := widthsCode h
  refine (totalCode sizes).vec fun _ l k ↦ ?_
  obtain ⟨hj,hk⟩ := locate (t := fun i ↦ i.2) (sizes.pull l) k
  refine (((grid.pull l).get hj).get hk).congr fun i ↦ ?_
  unfold addr
  rw [Sigma.eta,Equiv.symm_apply_apply]

theorem unpackCode {u : ∀ i, E (D i) → ℤ}
    (h : SP F (fun i ↦ data (D i))) (word : SP F (fun i ↦ .integerVector (u i)))
    (hj : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .integerVector (part (u i) (j i))) := by
  have m := widthsCode h
  refine (m.get hj).vector fun _ l k ↦ ?_
  exact (word.pull l).entry (j := fun i : Steps (fun i ↦ widths (D i) (j i)) ↦ addr (D i.1) (j i.1) i.2)
    (addressCode (m.pull l) (hj.pull l) k)

theorem weightsCode (h : SP F (fun i ↦ data (D i))) :
    SP F (fun i ↦ .integerVector (weights (D i))) := by
  refine edgeCode _ h (h.len.vec fun _ l j ↦ ?_)
  have cost := ((h.pull l).get (i := fun i ↦ i.2) j).snd.snd.snd.fst
  refine cost.congr fun i ↦ congrArg (Value.vec _) (funext fun k ↦ ?_)
  have he : weights (D i.1) (addr (D i.1) i.2 k) = (D i.1 i.2).cost k :=
    congrFun (part_pack (fun j ↦ (D i.1 j).cost) i.2) k
  simp [he]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
