import GeneralDeltaIP.FlowToll.Raw

/-! # Preparing the zero subgroup mask and the priced graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt Certificates TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℤ} {a : Ω → ℤ}

/-- An addition-table entry on the diagonal repeats its index exactly at zero. -/
private theorem zeroMask {E : Env Ω} (h : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ subgroupInput (L i).e ⊥) := by
  refine h.fst.len.vec fun _ l j ↦ ?_
  have row := (h.fst.pull l).get (i := fun i ↦ i.2) j
  have val := row.get (i := fun i ↦ i.2) j
  refine (val.eqFin j).iff fun i ↦ ?_
  simp [Toll.mask,Equiv.symm_apply_eq]

theorem prepare (m κ : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (num : Binary src (fun i ↦ .idx (n i)))
    (ht : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val))
    (hh : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val))
    (hl : Binary src (fun i ↦ (L i).input))
    (hw : Binary src (fun i ↦ .integerVector (w i)))
    (ha : Binary src (fun i ↦ .rat (a i))) :
    Binary src (fun i ↦ query (tail i) (head i) (L i) (w i) (a i) m κ) := by
  have bounds : Binary src (fun _ ↦ .pair (.idx m) (.idx κ)) :=
    Binary.map seed seed fun E _ ↦ (Run.const E m).both (Run.const E κ)
  have mask := Binary.map seed hl fun _ h ↦ zeroMask h
  have cost : Binary src (fun i ↦ .fractions (PriceLP.rhs (w i))) := PriceLP.rhsAct seed hw
  have graph : Binary src (fun i ↦ .pricedGraph (L i).e (priced (tail i) (head i) (L i) (w i))) :=
    num.pair ((ht.pair hh).pair (cost.pair (hl.fst.pair hl.snd.fst)))
  have one : Binary src (fun i ↦ .integerVector (fun _ : Fin 1 ↦ a i)) :=
    Binary.map seed ha fun D t ↦ (Run.one D).vector fun _ r _ ↦ t.pull r
  have scale : Binary src (fun i ↦ .fractions (scale (a i))) := PriceLP.rhsAct seed one
  exact bounds.pair (graph.pair (scale.pair (mask.pair mask)))

theorem invoke (m κ : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (num : Binary src (fun i ↦ .idx (n i)))
    (ht : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val))
    (hh : Binary src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val))
    (hl : Binary src (fun i ↦ (L i).input))
    (hw : Binary src (fun i ↦ .integerVector (w i)))
    (ha : Binary src (fun i ↦ .rat (a i)))
    (cost : ∀ i j, 0 ≤ w i j) (pos : ∀ i, 0 < a i) :
    ∃ out, Binary src out ∧ ∀ i, Reply (tail i) (head i) (L i) (w i) (a i) m κ (out i) := by
  obtain ⟨q,d,b,run⟩ := test m κ
  have arg := prepare (L := L) (tail := tail) (head := head) m κ seed num ht hh hl hw ha
  have size := ((indexBound num).add (indexBound (Act.len hw))).add
    (indexBound (Act.len (Act.fst hl)))
  exact subroutine arg size fun i ↦ run _ _ _ _ _ (cost i) (pos i)

end GroupOptimization.GeneralDeltaIP.Flow.Tolls
