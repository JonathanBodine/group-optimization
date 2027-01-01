import GeneralDeltaIP.AstraApprox.Position

/-! # Theorem B. Locate the live coordinates after imposing the current zero constraints. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Route

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication Cuts
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open PathTest (points)
open BinaryCode


variable {n : ℕ} {K : Type} [Field K] {U : Submodule K (Fin n → K)}

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n r a : Ω → ℕ}
    {s : ∀ i, Position (n i)} {X : ∀ i, Finset (Fin (s i).m)}
    {p : Ω → Bool}

open PortChart (Bin)

theorem pickCode (data : SP E (fun i ↦ (s i).encode)) :
    SP E (fun i ↦ points (s i).pick) := by
  have ids := data.snd.orderedIndices (r := fun i ↦ (s i).free.card) fun _ ↦ rfl
  refine data.fst.len.vec fun _ l j ↦ ?_
  have key := (data.fst.pull l).get (i := fun i ↦ i.2) j
  let f := fun i ↦ (s i).free.orderEmbOfFin rfl
  let P := fun (i : Steps fun i ↦ (s i).m) k ↦ f i.1 k = (s i.1).live i.2
  have h (i) : ∃ k, P i k := ⟨_,(s i.1).label_pick i.2⟩
  have idx := (data.snd.card.pull l).selectIndex (R := P) h
    fun _ t k ↦ ((((ids.pull l).pull t).get (i := fun i ↦ i.2) k).eq
      (key.pull t)).iff fun _ ↦ Fin.ext_iff.symm
  refine idx.congr fun i ↦ ?_
  have eq : Machine.pick (h i) = (s i.1).pick i.2 :=
    (f i.1).injective ((Machine.pick_spec (h i)).trans ((s i.1).label_pick i.2).symm)
  rw [eq]

theorem restrictPair {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) Bin}
    (input : SP E (fun i ↦ OddPivot.input (H i)))
    (bin : SP E (fun i ↦ SignTable.source (A i)))
    (data : SP E (fun i ↦ (s i).encode)) :
    ∃ (d : Ω → ℕ) (M : ∀ i, Matrix (Fin (d i)) (Fin (s i).m) ℤ)
      (B : ∀ i, Matrix (Fin (s i).free.card) (Fin (s i).m) Bin),
      SP E (fun i ↦ .pair (OddPivot.input (M i)) (matrix (B i))) ∧
      ∀ i, Cap.rowSpace (M i) = (s i).minor (Cap.rowSpace (H i)) ∧
        space (B i) = (s i).minor (space (A i)) := by
  obtain ⟨d,R,v,he⟩ := rationalSegment true (H := H) (X := fun i ↦ (s i).free) input data.snd
  obtain ⟨Z,w,hb⟩ := binarySegment true (A := A) (X := fun i ↦ (s i).free) bin data.snd
  let M := fun i ↦ (R i).submatrix id (s i).pick
  let B := fun i ↦ (Z i).submatrix id (s i).pick
  have ids := pickCode (s := s) data
  have mat : SP E (fun i ↦ .mat (overQ (R i))) := v.snd
  have rat : SP E (fun i ↦ .integerMatrix (M i)) :=
    mat.pickColumns (C := fun i ↦ (s i).pick) ids
  have bits : SP E (fun i ↦ matrix (B i)) := by
    have z := w.snd.snd
    refine z.len.vec fun _ l j ↦ ?_
    have row := (z.pull l).get (i := fun i ↦ i.2) j
    refine (data.fst.len.pull l).vec fun _ t k ↦ ?_
    have idx := ((ids.pull l).pull t).get (i := fun i ↦ i.2) k
    exact (row.pull t).get (i := fun i ↦ (s i.1.1).pick i.2) idx
  refine ⟨d,M,B,(data.fst.len.both rat).both bits,fun i ↦ ?_⟩
  rw [Position.minor,Position.minor,← he,← hb]
  constructor
  · rw [Cap.rowSpace,copies,Cap.rowSpace,Submodule.map_span,← Set.range_comp]
    rfl
  rw [space,copies,space,Submodule.map_span,← Set.range_comp]
  rfl

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
