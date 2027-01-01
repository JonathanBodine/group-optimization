import GeneralDeltaIP.AstraApprox.Loop

/-! # Theorem B. Tabulating all decisions. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Route

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication Cuts
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open PathTest (points)


variable {n : ℕ} {K : Type} [Field K] {U : Submodule K (Fin n → K)}

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n r a : Ω → ℕ}
    {s : ∀ i, Position (n i)} {X : ∀ i, Finset (Fin (s i).m)}
    {p : Ω → Bool}

theorem array : Binary Request.src (fun u ↦ .vec u.n (atLabel u)) := by
  have input : Binary Request.src Request.src := Act.arg _ rfl
  have count : Binary Request.src (fun i ↦ .idx (Request.n i)) := input.fst.snd.fst
  refine Binary.tab (n := Request.n) (v := atLabel) count ?_
  let source (i : Steps Request.n) := Value.pair i.1.src (.idx i.2.val)
  let a := Binary.arg (fun i : Steps Request.n ↦ i.1.src) (fun i ↦ .idx i.2.val)
  let start (i : Steps Request.n) := Position.root (Nat.zero_lt_of_lt i.2.isLt)
  have init : Binary source (fun i ↦ (start i).encode) :=
    Binary.map a.fst.fst.fst a.fst.fst.snd.fst fun _ d ↦
      rootCode (n := fun i : Steps Request.n ↦ i.1.n) d (fun i ↦ Nat.zero_lt_of_lt i.2.isLt)
  have walked := walkCode (src := source) (u := fun i ↦ i.1) (j := fun i ↦ i.2) (v := start)
    a.fst a.snd init
  exact resultCode (src := source) (u := fun i ↦ i.1)
    (v := fun i ↦ walk i.1 i.2 (start i) i.1.n) a.fst walked


end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
