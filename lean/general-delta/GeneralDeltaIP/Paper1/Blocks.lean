import GeneralDeltaIP.Paper1.Branches
import GeneralDeltaIP.TerminalFind.Results
import GeneralDeltaIP.TerminalBudget.Results
import GeneralDeltaIP.ReadProducts.Results
import GeneralDeltaIP.ReadFrame.Results
import GeneralDeltaIP.Neighborhood.Results
import GeneralDeltaIP.HeightScheme.Results

/-! # Producing independent comparison equations and signed certificates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Source
open DisplayTree Shore Terminals

structure Available (D K R Z : ℕ) (E : Gain.Encoding) : Prop where
  le : D ≤ K
  split : Terminals.divisible E
  signed : ∀ n U z, E n U z → Terminals.Witness Z n U z
  run : ∀ {Ω : Type} {n : Ω → ℕ} {g C : ℕ} {S : ∀ i, Source (n i)} {src : Ω → Value},
    (∀ i, (S i).Valid D g C) → (Binary src fun i ↦ (S i).input) →
    ∃ A : ∀ i, Gain.Block (n i), (Binary src fun i ↦ (A i).input) ∧
      ∀ i, (A i).Ready E K ∧ Binary.distance (Cap.rowSpace (S i).H) (Cap.rowSpace (A i).T) ≤ R

theorem from_bits {D a K R Z : ℕ} {E : Gain.Encoding}
    (le : D ≤ K) (split : Terminals.divisible E)
    (cert : ∀ n U z, E n U z → Terminals.Witness Z n U z)
    (read : Terminals.Readable E)
    (near : ∀ {ι : Type} [Fintype ι] (X : Submodule ℚ (ι → ℚ)), Cap.AtMost X D → d₂ X ≤ a)
    (get : Gain.ConvertAt (Gain.closeDisplay a) (Terminals.around E K R) D) :
    Available D K R Z E := by
  refine ⟨le,split,cert,?_⟩
  intro Ω n g C S src v arg
  have seed := arg.fst
  have dim := Act.len arg.snd.snd.snd.fst
  have request (z : Ω → Value) (hz : Binary src z) :
      Binary src (fun i ↦ Gain.matrixRequest (S i).H (z i)) :=
    seed.pair (Act.pair dim (arg.snd.fst.fst.pair hz))
  obtain ⟨q,d,e,run⟩ := get
  have first : Procedure src (fun i ↦ Terminals.around E K R (n i) (Cap.rowSpace (S i).H)) :=
    Procedure.pre ⟨q,d,e,fun i ↦ run (S i).H (.bit false) (v i).full (v i).cap
      (near _ (Cap.rho_le_iff.mp (v i).cap))⟩ (request _ (Act.bool seed.fst false))
  obtain ⟨z,code,ok⟩ := Procedure.iff_binary.mp first
  obtain ⟨p,b,c,r⟩ := recoverBasis E read D K R
  have second : Procedure src (fun i ↦ Gain.nearby false E K R (n i) (Cap.rowSpace (S i).H)) :=
    Procedure.pre ⟨p,b,c,fun i ↦ r (S i).H (z i) (v i).full (v i).cap (ok i)⟩ (request z code)
  obtain ⟨_,h,hs⟩ := Procedure.iff_binary.mp second
  choose A he ha hn _ using hs
  exact ⟨A,h.congr he,fun i ↦ ⟨ha i,hn i⟩⟩

theorem available (D : ℕ) (hD : 0 < D) : ∃ K R Z E, Available D K R Z E := by
  obtain ⟨a,near⟩ := boundedDistance D hD
  let t := level D a
  let q := qBound t
  let Z := 2^t*q
  let K := max D (2^Z)
  let E := products (reported q) t
  let R := total t t
  refine ⟨K,R,Z,E,from_bits (a := a) (le_max_left _ _) (Terrain.signedSplitting q t)
    (totalBudget q t) (readProducts _ t (readFrame q)) near ?_⟩
  obtain ⟨p,d,e,run⟩ := Terminals.find D a
  refine ⟨p,d,e,?_⟩
  intro n m H z full cap base
  obtain ⟨k,v,exec,hn,ht,hb,U,w,dist,b,_⟩ := run H z full cap base
  exact ⟨k,v,exec,hn,ht,hb,U,w,b.trans (le_max_right _ _),
    (Binary.distance_le_codimSum _ _).trans dist⟩

end Source

end GroupOptimization.GeneralDeltaIP.Paper.S1
