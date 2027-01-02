import GroupOptimization.DeltaModularIP.Shared.RailRead.Weights
import GroupOptimization.DeltaModularIP.Shared.Records.Sample
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Ground

/-! # From the two ordered lists to the flag bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

theorem boundOf (split : (
    ∀ {J : Type} {n h p : ℕ} {P Q : J → Bits (Rim n)} (q : Pattern P h (p*4))
      (rev : Bool), Centered q rev Q → Split (Q ∘ pool q rev) q.first.col (sampleCol q rev)
        (firstTail q) (fun _ ↦ q.diag - eraser q rev) (fun _ ↦ q.low - q.high))) (join : (
    ∀ {p n k l : ℕ} {Q : Pool p → Bits (Rim n)} {v : Fin (p*4) → Fin 3 → Rim n}
      {w : Fin (p*4) → Arm → Rim n} {U : Bool → Bits (Fin 3)} {D L : Unit → Bits Arm}
      {u : Upper k} {s : Lower l},
      Split Q v w U D L → Solves Laminar.triple U u colors → Solves D L s stripe →
      ∀ (e : Equiv.Perm (Fin 3)) (b : Bool), ∃ unit enc,
        Decoder Q (outlets v w u s e b) (tiesAt v w u s) (unused u s) unit enc e)) (inj : (
    ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (rev : Bool),
      Injective (pool q rev))) :
    ∀ {J : Type} [Fintype J] {p n k : ℕ} {P : J → Bits (Rim n)},
      0 < p → Pattern P (p*3+1) (p*4) → limited (attached P) k → p ≤ k + 6 := by
  intro J _ p n k P pos q low
  obtain ⟨l,a,u,e,place,solve,order⟩ := primaryResult q pos
  let dir := forward q.first.col a
  obtain ⟨r,rev,b,s,sorted,direction,place',solve',order'⟩ := secondaryResult q pos (!dir)
  let v := q.first.col
  let w := sampleCol q rev
  have cross : independent v w := by
    intro i j i' j'
    exact q.separate i (transform rev j) i' (transform rev j')
  have first := lay v u a e dir q.firstOrdered q.first.margin place rfl order
  have second := lay w s b (orient (!dir)) (!dir) sorted
    (fun i ↦ q.margin (transform rev i)) place' direction order'
  have layout := matchStrands pos q.firstOrdered sorted cross first second
  have net : network (outlets v w u s e (!dir)) (tiesAt v w u s) :=
    networkResult layout.1 layout.2
  obtain ⟨Q,aligned,edit⟩ := Rails.center q rev (by omega)
  have small := crop (k := k+6) Q (pool q rev) (inj q rev) (editGrid P Q low edit)
  obtain ⟨unit,enc,code⟩ := join (split q rev aligned) solve solve' e (!dir)
  exact RailRead.count net code small

theorem conflictOf (bounded : (
    ∀ {J : Type} [Fintype J] {p n k : ℕ} {P : J → Bits (Rim n)},
      0 < p → Pattern P (p*3+1) (p*4) → limited (attached P) k → p ≤ k + 6)) : SquareTest.Conflict := by
  intro k
  obtain ⟨b,h,large,test⟩ := selectRecords ((k+7)*3+1) ((k+7)*4) (by omega)
  refine ⟨b,h,large,?_⟩
  intro J _ n P low bad
  by_contra far
  obtain ⟨q⟩ := test P bad far
  have := bounded (p := k+7) (by omega) q low
  omega

end GroupOptimization.DeltaModularIP.Shared.RailRead

end

/-! # The two samples force one nonregular layer per ladder -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem separate :
    open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout in
    ∀ {J : Type} {n h p : ℕ} {P Q : J → Bits (Rim n)} (q : Pattern P h (p*4))
      (rev : Bool), Centered q rev Q → Split (Q ∘ pool q rev) q.first.col (sampleCol q rev)
        (firstTail q) (fun _ ↦ q.diag - eraser q rev) (fun _ ↦ q.low - q.high) := separateOf fold

theorem combine :
    open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout in
    ∀ {p n k l : ℕ} {Q : Pool p → Bits (Rim n)} {v : Fin (p*4) → Fin 3 → Rim n}
      {w : Fin (p*4) → Arm → Rim n} {U : Bool → Bits (Fin 3)} {D L : Unit → Bits Arm}
      {u : Upper k} {s : Lower l},
      Split Q v w U D L → Solves Laminar.triple U u colors → Solves D L s stripe →
      ∀ (e : Equiv.Perm (Fin 3)) (b : Bool), ∃ unit enc,
        Decoder Q (outlets v w u s e b) (tiesAt v w u s) (unused u s) unit enc e := combineOf constraint groupFitResult groupRead

theorem bound :
    open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout in
    ∀ {J : Type} [Fintype J] {p n k : ℕ} {P : J → Bits (Rim n)},
      0 < p → Pattern P (p*3+1) (p*4) → limited (attached P) k → p ≤ k + 6 := boundOf separate combine poolInj

end GroupOptimization.DeltaModularIP.Shared.RailRead

end
