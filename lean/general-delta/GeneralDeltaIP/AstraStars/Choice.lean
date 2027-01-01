import GeneralDeltaIP.AstraStars.DualRow
import GeneralDeltaIP.Paper4.CenterData
import GeneralDeltaIP.PathGraphic.Results

/-! # Reporting the certified centers in Paper.S4's graphical recognition program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open Paper.S4 Paper.S4.Center Classify

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

open PathTest

private theorem graphChoice {n m k a : ℕ} {A : Tree n m k} {u : Fin m}
    {W : DisplayTree.Space n} {D : Bundle A u} {V : PortChart.Space (Sites n k)} {p : Bool}
    {C : Matrix (Fin a) (Sites n k) Bin} {y : Value}
    (view : View A u D (mode W p) V) (span : space C = V) (ok : graphicAnswer C y) :
    ∃ z, y = .pair (.bit (decide (IsGraphic V))) z ∧
      ((p = true → reversed A u D W) → IsGraphic V ∨ p = false ∧ exception A u D V →
        result A u W (encoded A u D p (.pair (.bit (decide (IsGraphic V)))
          (if IsGraphic V then z else BinaryCode.matrix C)))) := by
  rcases ok with ⟨bad,rfl⟩ | ⟨a,b,eq,rfl⟩
  · rw [span] at bad
    simp only [decide_eq_false bad,ite_eq_right bad]
    exact ⟨_,rfl,fun rev h ↦ ⟨D,p,V,view,rev,.inl
      ⟨(h.resolve_left bad).1,(h.resolve_left bad).2,_,C,span.symm,rfl⟩⟩⟩
  rw [span] at eq
  have good : IsGraphic V := ⟨_,a,b,eq⟩
  simp only [decide_eq_true good,ite_eq_left good]
  let G : Mark.Ends (Sites n k) (Fin ((keys C).card + 1)) := ⟨a,b⟩
  have graph : V = Mark.tension G := eq
  exact ⟨_,rfl,fun rev _ ↦ ⟨D,p,V,view,rev,.inr ⟨_,G,graph,view.geometry graph,rfl⟩⟩⟩

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m k a : Ω → ℕ}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)}
    {F : ∀ i, Family (A i) (u i)} {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) Bin}

private theorem offer (p : Bool) {W : ∀ i, DisplayTree.Space (n i)}
    (span : ∀ i, space (B i) = mode (W i) p)
    (data : Binary src (fun i ↦ facts (A i) (u i) (F i)))
    (mat : Binary src (fun i ↦ SignTable.source (B i)))
    (mask : Binary src (fun i ↦ .mask (native (A i) (u i))))
    (ok : ∀ i, sound (A i) (u i) (F i) (mode (W i) p)) :
    let V := fun i ↦ seen (A i) (u i) (F i) (mode (W i) p)
    Binary src (fun i ↦ .bit (decide (IsGraphic (V i)))) ∧
      ∃ y, Binary src y ∧ ∀ i,
        (p = true → reversed (A i) (u i) (bundled (A i) (u i) (F i)) (W i)) →
        IsGraphic (V i) ∨ p = false ∧ exception (A i) (u i) (bundled (A i) (u i) (F i)) (V i) →
          result (A i) (u i) (W i) (y i) := by
  intro V
  let C := fun i ↦ rows (A i) (u i) (F i) (B i)
  have code := centerCode (A := A) (u := u) (F := F) (B := B) mat.fst data mask mat.snd.snd
  have blocks := blocksCode (A := A) (u := u) (F := F) mat.fst data
  have eq (i) : space (C i) = V i := by unfold C V; rw [span_rows,span]
  obtain ⟨_,g,valid⟩ := Procedure.iff_binary.mp (graphicCode (A := C) code)
  choose z out works using fun i ↦ graphChoice (W := W i) (p := p)
    (represents (ok i)) (eq i) (valid i)
  have result : Binary src (fun i ↦ .pair (.bit (decide (IsGraphic (V i)))) (z i)) :=
    g.congr out
  have payload : Binary src (fun i ↦ if IsGraphic (V i) then z i else BinaryCode.matrix (C i)) :=
    Binary.map mat.fst (result.pair code.snd.snd) fun _ d ↦ d.fst.fst.ite d.fst.snd d.snd
  have flag : Binary src (fun _ ↦ .bit p) := Act.bool mat.snd.fst p
  exact ⟨result.fst,_,mask.pair (flag.pair (blocks.pair (result.fst.pair payload))),works⟩

theorem atNode {r : Ω → ℕ} {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {S : ∀ i, SignedTree (n i) (m i) (k i)} {home : ∀ i, Fin (n i) → Fin (m i)}
    (model : ∀ i, Model (T i) (S i))
    (proof : ∀ i, preciseTree (S i) ∧ singletonLive (S i)) (own : ∀ i, Packing.Owns (S i) (home i))
    (span : ∀ i, space (B i) = Binary.rowSpace (T i))
    (mat : Binary src (fun i ↦ SignTable.source (B i)))
    (tree : Binary src (fun i ↦ (layout (S i) (home i)).encode))
    (idx : Binary src (fun i ↦ .idx (u i).val))
    (mask : Binary src (fun i ↦ .mask (native (layout (S i) (home i)) (u i)))) :
    Procedure src (fun i ↦ result (layout (S i) (home i)) (u i) (Binary.rowSpace (T i))) := by
  let A := fun i ↦ layout (S i) (home i)
  let W := fun i ↦ Binary.rowSpace (T i)
  let B' := fun i ↦ checks (B i)
  have dmat : Binary src (fun i ↦ SignTable.source (B' i)) :=
    mat.fst.pair (mat.snd.fst.pair (Binary.map mat.fst mat.snd fun _ h ↦
      dualCode h.fst h.snd))
  have dualSpan (i) : space (B' i) = mode (W i) true :=
    (BinaryCode.dual _).trans (congrArg Binary.dual (span i))
  obtain ⟨F,data,ok⟩ := tables (B := B) (A := A) (u := u) mat tree idx
    (fun i j inc ↦ by rw [span]; exact markers (model i) (own i) false inc)
  obtain ⟨G,data',ok'⟩ := tables (B := B') (A := A) (u := u) dmat tree idx
    (fun i j inc ↦ by rw [dualSpan]; exact markers (model i) (own i) true inc)
  have left (i) : sound (A i) (u i) (F i) (mode (W i) false) := by
    simpa [span,W,mode] using ok i
  have right (i) : sound (A i) (u i) (G i) (mode (W i) true) := (dualSpan i) ▸ ok' i
  obtain ⟨_,x,xCode,hx⟩ := offer false (W := W) (A := A) (u := u) (F := F) (B := B)
    span data mat mask left
  obtain ⟨check,y,yCode,hy⟩ := offer true (W := W) (A := A) (u := u) (F := G) (B := B')
    dualSpan data' dmat mask right
  let test := fun i ↦ IsGraphic (seen (A i) (u i) (G i) (mode (W i) true))
  have select : Binary src (fun i ↦ if test i then y i else x i) :=
    Binary.map mat.fst (check.pair (yCode.pair xCode)) fun _ h ↦ h.fst.ite h.snd.fst h.snd.snd
  refine select.result fun i ↦ ?_
  by_cases h : test i
  · rw [ite_eq_left h]
    exact hy i (fun _ ↦ Recode.all (left i) (right i)) (.inl h)
  rw [ite_eq_right h]
  apply hx i (by simp)
  rcases casesOfCenter (model i) (proof i) (own i) (left i) (right i) with g|g|small
  · exact .inl g
  · exact (h g).elim
  exact .inr ⟨rfl,small⟩


end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
