import GeneralDeltaIP.Paper4.ReadingCode

/-! # Polynomial-time construction of the binary center rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

section

variable {n m k a : ℕ} (A : Tree n m k) (u : Fin m) (F : Family A u)

def facts := Value.vec k fun j ↦
  .pair (.bit (decide (A.meets u j))) (.pair (.mask (A.away u j)) (F j).raw)

def rows (B : Matrix (Fin a) (Fin n) Bin) :=
  Matrix.of fun t ↦ observe A u F (B t)

theorem span_rows (B : Matrix (Fin a) (Fin n) Bin) :
    space (rows A u F B) = seen A u F (space B) := by
  rw [seen,space,space,Submodule.map_span,← Set.range_comp]
  rfl

private theorem observe_append (x : Fin n → Bin) :
    let t := fun (i : Fin 3) j ↦ localRead A u F j x i
    Fin.append (fun i ↦ if i ∈ native A u then x i else 0)
      (Fin.append (t 0) (Fin.append (t 1) (t 2))) = observe A u F x := by
  intro t
  funext i
  rcases sites i with ⟨a,rfl⟩|⟨j,l,rfl⟩
  · rw [observe_native]
    exact Fin.append_left ..
  have h := congrFun (observe_port A u F x j) l
  refine Eq.trans ?_ h.symm
  fin_cases l <;> simp [slot,t,Fin.append_left,Fin.append_right]
  rw [show j.addNat k = Fin.natAdd k j by ext; simp [Nat.add_comm],Fin.append_right]

end

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m k a : Ω → ℕ}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)}
    {F : ∀ i, Family (A i) (u i)} {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) Bin}

private theorem append {x : ∀ i, Fin (n i) → Bin} {y : ∀ i, Fin (k i) → Bin}
    (left : SP E (fun i ↦ vector (x i))) (right : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (Fin.append (x i) (y i))) :=
  Run.concat (U := fun _ ↦ Bin) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := y) left right

private theorem select {x : ∀ i, Fin (n i) → Bin} {X : ∀ i, Finset (Fin (n i))}
    (row : SP E (fun i ↦ vector (x i))) (mask : SP E (fun i ↦ .mask (X i))) :
    SP E (fun i ↦ vector (x i ∘ (X i).orderEmbOfFin rfl)) := by
  have ids := mask.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  refine mask.card.vec fun _ l j ↦ ?_
  have idx := (ids.pull l).get (i := fun i ↦ i.2) j
  exact (row.pull l).get (i := fun i ↦ (X i.1).orderEmbOfFin rfl i.2) idx

private theorem portCode {x : ∀ i, Fin (n i) → Bin} (j : Fin 3)
    (data : SP E (fun i ↦ facts (A i) (u i) (F i))) (row : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (fun t ↦ localRead (A i) (u i) (F i) t (x i) j)) := by
  refine data.len.vec fun _ l edge ↦ ?_
  have h := (data.pull l).get (i := fun i ↦ i.2) edge
  let X := fun i : Steps k ↦ (A i.1).away (u i.1) i.2
  have cut := select (Ω := Steps k) (x := fun i ↦ x i.1) (X := X) (row.pull l) h.snd.fst
  have bit := Tables.readingCode (Ω := Steps k) (F := fun i ↦ F i.1 i.2) j h.snd.snd cut
  refine (h.fst.conj bit).iff fun i ↦ ?_
  by_cases hit : (A i.1).meets (u i.1) i.2
  · simp only [localRead,hit,ite_true,true_and]
    rfl
  simp [localRead,hit]

private theorem observeCode {x : ∀ i, Fin (n i) → Bin}
    (data : SP E (fun i ↦ facts (A i) (u i) (F i)))
    (mask : SP E (fun i ↦ .mask (native (A i) (u i))))
    (row : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (observe (A i) (u i) (F i) (x i))) := by
  have nat : SP E (fun i ↦ vector fun j ↦ if j ∈ native (A i) (u i) then x i j else 0) := by
    refine row.len.vec fun _ l idx ↦ ?_
    refine (((mask.pull l).mem idx).conj ((row.pull l).get (i := fun i ↦ i.2) idx)).iff fun i ↦ ?_
    by_cases hi : i.2 ∈ native (A i.1) (u i.1) <;> simp [hi]
  have p := fun j ↦ portCode (A := A) (u := u) (F := F) j data row
  exact (append nat (append (p 0) (append (p 1) (p 2)))).congr fun i ↦
    congrArg vector (observe_append _ _ _ _)

theorem centerCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ facts (A i) (u i) (F i)))
    (mask : Binary src (fun i ↦ .mask (native (A i) (u i))))
    (mat : Binary src (fun i ↦ matrix (B i))) :
    Binary src (fun i ↦ SignTable.source (rows (A i) (u i) (F i) (B i))) := by
  have dim : Binary src (fun i ↦ .idx (n i + (k i + (k i + k i)))) :=
    Binary.map seed (mask.pair data) fun _ d ↦
      d.fst.len.add (d.snd.len.add (d.snd.len.add d.snd.len))
  have t : Binary src (fun i ↦ matrix (rows (A i) (u i) (F i) (B i))) := by
    refine Binary.map seed (data.pair (mask.pair mat)) fun _ h ↦ h.snd.snd.len.vec fun _ l j ↦ ?_
    exact observeCode (Ω := Steps a) (A := fun i ↦ A i.1) (u := fun i ↦ u i.1)
      (F := fun i ↦ F i.1) (x := fun i ↦ B i.1 i.2) (h.fst.pull l) (h.snd.fst.pull l)
      ((h.snd.snd.pull l).get (i := fun i ↦ i.2) j)
  exact seed.pair (dim.pair t)

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
