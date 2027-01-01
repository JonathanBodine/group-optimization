import GeneralDeltaIP.Paper6.ArityPortCode

/-! # Reading all named star edges in the coefficient graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

theorem starIff {m : ℕ} {j : Fin m} {i : Fin (links m)} :
    (Number.tail m i = j.castSucc ∧ Number.head m i = Fin.last m) ↔
      i = arc m (Local.star j) := by
  constructor
  · intro h
    exact ((arc m).symm_apply_eq.mp (Subtype.ext (Prod.ext h.1 h.2)))
  rintro rfl
  simp [Number.tail,Number.head,Local.star]

theorem starCode {j : ∀ i, Fin (m i)} (size : SP E (fun i ↦ .idx (m i)))
    (pos : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (arc (m i) (Local.star (j i))).val) := by
  let f (i : Ω) := arc (m i) (Local.star (j i))
  have ok (i : Ω) : ∃ p, p = f i := ⟨_,rfl⟩
  refine ((pairsCode size).card.selectIndex (R := fun i p ↦ p = f i) ok ?_).congr ?_
  · intro D l q
    obtain ⟨a,b⟩ := endsCode (j := fun i ↦ i.2) (size.pull l) q
    have t : SP D (fun i ↦ .idx (j i.1).castSucc.val) := pos.pull l
    have r : SP D (fun i ↦ .idx (Fin.last (m i.1)).val) := size.pull l
    exact ((a.eqFin t).conj (b.eqFin r)).iff fun _ ↦ starIff
  intro i
  exact congrArg (fun a ↦ Value.idx (a : Fin (links (m i))).val) (pick_spec (ok i))

theorem starArray {R : ∀ i, Profile (B i) (v i)}
    {u w : ∀ i, Draw.End (Number.count (m i) (n i)) (v i)}
    (arg : SP E (fun i ↦ profile (R i)))
    (x : SP E (fun i ↦ points (u i))) (y : SP E (fun i ↦ points (w i)))
    (md : SP E (fun i ↦ .idx (m i))) (nd : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ points ((R i).endpt (u i) (w i) ∘ Local.star)) := by
  refine md.vec fun D l j ↦ ?_
  have k := (nd.pull l).add (starCode (j := fun i ↦ i.2) (md.pull l) j)
  have pos : SP D (fun i : Steps m ↦ .idx
      (names (m i.1) (n i.1) (Input.anchor (n i.1) (Local.star i.2))).val) := by
    refine k.congr fun i ↦ ?_
    rw [Number.anchor]
    rfl
  exact endCode (Ω := Steps m) (E := D) (B := fun i ↦ B i.1) (R := fun i ↦ R i.1) (b := fun i ↦ Local.star i.2)
    (u := fun i ↦ u i.1) (w := fun i ↦ w i.1) (arg.pull l) (x.pull l) (y.pull l) pos

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
