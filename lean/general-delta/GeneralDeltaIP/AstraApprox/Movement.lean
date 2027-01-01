import GeneralDeltaIP.AstraApprox.Turn

/-! # Theorem B. Updating one path without enlarging the coefficients. -/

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

def onLeft {n : ℕ} (s : Position n) (X : Finset (Fin s.m)) (j : Fin n) :=
  j ∈ X.image s.live

def advance {u : Request} {s : Position u.n} (j : Fin u.n) : Turn u s → Position u.n
  | .stop .. => s
  | .split X p q h => if onLeft s X j then s.child X p h.proper.1 else s.child Xᶜ q h.proper.2

theorem onLeftCode {j : ∀ i, Fin (n i)} (pos : SP E (fun i ↦ (s i).encode))
    (mask : SP E (fun i ↦ .mask (X i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (onLeft (s i) (X i) (j i)))) := by
  refine (mask.len.any (R := fun i k ↦ k ∈ X i ∧ (s i).live k = j i) ?_).iff
    fun i ↦ mem_image.symm
  intro _ t k
  have row := (pos.fst.pull t).get (i := fun i ↦ i.2) k
  exact ((mask.pull t).mem k).conj ((row.eq (idx.pull t)).iff fun _ ↦ Fin.ext_iff.symm)

theorem imageCode (pos : SP E (fun i ↦ (s i).encode)) (mask : SP E (fun i ↦ .mask (X i))) :
    SP E (fun i ↦ .mask ((X i).image (s i).live)) := by
  refine pos.snd.len.mask fun _ t k ↦ ?_
  exact (onLeftCode (Ω := Steps n) (j := fun i ↦ i.2) (s := fun i ↦ s i.1) (X := fun i ↦ X i.1)
    (pos.pull t) (mask.pull t) k).iff fun _ ↦ Iff.rfl

theorem childCode (pos : SP E (fun i ↦ (s i).encode)) (mask : SP E (fun i ↦ .mask (X i)))
    (pin : SP E (fun i ↦ .bit (p i))) (h : ∀ i, 0 < (X i).card) :
    SP E (fun i ↦ ((s i).child (X i) (p i) (h i)).encode) := by
  have ids := mask.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  have live : SP E (fun i ↦ points ((s i).live ∘ (X i).orderEmbOfFin rfl)) := by
    refine mask.card.vec fun _ t k ↦ ?_
    exact (pos.fst.pull t).get (i := fun i ↦ (X i.1).orderEmbOfFin rfl i.2)
      ((ids.pull t).get (i := fun i ↦ i.2) k)
  have other : SP E (fun i ↦ .mask (X i)ᶜ) :=
    mask.len.mask fun _ t k ↦ ((mask.pull t).mem k).neg.iff fun _ ↦ Finset.mem_compl.symm
  have kept : SP E (fun i ↦ .mask ((s i).remaining (X i) (p i))) := by
    have del := imageCode (s := s) (X := fun i ↦ (X i)ᶜ) pos other
    refine pos.snd.len.mask fun _ t k ↦ ?_
    refine ((pos.snd.pull t).mem k).conj
      (((Hub.bitTest pin).pull t).imp ((del.pull t).mem k).neg) |>.iff fun i ↦ ?_
    cases p i.1 <;> simp [Position.remaining]
  exact live.both kept

theorem advanceCode {u : Ω → Request} {s : ∀ i, Position (u i).n} {j : ∀ i, Fin (u i).n}
    {t : ∀ i, Turn (u i) (s i)}
    (pos : SP E (fun i ↦ (s i).encode)) (idx : SP E (fun i ↦ .idx (j i).val))
    (act : SP E (fun i ↦ (t i).encode)) :
    SP E (fun i ↦ (advance (j i) (t i)).encode) := by
  have shape (i) : ∃ flag v, (t i).encode = .pair (.bit flag) v ∧
      (flag → ∃ X p q h, t i = .split X p q h) ∧
      (¬flag → advance (j i) (t i) = s i) := by
    cases t i with
    | stop z h => exact ⟨false,z,rfl,by simp,fun _ ↦ rfl⟩
    | split X p q h => exact ⟨true,_,rfl,fun _ ↦ ⟨X,p,q,h,rfl⟩,by simp⟩
  choose flag v eq work done using shape
  have data := act.congr eq
  apply (Hub.bitTest data.fst).branchOn
  · intro F l
    let Ω' := {i // flag i}
    let s' (i : Ω') := s i.val
    choose X p q h shape using fun i : Ω' ↦ work i.val i.property
    have en (i : Ω') : v i.val = .pair (.mask (X i)) (.pair (.bit (p i)) (.bit (q i))) := by
      have e := eq i.val
      rw [shape] at e
      exact (Value.pair.inj e).2.symm
    have tab := (data.snd.pull l).congr en
    have other : SP F (fun i ↦ .mask (X i)ᶜ) := tab.fst.len.mask fun _ d k ↦
      ((tab.fst.pull d).mem k).neg.iff fun _ ↦ mem_compl.symm
    have a := childCode (s := s') (X := X) (p := p) (pos.pull l) tab.fst tab.snd.fst
      (fun i ↦ (h i).proper.1)
    have b := childCode (s := s') (X := fun i ↦ (X i)ᶜ) (p := q) (pos.pull l) other tab.snd.snd
      (fun i ↦ (h i).proper.2)
    have test := onLeftCode (s := s') (X := X) (j := fun i ↦ j i.val) (pos.pull l) tab.fst (idx.pull l)
    refine (test.ite a b).congr fun i ↦ ?_
    rw [shape,advance]
    split <;> rfl
  intro _ l
  exact (pos.pull l).congr fun i ↦ congrArg Position.encode (done i.val i.property).symm

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
