import GeneralDeltaIP.FarmRound.Mark
import GeneralDeltaIP.FarmRound.Code
import GeneralDeltaIP.LabelBranch.Labels

/-! # Computing the label of every candidate, including failed trials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {select : Site.Selector} {Ω : Type} {src : Ω → Value} {E : Env Ω} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i j, Fin ((F i).N j) → (L i).G}

theorem markCode {x : ∀ i, (F i).Word}
    (lab : SP E (fun i ↦ (L i).input))
    (labels : SP E (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)))
    (vals : SP E (fun i ↦ (F i).encode (x i))) :
    SP E (fun i ↦ .bit (decide (readGain (F i) (γ i) (x i) = (L i).r))) := by
  let g := fun i j ↦ ∑ u ∈ ones (x i j), γ i j u
  have terms : SP E (fun i ↦ .labels (L i).e (g i)) := by
    refine labels.len.vec fun _ l j ↦ ?_
    have h := (labels.pull l).get (i := fun i ↦ i.2) j
    have v := (vals.pull l).get (i := fun i ↦ i.2) j
    refine (lab.pull l).labellingGroup.labelSum h (X := fun i ↦ ones (x i.1 i.2)) ?_
    refine v.len.mask fun D u k ↦ ?_
    exact (((v.pull u).entry k).eqQ (Run.oneQ D)).iff fun i ↦ by simp [ones]
  have all : SP E (fun i ↦ .mask (univ : Finset (Fin (s i)))) := by
    refine labels.len.mask fun D _ _ ↦ ?_
    exact ((Run.zeroQ D).eqQ (Run.zeroQ D)).iff fun i ↦ by simp
  have total := lab.labellingGroup.labelSum terms all
  have test := total.eqFin (i := fun i ↦ (L i).e.symm (readGain (F i) (γ i) (x i)))
    (j := fun i ↦ (L i).e.symm (L i).r) lab.snd.snd
  exact test.iff fun i ↦ by simp

theorem maskCode {S : ∀ i, Finset (Fin (n i))}
    (w : Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    BitData src (fun i ↦ .mask (Tested.bits (decideSet (S i)))) := by
  simp_rw [bits_decide]
  simp_rw [bits_mask] at w
  exact bitData_iff.mpr w

theorem tests (sel : SelCode select)
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (data : BitData src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : BitData src (fun i ↦ .integerVector (y i)))
    (lab : BitData src (fun i ↦ (L i).input))
    (labels : BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j))) :
    Stable.Polynomial.Tests src (fun i ↦ passes (F i) select (y i) (γ i) (L i).r) := by
  let U := Σ i, Finset (Fin (n i))
  have key := Binary.arg (fun i : U ↦ src i.1) (fun i ↦ (Numbering.fin (n i.1)).bits i.2)
  have base := key.fst.seq ((bitData_iff.mp seed).pull Sigma.fst)
  have x := (wordCode (F := fun i : U ↦ F i.1) (y := fun i ↦ y i.1)
    (b := fun i ↦ decideSet i.2) sel (bitData_iff.mpr base)
    (bitData_iff.mpr (key.fst.seq ((bitData_iff.mp data).pull Sigma.fst))) (fun i ↦ ok i.1)
    (bitData_iff.mpr (key.fst.seq ((bitData_iff.mp v).pull Sigma.fst))) (maskCode key.snd)).1
  have l := key.fst.seq ((bitData_iff.mp lab).pull Sigma.fst)
  have a := key.fst.seq ((bitData_iff.mp labels).pull Sigma.fst)
  refine bitData_iff.mpr (Binary.map base (l.pair (a.pair (bitData_iff.mp x))) fun _ h ↦ ?_)
  exact markCode (F := fun i : U ↦ F i.1) (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (x := fun i ↦ word (F i.1) select (y i.1) (decideSet i.2))
    h.fst h.snd.fst h.snd.snd

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
