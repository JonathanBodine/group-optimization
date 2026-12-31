import GeneralDeltaIP.PathBundle.Results
import GeneralDeltaIP.PathBundleCombine.Results
import GeneralDeltaIP.PathBundleAnchor.Results
import GeneralDeltaIP.PathDecode.Results

/-! # An exact solver for prescribed positions relative to unknown bases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {r n m d : ℕ} {U : Matrix (Fin r) (Fin n) (ZMod 2)}
    {Z : Matrix (Fin r) (Fin m) (ZMod 2)} {c : Fin m → Fin d}
    {v : Fin d → Bits r} {X : Finset (Bits r)}

theorem openReply {y : Value} (h : PathTest.valid (combined U Z c) y) :
    ∃ z, y = .pair (.bit (decide (PathBundle.valid U Z c))) z ∧
      (PathBundle.valid U Z c → ∃ T X w, Places U Z c (anchors r d T) X ∧
        z = .pair (.pair (points T.tail) (points T.head)) w) := by
  rcases h with ⟨no,rfl⟩|⟨T,P,tree,eq,rfl⟩
  · have miss : ¬ PathBundle.valid U Z c := fun ok ↦ no (witness U Z c ok)
    exact ⟨_,by rw [decide_eq_false miss]; rfl, fun h ↦ (miss h).elim⟩
  obtain ⟨X,h⟩ := PathBundle.decode U Z c T P tree eq
  have ok : PathBundle.valid U Z c := ⟨_,_,h⟩
  exact ⟨_,by rw [decide_eq_true ok]; rfl, fun _ ↦ ⟨_,_,_,h,rfl⟩⟩

section

variable {Ω : Type} {src : Ω → Value} {r n m d : Ω → ℕ}
    {U : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {Z : ∀ i, Matrix (Fin (r i)) (Fin (m i)) (ZMod 2)}
    {c : ∀ i, Fin (m i) → Fin (d i)}

theorem code (arg : Binary src (fun i ↦ input (U i) (Z i) (c i))) :
    Procedure src (fun i ↦ reply (U i) (Z i) (c i)) := by
  have data := Binary.map arg.fst.fst arg fun _ h ↦ combineCode (U := U) (Z := Z) (c := c) h
  have rows : Binary src (fun i ↦ .idx (r i)) :=
    Binary.map arg.fst.fst arg.fst.snd.snd fun _ h ↦ h.len
  have extra := arg.snd.fst.snd
  have dim := (indexBound rows).add (indexBound extra)
  have mtime := indexBound arg.snd.fst.fst
  have bound := dim.add ((indexBound arg.fst.snd.fst).add (mtime.add mtime))
  obtain ⟨_,_,_,run⟩ := PathTest.realize
  obtain ⟨v,dat,ans⟩ := subroutine data bound fun i ↦ run (combined (U i) (Z i) (c i))
  choose z hz wit using fun i ↦ openReply (U := U i) (Z := Z i) (c := c i) (ans i)
  have raw := (show Binary src v from dat).congr hz
  refine Procedure.branch (C := fun i ↦ PathBundle.valid (U i) (Z i) (c i)) raw.fst ?_ ?_
  · choose T X w good enc using fun i : {i // PathBundle.valid (U i) (Z i) (c i)} ↦
      wit i.val i.property
    have edges := ((raw.snd.pull Subtype.val).congr enc).fst
    have out := Binary.map (arg.fst.fst.pull Subtype.val)
      (((rows.pair extra).pull Subtype.val).pair edges) fun _ h ↦
        anchorsCode (Ω := {i // PathBundle.valid (U i) (Z i) (c i)})
          (r := fun i ↦ r i.1) (d := fun i ↦ d i.1) (T := T) h.fst.fst h.fst.snd h.snd
    have yes : Binary src (fun _ ↦ .bit true) := Act.bool extra true
    exact ((yes.pull Subtype.val).pair out).result fun i ↦ .inr ⟨_,_,good i,rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool extra false
  exact ((no.pair no).pull Subtype.val).result fun i ↦ .inl ⟨i.property,rfl⟩

end

end GroupOptimization.GeneralDeltaIP.PathBundle
