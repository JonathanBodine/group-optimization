import GeneralDeltaIP.AstraTree.Words
import GeneralDeltaIP.AstraTree.Prepare
import GeneralDeltaIP.AstraTree.Light

/-! # Theorem 1.3. Labelled boxes along an unrooted tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset Paper.S1.Local

variable {I : RawBox} {g W C D k : ℕ} {a : LinearReply I.n} {l u : Vec ℤ I.n}
  {Ω : Type*} {E : Env Ω} {U : Ω → RawBox} {F : ∀ i, Range (U i)}


theorem decode {J : Ω → Box} {y : ∀ i, Option (J i).X} {b : ∀ i, LinearReply (J i).N}
    (a : SP E (fun i ↦ (b i).encode))
    (z : SP E (fun i ↦ Box.Plan.answer (J := J i) (y i))) :
    SP E (fun i ↦ .ipAnswer (reply (b i) (y i))) := by
  have r : SP E (fun i ↦ .pair (.bit (y i).isSome)
      (if (y i).isSome then .integerVector ((y i).getD 0) else .bit false)) :=
    z.congr fun i ↦ by cases y i <;> rfl
  apply r.fst.holds.branchOn
  · intro B h
    have v : SP B (fun i ↦ .integerVector ((y i.val).getD 0)) :=
      (r.snd.pull h).congr fun i ↦ ite_eq_left i.2
    refine (Cut.answerCode (a.pull h) v).congr fun i ↦ ?_
    have j := i.2
    cases e : y i.val with
    | some _ => rfl
    | none => simp [e] at j
  intro B h
  refine ((Run.no B).both (Run.no B)).congr fun i ↦ ?_
  have j := i.2
  cases e : y i.val with
  | some _ => simp [e] at j
  | none => rfl

theorem onTreesProof : onTrees := by
  intro D g k pos gpos
  let Ω := Instance D g k
  let I : Ω → RawBox := Instance.I
  let F : ∀ i, Range (I i) := Instance.F
  let W : Ω → ℕ := Instance.width
  let src : Ω → Value := Instance.src
  let N : Ω → ℕ := Instance.N
  have hw : Time N (fun i ↦ (src i).words) := Instance.words gpos
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  have input : Act E (fun i ↦ (I i).input) := arg.fst
  obtain ⟨_,z,h⟩ := prepare (F := F) input arg.snd.snd gpos (fun i ↦ i.size)
  choose a l u eq ok using h
  let U : Ω → Box := fun i ↦ box (I i) (l i) (u i)
  have b := actCongr z eq
  have t : Time E.N (fun i ↦ i.B) := Small.base.mono fun _ ↦ Nat.le_add_left _ _
  obtain ⟨_,v,hv⟩ := Box.Plan.execute (U := U) (P := Instance.P) (W := W) pos gpos
    (input.pair b.snd.snd) arg.snd.fst b.fst
    (fun i ↦ Tree.valid (J := U i) i.tree pos i.size (ok i).1) t
  choose y hy fine using hv
  have out : Act E (fun i ↦ .ipAnswer (reply (a i) (y i))) :=
    mapAct input.fst (b.snd.fst.pair (actCongr v hy)) fun _ e ↦
      decode (J := U) (y := y) (b := a) e.fst e.snd
  obtain ⟨p,d,e,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i z ↦ ∃ x, z = .ipAnswer x ∧ (I i).Correct x)
    out (fun i ↦ ⟨_,rfl,(ok i).2 _ (fine i)⟩)
  exact ⟨p,d,e,fun J T r m h ↦ run ⟨J,T,r,m,h⟩⟩

theorem alongTree : AlongTree := ⟨onTreesProof,Tree.lightCriterion⟩

end GroupOptimization.GeneralDeltaIP.Astra.Shore
