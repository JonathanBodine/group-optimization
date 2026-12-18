import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.BoxProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Startup
import GroupOptimization.Minimization.Seed.Choices

noncomputable section
namespace GroupOptimization.GroupSFM.Machine.Seed

open IP Polyhedra
variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {L : ∀ u, Labelling.{0} (n u)}

theorem labellingGroup (h : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ .group (L u).e) := by
  have table : SP E (fun u ↦ .vec (L u).m fun i ↦ .vec (L u).m fun j ↦
      .element (L u).e ((L u).e i + (L u).e j)) := h.fst
  refine Run.both (P := fun _ _ ↦ True) ?_ table
  let z := fun I : Ω ↦ ((L I).e.symm 0).val
  let s := fun (I : Ω) (k : ℕ) ↦ Value.idx (if z I < k then z I else 0)
  have hs : Storage E (fun u ↦ (L u).m) s (fun _ _ _ ↦ True) := by
    constructor
    · refine (table.len.words.pull Sigma.fst).mono fun i ↦ ?_
      have hz : z i.1 < (L i.1).m := ((L i.1).e.symm 0).isLt
      simp only [s,Value.words]
      split <;> omega
    · exact .const 0
  refine (table.len.fold (s := s) ?_ hs ?_).congr ?_
  · exact (Run.zero _).congr fun _ ↦ by simp [s]
  · intro D l hi state
    have row := (table.pull l).get (i := fun i ↦ i.2) hi
    have cell := row.get (i := fun i ↦ i.2) hi
    have hd := cell.eq hi
    have ok := hd.iff (B := fun i ↦ z i.1 = i.2.val) fun i ↦ by
      simp only [z, ← Fin.ext_iff, Equiv.symm_apply_eq]
      simp [eq_comm]
    refine (ok.ite hi state).congr fun i ↦ ?_
    simp only [s]
    split_ifs <;> congr 1 <;> omega
  · intro I
    have : z I < (L I).m := ((L I).e.symm 0).isLt
    exact congrArg Value.idx (ite_eq_left this)

end GroupOptimization.GroupSFM.Machine.Seed

namespace GroupOptimization.GroupConstrainedIP.Columns.Box

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine

variable {h : ℕ} {Φ : Poly}

def noCols (I : Box h Φ) := I.j = 0

instance : DecidablePred (@noCols h Φ) := fun I ↦ inferInstanceAs (Decidable (I.j = 0))

theorem emptyTable (I : Box h Φ) (he : I.noCols) (d : ℕ) :
    I.output d = .list id [.pair (.heights (0 : Vec ℤ I.j))
      (.pair (.heights (0 : Vec ℤ I.p)) (.element I.L.e 0))] := by
  have hz : I.positions d = [0] := by
    unfold noCols at he
    unfold positions Window.table
    rw [show List.finRange I.j = [] from by simp [he]]
    rfl
  unfold output
  rw [hz]
  refine Value.vec_eq rfl fun i j _ ↦ ?_
  rw [show i = ⟨0,by simp⟩ from Fin.eq_zero i,show j = ⟨0,by simp⟩ from Fin.eq_zero j]
  change Contribution.output I.L (I.entry 0) = _
  simp only [entry,Contribution.output,mulVec_zero,evaluate,Pi.zero_apply,zero_smul,Finset.sum_const_zero]
  rfl

theorem emptyProgram (d : ℕ) :
    Seed.SP ((@env h Φ).on noCols) (fun I ↦ I.val.output d) := by
  let E := (@env h Φ).on noCols
  have ha : Seed.SP E (fun I ↦ I.val.src) := Seed.Run.arg _
  have hw : Seed.SP E (fun I ↦ .heights (0 : Vec ℤ I.val.j)) := by
    refine ha.snd.snd.fst.congr fun I ↦ ?_
    apply Value.vec_eq rfl
    intro i
    have he : I.val.j = 0 := I.property
    have := i.isLt; omega
  have hz : Seed.SP E (fun I ↦ .heights (0 : Vec ℤ I.val.p)) := by
    have ends : Seed.SP E (fun I ↦ .ends fun _ : Fin I.val.p ↦ none) :=
      ha.snd.fst.snd.snd.fst
    refine ends.len.vec fun D l i ↦ ?_
    exact ((ends.pull l).get (i := fun u ↦ u.2) i).snd.congr fun _ ↦ by simp
  have hl : Seed.SP E (fun I ↦ I.val.L.input) := ha.snd.fst.fst
  have witness := hw.both (hz.both (Seed.labellingGroup hl).fst)
  refine (witness.singleton (e := fun _ ↦ id) (a := fun I ↦ Value.pair
    (.heights (0 : Vec ℤ I.val.j)) (.pair (.heights (0 : Vec ℤ I.val.p))
    (.element I.val.L.e 0)))).congr fun I ↦ ?_
  exact (I.val.emptyTable I.property d).symm

theorem initProgram :
    Seed.SP ((@env h Φ).on (fun I ↦ ¬ I.noCols))
      (fun I ↦ .pair (Seed.seed true) I.val.src) := by
  let E := (@env h Φ).on (fun I ↦ ¬ I.noCols)
  have ha : Seed.SP E (fun I ↦ I.val.src) := Seed.Run.arg _
  have cost : Seed.SP E (fun I ↦ .fractions I.val.c) := ha.snd.fst.snd.snd.snd.snd
  let i := fun I : {I : Box h Φ // ¬ I.noCols} ↦
    (⟨0,Nat.pos_of_ne_zero I.property⟩ : Fin I.val.j)
  have den := cost.snd.get (i := i) (Seed.Run.zero _)
  have nz (I : {I : Box h Φ // ¬ I.noCols}) : (I.val.c.den (i I) : ℚ) ≠ 0 := by
    exact_mod_cast (I.val.c.pos (i I)).ne'
  have unit : Seed.SP E (fun _ ↦ .rat 1) :=
    (den.divQ den nz).congr fun I ↦ by rw [div_self (nz I)]
  exact ((Seed.Run.one E).both unit).both ha

end GroupOptimization.GroupConstrainedIP.Columns.Box
