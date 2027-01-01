import GeneralDeltaIP.Paper1.Decode
import GeneralDeltaIP.Narrow.Strong
import GeneralDeltaIP.Replication.Spectrum

/-! # From a binary pricing program to arbitrary labelled affine boxes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

open TrimodularIP.Program Lattice.Bits Pricing Replication
open scoped Classical

variable {D g a : ℕ} {Ω : Type*} {E : Env Ω}

namespace Local

variable {J : Center.Data} {K : Ω → Center.Data} {F : ∀ i, Cut (K i) D}

theorem Cut.eligible (f : Cut J D) (h : Ready D g J) (near : d₂ (Cap.rowSpace J.sys.T) ≤ a) :
    Eligible D g a (replicate f.query f.widths) := by
  let π := label f.widths
  have onto : Function.Surjective π := label_surjective _
  have hj : Cap.Presents J.sys.T (Cap.rowSpace J.sys.T) := ⟨h.full,rfl⟩
  have hp := presents onto hj
  refine ⟨hp.1, ?_, ?_, h.small, replicate_pins f.query f.widths, fun _ ↦ rfl⟩
  · change Cap.AtMost (Cap.rowSpace (J.sys.T.submatrix id π)) D
    rw [hp.2, atMost_copies_iff onto]
    exact h.cap
  · change d₂ (Cap.rowSpace (J.sys.T.submatrix id π)) ≤ a
    rw [hp.2, d₂_copies onto]
    exact near

theorem Cut.time (sz : Time E.N (fun i ↦ (K i).size)) :
    Time E.N (fun i ↦ (replicate (F i).query (F i).widths).size) := by
  have n : Time E.N (fun i ↦ (K i).n) := sz.mono fun i ↦ by unfold Center.Data.size; omega
  have p : Time E.N (fun i ↦ (K i).p) := sz.mono fun i ↦ by unfold Center.Data.size; omega
  have m : Time E.N (fun i ↦ (K i).L.m) := sz.mono fun i ↦ by unfold Center.Data.size; omega
  have w := (((Small.const 2).mul n).mul m).mul (.const D)
  exact ((p.add (n.mul ((Small.const 1).max w))).add m).mono fun i ↦
    replicate_size (K := (F i).query) le_rfl (F i).width_le

theorem bounded (solve : NarrowAt D g a) (seed : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (K i).input)) (sz : Time E.N (fun i ↦ (K i).size))
    (h : ∀ i, Ready D g (K i)) (near : ∀ i, d₂ (Cap.rowSpace (K i).sys.T) ≤ a)
    (f : Act E (fun i ↦ (F i).input)) (le : ∀ i, (F i).lo ≤ (F i).hi) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (K i).problem.Correct z := by
  have w := mapAct seed (arg.pair f) fun _ u ↦ Cut.widthsCode (F := F) u.fst u.snd
  have q := computeAct seed (arg.pair f) fun _ s u ↦ Cut.queryCode (F := F) s u.fst u.snd
  have b := replicateAct (J := fun i ↦ (F i).query) (w := fun i ↦ (F i).widths) seed w q
  obtain ⟨y,hy,res⟩ := solve.execute (J := fun i ↦ replicate (F i).query (F i).widths) b
    (Cut.time (F := F) sz) (fun i ↦ (F i).eligible (h i) (near i))
  choose z he hz using res
  have ans := recoverAct (w := fun i ↦ (F i).widths) (a := z) seed w (actCongr hy he)
  have ok := fun i ↦ correct_recover ((F i).window (le i)) (z i) (hz i)
  have out := mapAct seed (arg.pair (f.pair ans)) fun _ t ↦
    Cut.finishCode (F := F) (z := fun i ↦ recover (F i).widths (z i))
      t.fst t.snd.fst t.snd.snd ok
  exact ⟨_,out,fun i ↦ ⟨_,rfl,(F i).restore _ (ok i)⟩⟩

theorem run (solve : NarrowAt D g a) (seed : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (K i).input)) (sz : Time E.N (fun i ↦ (K i).size))
    (h : ∀ i, Ready D g (K i)) (near : ∀ i, d₂ (Cap.rowSpace (K i).sys.T) ≤ a) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (K i).problem.Correct z := by
  obtain ⟨y,hy,ok⟩ := execute seed arg sz h
  choose a' l u he valid keeps using ok
  let f : ∀ i, Cut (K i) D := fun i ↦ ⟨a' i, l i, u i, valid i, keeps i⟩
  have b : Act E (fun i ↦ (f i).input) := actCongr hy he
  let C := fun i ↦ (f i).lo ≤ (f i).hi
  have test := mapAct seed (arg.pair b) fun _ x ↦ Cut.testCode (F := f) x.fst x.snd
  refine branchAct (C := C) test ?_ ?_
  · exact bounded (F := fun i : {i // C i} ↦ f i.1) solve (actOn seed C) (actOn arg C)
      (sz.pull Subtype.val) (fun i ↦ h i.1) (fun i ↦ near i.1) (actOn b C) (fun i ↦ i.2)
  have no := (actOn seed.fst (fun i ↦ ¬ C i)).bool false
  exact ⟨_,no.pair no,fun i ↦ ⟨.infeasible,rfl,(f i.1).empty i.2⟩⟩

end Local

namespace Box

variable {I : Ω → Box}

theorem words {N : Ω → ℕ} (n : Time N (fun i ↦ (I i).N)) (h : ∀ i, (I i).Promised D g) :
    Time N (fun i ↦ (I i).input.words) := by
  let aux : Ω → Center.Data := fun i ↦ ⟨(I i).N, (I i).N, (I i).L,
    ⟨0, (I i).c, (I i).lower, (I i).upper⟩, (I i).a⟩
  have m : Time N (fun i ↦ (aux i).size) :=
    ((n.add n).add (.const g)).mono fun i ↦ Nat.add_le_add le_rfl (h i).2.2
  obtain ⟨k,t⟩ := centerInputWords
  have time : Time N (fun i ↦ (aux i).input.words) :=
    ((m.add (.const 2)).pow k).mono fun i ↦ by simpa using t (aux i) 0 trivial
  refine (time.add (.const 12)).mono fun i ↦ ?_
  have r : (I i).r ≤ (I i).N := by
    have e := (promise (h i)).1
    change (overQ (I i).A).rank = (I i).r at e
    exact e.symm.trans_le ((rank_le_card_height _).trans_eq (Fintype.card_fin _))
  simp only [aux, input, Center.Data.input, Value.integerMatrix, Value.integerVector,
    Value.words, Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_add, Nat.mul_one]
  have := Nat.mul_le_mul_left (I i).N r
  omega

theorem solveAt (solver : NarrowAt D g a)
    (near : ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L D → d₂ L ≤ a) :
    BoxSolverAt D g := by
  let S := {I : Box // I.Promised D g}
  let B := fun i : S ↦ i.val
  let M := fun i : S ↦ i.val.N
  let src := fun i : S ↦ i.val.input
  have n : Time M M := Small.base
  have len := words (I := B) (D := D) (g := g) n fun i ↦ i.2
  let W := make M src len
  have arg : Act W src := Act.arg _ rfl
  let K := fun i : S ↦ data i.property
  have sz : Time W.N (fun i ↦ (K i).size) :=
    ((n.add n).add (.const g)).mono fun i ↦ Nat.add_le_add
      (Nat.add_le_add (Nat.sub_le ..) le_rfl) i.property.2.2
  obtain ⟨_,out,ok⟩ := Local.run (K := K) solver arg.fst
    (dataAct (I := B) (D := D) (g := g) (fun i ↦ i.2) arg) sz
    (fun i ↦ ready i.2) (fun i ↦ near _ (ready i.2).cap)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := M) (src := src) (h := len)
    (accept := fun i y ↦ ∃ a, y = .ipAnswer a ∧ (B i).Correct a) out (fun i ↦ by
      obtain ⟨z,he,hz⟩ := ok i
      exact ⟨z,he,correct i.2 z hz⟩)
  exact ⟨q,d,e,fun I h ↦ run ⟨I,h⟩⟩

end Box

end GroupOptimization.GeneralDeltaIP.Paper.S1
