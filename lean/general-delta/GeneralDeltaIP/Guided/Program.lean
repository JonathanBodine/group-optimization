import GeneralDeltaIP.Guided.Budget

/-! # Executing guided pricing without a supplied seed

On the nonempty branch the first cost denominator provides the unit.
For an empty objective we call the cap-one program on the original
equation instance, without evaluating any endpoint or price.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Pricing.Guided.Request

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

variable {Ω : Type*} {E : Env Ω} {D g k a : ℕ} {R : Ω → Request D g k a}

private theorem endpoints {n : Ω → ℕ} {v : ∀ i, Fin (n i) → Option ℤ}
    (h : SP E (fun i ↦ .ends (v i))) :
    SP E (fun i ↦ .integerVector (fun j ↦ (v i j).getD 0)) := by
  refine h.len.vector fun _ r hj ↦ ?_
  exact ((h.pull r).get (i := fun j ↦ j.2) hj).snd

theorem encode (seed : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (R i).input)) : Act E (fun i ↦ (R i).query) := by
  have eq := arg.fst.snd
  have ends := eq.snd.snd
  have lo := mapAct seed ends.fst fun _ h ↦ endpoints h
  have hi := mapAct seed ends.snd.fst fun _ h ↦ endpoints h
  exact seed.pair ((eq.fst.pair eq.snd.fst).pair
    (arg.snd.pair (arg.fst.fst.pair ((lo.pair hi).pair ends.snd.snd.fst))))

private theorem restore (seed : Act E (fun _ ↦ Seed.seed true)) {out : Ω → Value}
    (code : Act E out)
    (ok : ∀ i, (R i).comparison.optimal (R i).box (R i).J.c.num (out i)) :
    Computes E (fun i ↦ (R i).valid) := by
  choose t v he hv using fun i ↦ (R i).decode (ok i)
  refine ⟨_,?_,hv⟩
  exact mapAct seed (actCongr code he) fun F h ↦
    h.fst.both (h.fst.holds.ite ((Run.no F).both h.snd) h.snd)

theorem positive (solve : Gain.SuppliedAt D g k a)
    (arg : Act E (fun i ↦ (R i).input)) (size : Time E.N (fun i ↦ (R i).budget))
    (hn : ∀ i, 0 < (R i).J.n) : Computes E (fun i ↦ (R i).valid) := by
  have seed := seedOfFractions (w := fun i ↦ (R i).J.c) arg.fst.snd.snd.snd.snd.snd hn
  have data := encode (R := R) seed arg
  have width := (size.add (.const 3)).mono fun i ↦ (R i).query_width
  have time : Time E.N (fun i ↦ Gain.cost (R i).query) := (wordBound data).add width
  obtain ⟨q,d,e,run⟩ := solve
  obtain ⟨out,code,ok⟩ := subroutine data time fun i ↦
    run (R i).comparison (R i).promised (R i).box (R i).J.c.num
  exact restore (R := R) seed code ok

theorem execute (solve : Gain.SuppliedAt D g k a)
    (arg : Act E (fun i ↦ (R i).input)) (size : Time E.N (fun i ↦ (R i).budget)) :
    Computes E (fun i ↦ (R i).valid) := by
  let C := fun i ↦ (R i).J.n = 0
  refine branchAct (C := C) arg.fst.snd.snd.snd.snd.snd.fst.len.empty ?_ ?_
  · obtain ⟨q,d,e,run⟩ := uniformEquations g
    have dim : Time E.N (fun i ↦ (R i).J.size) := size.mono fun _ ↦ Nat.le_add_right ..
    exact subroutine (actOn arg.fst C) (dim.pull Subtype.val) fun i ↦
      run (R i.val).J (R i.val).ok.full ((R i.val).empty_cap i.property) (R i.val).ok.order
  exact positive (R := fun i : {i // ¬ C i} ↦ R i.val) solve
    (actOn arg (fun i ↦ ¬ C i)) (size.pull Subtype.val) (fun i ↦ Nat.pos_of_ne_zero i.property)

end GroupOptimization.GeneralDeltaIP.Pricing.Guided.Request
