import GeneralDeltaIP.FlowTables.Offer
import GeneralDeltaIP.FlowTables.PathCode

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain
open TrimodularIP.Margin Certificates

namespace Model

variable {Ω : Type} {src : Ω → Value} {g q : ℕ} {J : Ω → Base} {t : Ω → ℕ}
  {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
  {U : ∀ i, Model (J i) (t i)}
  {E : Env Ω} {j : ∀ i, Fin (bids (J i).n)}
  {yes : Ω → Prop} {x : ∀ i, Tables.Pick (U i).T}

theorem wordCode (data : SP E (fun i ↦ (U i).input))
    (reply : SP E (fun i ↦ Tables.output (U i).T (yes i) (x i))) :
    SP E (fun i ↦ .integerVector ((U i).word (x i))) := by
  have keys := data.snd.snd.fst
  have words := data.snd.snd.snd
  refine keys.len.vector fun _ l j ↦ ?_
  simp only [word,Int.cast_sum]
  refine (keys.len.pull l).sumQ fun _ h i ↦ ?_
  have row := (keys.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have index := (reply.snd.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have block := (words.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have value := block.snd.get (i := fun i ↦ x i.1.1 i.2) index
  refine row.len.sumQ fun G e k ↦ ?_
  have pos := (row.pull e).get (i := fun i ↦ i.2) k
  have same := pos.eqFin (j.pull (e.trans h))
  exact (same.ite ((value.pull e).entry k) (Run.zeroQ G)).congr
    fun _ ↦ by simp [apply_ite Value.rat]

theorem capCode (n : SP E (fun i ↦ .idx (J i).n)) :
    SP E (fun i ↦ .idx (cap (J i).n)) :=
  n.mul ((Run.const E 3).mul ((Run.const E 2).mul n))

theorem one (solve : TablePricing) (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src (fun i ↦ (U i).input))
    (key : Binary src (fun i ↦ .idx (j i).val))
    (ord : ∀ i, (J i).L.m ≤ g)
    (v : ∀ i, Tables.Valid (U i).A (U i).T (q+1)) :
    ∃ (yes : Ω → Prop) (x : ∀ i, Tables.Pick (U i).T),
      Binary src (fun i ↦ (U i).report (yes i) (x i)) ∧
      ∀ i, Tables.answer (U i).A (U i).T ((U i).request (j i)) (J i).L.r (yes i) (x i) := by
  have menus : Binary src (fun i ↦ Tables.menus (U i).T (J i).L.e) := by
    refine Binary.map arg.fst data.snd.snd.snd fun _ h ↦ h.len.vec fun _ l i ↦ ?_
    exact ((h.pull l).get (i := fun i ↦ i.2) i).fst
  have demands : Binary src (fun i ↦ .integerVector ((U i).request (j i))) := by
    refine Binary.map arg.fst (data.pair key) fun _ h ↦ ?_
    have lim := capCode (J := J) h.fst.snd.fst.len
    have val := h.snd.castQ.subQ lim.castQ
    refine consCode (z := fun i ↦ Terrain.Sorted.Exc.coord (cap (J i).n) (j i))
      (x := fun i ↦ (U i).d) ?_ h.fst.fst
    exact val.congr fun i ↦ by simp [Terrain.Sorted.Exc.coord]
  obtain ⟨yes,x,reply,ha⟩ := solve (q+1) g (L := fun i ↦ (J i).L)
    (A := fun i ↦ (U i).A) (T := fun i ↦ (U i).T) (d := fun i ↦ (U i).request (j i))
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.snd.snd.fst)
    (bitData_iff.mpr data.snd.fst) (bitData_iff.mpr menus) (bitData_iff.mpr demands) ord v
  have out := bitData_iff.mp reply
  have w := Binary.map arg.fst (data.pair out) fun _ h ↦
    wordCode (U := U) (yes := yes) (x := x) h.fst h.snd
  have test := Duo.checkCode (J := J) (I := I) (c := c) (x := fun i ↦ (U i).word (x i)) arg w
  refine ⟨yes,x,?_,ha⟩
  refine Binary.map arg.fst (out.fst.pair (test.pair w)) fun E h ↦ ?_
  exact (h.fst.conj h.snd.fst).ite ((Run.yes E).both h.snd.snd) ((Run.no E).both (Run.no E))

end Model

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
