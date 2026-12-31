import GeneralDeltaIP.FarmRound.CodeHeights
import GeneralDeltaIP.BidCode.Input
import GeneralDeltaIP.CubicBonus.Results

/-! # Building the eight selection results for a site and pricing its cubic table -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin Stable
open scoped Classical

variable {select : Site.Selector} {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
  {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (s i)}

private theorem bundle {α : Type} (S : Finset α) {v : α → Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (all : ∀ b, Binary src (v b)) :
    ∃ z : Ω → Value, Binary src z ∧ ∀ {E : Env Ω}, SP E z → ∀ b ∈ S, SP E (v b) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,seed,fun _ b h ↦ False.elim (Finset.notMem_empty b h)⟩
  | @insert a S _ ih =>
    obtain ⟨z,code,read⟩ := ih
    refine ⟨_,(all a).pair code,?_⟩
    intro E h b hb
    rcases Finset.mem_insert.mp hb with rfl | mem
    · exact h.fst
    exact read h.snd _ mem

theorem feeCode {E : Env Ω} (data : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ .rat (fee (F i))) := by
  have w : SP E (fun i ↦ .rats fun j ↦ (budget ((F i).site j).w : ℚ)) := by
    refine data.snd.fst.len.vector fun _ l j ↦ ?_
    have site := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
    exact Bid.budgetCode (w := fun i : Steps s ↦ ((F i.1).site i.2).w)
      site.snd.snd.snd.snd.snd
  have sum := w.sumQArray
  exact ((sum.addQ sum).addQ (Run.oneQ E)).congr fun _ ↦ by simp [fee,two_mul]

private theorem entryCode (sel : SelCode select)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : Binary src (fun i ↦ .integerVector (y i)))
    (key : Binary src (fun i ↦ .idx (j i).val)) (b : Cubic.Bits) :
    Binary src (fun i ↦ (entry (F i) select (y i) (j i) b).input) := by
  obtain ⟨site,path⟩ := fetch (F := F) seed data key
  have placed := placeCode (A := fun i ↦ (F i).path (j i)) seed path v
  have bits : Binary src (fun _ ↦ .mask (Clause.Tested.bits b)) := by
    refine Binary.map seed seed fun E _ ↦ Run.fixedVector fun i ↦ ?_
    by_cases h : i ∈ Clause.Tested.bits b
    · exact (Run.yes E).congr fun _ ↦ by simp [h]
    exact (Run.no E).congr fun _ ↦ by simp [h]
  have h := roundCode (b := fun _ ↦ b) seed placed bits
  exact bitData_iff.mp (sel (D := fun i ↦ (F i).site (j i))
    (h := fun i ↦ choice ((F i).path (j i)) (y i) b)
    (bitData_iff.mpr seed) (bitData_iff.mpr site) (bitData_iff.mpr h) (fun i ↦ ok i (j i)))

theorem weightsCode (sel : SelCode select)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : Binary src (fun i ↦ .integerVector (y i)))
    (key : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ .integerVector (Cubic.weights (curve (F i) select (y i) (j i)))) := by
  obtain ⟨z,code,read⟩ := bundle Finset.univ seed (entryCode (F := F) sel seed data ok v key)
  refine Binary.map seed (data.pair (key.pair code)) fun E h ↦ ?_
  have site := h.fst.snd.fst.get (i := j) h.snd.fst
  have w := site.snd.snd.snd.snd.snd
  have results (b) := read h.snd.snd b (Finset.mem_univ _)
  have scores : ∀ b, SP E (fun i ↦ .rat (raw (F i) select (y i) (j i) b)) :=
    fun b ↦ (w.dot (results b).snd).congr fun _ ↦ by simp [raw,dotProduct]
  have bonus := cubicBonusCode (D := fun i ↦ live (F i) select (y i) (j i))
    (fun b ↦ (results b).fst.holds.iff fun _ ↦ Iff.rfl) scores (feeCode (F := F) h.fst)
  exact Run.fixedVector bonus.2

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
