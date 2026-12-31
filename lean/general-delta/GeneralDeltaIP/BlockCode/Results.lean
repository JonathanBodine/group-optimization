import GeneralDeltaIP.PairPricing.Branch
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import TrimodularIP.SearchCode.Binary

/-! # Encoding both requests of a product branch

The left factor asks for the chosen group element. The right factor
uses subtraction in the common table to compute the complementary
target. The cost and column labels stay unchanged, with coordinates
outside the chosen factor pinned to zero at both box endpoints.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {A : ∀ i, Duo (J i).n} {I : ∀ i, Box (J i).n}
    {c : ∀ i, Fin (J i).n → ℤ} {u : ∀ i d, Fin ((A i).part d).h → ℤ}
    {j : ∀ i, Fin (J i).L.m}

private theorem aimCode {E : Env Ω}
    (labels : SP E (fun i ↦ (J i).L.input)) (idx : SP E (fun i ↦ .idx (j i).val)) (d : Bool) :
    SP E (fun i ↦ .groupIndex (J i).L.e (aim (J i) (j i) d)) := by
  have chosen : SP E (fun i ↦ .element (J i).L.e ((J i).L.e (j i))) :=
    idx.congr fun _ ↦ by simp [Value.element]
  cases d with
  | false => exact chosen
  | true =>
    exact labels.labellingGroup.groupSub (a := fun i ↦ (J i).L.r)
      (b := fun i ↦ (J i).L.e (j i)) labels.snd.snd chosen

private theorem keepCode {E : Env Ω} {v : ∀ i, Fin (J i).n → ℤ}
    (side : SP E (fun i ↦ .vec (J i).n fun k ↦ .bit ((A i).side k)))
    (data : SP E (fun i ↦ .integerVector (v i))) (d : Bool) :
    SP E (fun i ↦ .integerVector ((A i).keep d (v i))) := by
  refine data.len.vector fun F l k ↦ ?_
  have test := (side.pull l).get (i := fun i ↦ i.2) k
  have entry := (data.pull l).entry k
  cases d with
  | false =>
    exact (test.falsity.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : (A i.1).side i.2 <;> simp [keep, h]
  | true =>
    exact (test.holds.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : (A i.1).side i.2 <;> simp [keep, h]

theorem requestCode (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) (d : Bool) :
    Binary src (fun i ↦ (request (J i) (A i) (u i) (j i) d).input
      ((A i).box d (I i)) (c i)) := by
  have block : Binary src (fun i ↦ ((A i).part d).input) := by
    cases d
    · exact parts.snd.fst
    exact parts.snd.snd
  have labels := arg.snd.snd.snd.fst
  have query := arg.snd.snd.snd.snd
  have aimIdx := Binary.map arg.fst (labels.pair idx) fun _ h ↦
    aimCode (J := J) (j := j) h.fst h.snd d
  have masked (v : ∀ i, Fin (J i).n → ℤ) (data : Binary src (fun i ↦ .integerVector (v i))) :
      Binary src (fun i ↦ .integerVector ((A i).keep d (v i))) :=
    Binary.map arg.fst (parts.fst.pair data) fun _ h ↦
      keepCode (J := J) (A := A) (v := v) h.fst h.snd d
  have lo := masked (fun i ↦ (I i).lower) query.fst.fst
  have hi := masked (fun i ↦ (I i).upper) query.fst.snd
  have table := labels.fst.pair (labels.snd.fst.pair aimIdx)
  exact arg.fst.pair ((block.fst.pair (target d)).pair
    (block.snd.pair (table.pair ((lo.pair hi).pair query.snd))))

end GroupOptimization.GeneralDeltaIP.Gain.Duo
