import GeneralDeltaIP.FlowSearch.Retrieve

/-! # Board search by chain pricing and path retrieval -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP TrimodularIP.Margin Certificates

namespace Search

variable {G : Type} [AddCommGroup G] {g : ℕ} {Ω : Type} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {m : Ω → ℕ}
  {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word}

omit [AddCommGroup G] in
theorem readWord {L : ∀ i, List (Fin (m i))}
    (data : SP F (fun i ↦ (J i).input e))
    (key : SP F (fun i ↦ (J i).keys (d i)))
    (offers : SP F (fun i ↦ .vec (m i) fun j ↦ (w i j).data e))
    (path : SP F (fun i ↦ .vec (L i).length fun j ↦ .idx ((L i).get j).val)) :
    SP F (fun i ↦ (J i).keys ((J i).overlay (d i) (retrieve (w i) (L i)))) := by
  refine key.len.vec fun _ l k ↦ ?_
  have size := ((data.fst.snd.pull l).get (i := fun i ↦ i.2) k).len
  have base := (data.snd.fst.pull l).get (i := fun i ↦ i.2) k
  have old := (key.pull l).get (i := fun i ↦ i.2) k
  have new := readOne (L := fun i : Steps (fun i ↦ (J i).s) ↦ L i.1)
    (k := fun i ↦ i.2) size base (offers.pull l) (path.pull l) k
  exact ((old.eqFin base).ite new old).congr fun i ↦ by
    simp [overlay,apply_ite Fin.val,apply_ite Value.idx]

end Search

theorem boardSearch : BoardSearch := by
  intro solve G _ g e Ω src J m w d hs hj hd start stop offers ranked
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have bids := bitData_iff.mp offers
  have endpoints := (bitData_iff.mp start).pair (bitData_iff.mp stop)
  have chain := Binary.map seed (endpoints.pair bids) fun _ h ↦
    Search.chainInput h.fst.fst h.fst.snd h.snd
  obtain ⟨yes,L,p,ok⟩ := solve (D := fun i ↦ board (w i) (d i)) hs chain.finish ranked
  refine ⟨yes,L,bitData_iff.mpr ?_,ok⟩
  have path := bitData_iff.mp p
  have words := Binary.map seed (((bitData_iff.mp hj).pair (bitData_iff.mp hd)).pair
    (bids.pair path.snd)) fun _ h ↦
      Search.readWord (L := L) h.fst.fst h.fst.snd h.snd.fst h.snd.snd
  exact path.fst.pair words

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
