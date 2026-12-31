import GeneralDeltaChallenges.PacketBarrier
import GeneralDeltaIP.PiercingOne.Results

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Function
open scoped Classical

private theorem increasing {I P : Type} [LinearOrder P] (D : Finset I) (f : I → P)
    (inj : Set.InjOn f D) {s : ℕ} (le : s ≤ D.card) :
    ∃ e : Fin s → I, (∀ i, e i ∈ D) ∧ StrictMono (f ∘ e) := by
  let E := D.image f
  have card : E.card = D.card := card_image_iff.mpr inj
  let g := E.orderEmbOfFin card
  have pick (i : Fin s) : ∃ u ∈ D, f u = g (Fin.castLE le i) :=
    mem_image.mp (E.orderEmbOfFin_mem card _)
  choose e he eq using pick
  refine ⟨e, he, ?_⟩
  intro i j lt
  simp only [comp_apply, eq]
  exact g.strictMono lt

theorem endpointHits : EndpointHits := by
  intro P _ _ D t valid no
  obtain ⟨R, sub, sep, hit⟩ := Piercing.earliest Prod.fst Prod.snd D.toFinset
    (fun i hi ↦ valid i (Set.mem_toFinset.mp hi))
  have good (i) (hi : i ∈ R) := valid i (Set.mem_toFinset.mp (sub hi))
  have inj : Set.InjOn Prod.fst (R : Set (P × P)) := by
    intro i hi j hj eq
    by_contra ne
    exact Set.disjoint_left.mp (sep hi hj ne)
      (Set.left_mem_Icc.mpr (good i hi)) (by rw [eq]; exact Set.left_mem_Icc.mpr (good j hj))
  have small : R.card ≤ t := by
    by_contra! large
    obtain ⟨e, mem, inc⟩ := increasing R Prod.fst inj large.le
    apply no
    refine ⟨e, fun i ↦ Set.mem_toFinset.mp (sub (mem i)), ?_⟩
    intro i j lt
    have diff : e i ≠ e j := fun eq ↦ lt.ne (inc.injective (congrArg Prod.fst eq))
    apply lt_of_not_ge
    intro le
    exact Set.disjoint_left.mp (sep (mem i) (mem j) diff)
      ⟨(inc lt).le, le⟩ (Set.left_mem_Icc.mpr (good _ (mem j)))
  refine ⟨Prod.snd '' (R : Set (P × P)), le_trans Set.ncard_image_le ?_, ?_⟩
  · simpa using small
  · intro i hi
    obtain ⟨j, hj, h⟩ := hit i (Set.mem_toFinset.mpr hi)
    exact ⟨j.2, ⟨j, hj, rfl⟩, h⟩

theorem reindex : Reindex := by
  intro R C S T K n k m s A L p x b fam le
  obtain ⟨e, _, inc⟩ := increasing univ (start L p x) fam.first.injOn
    (show s ≤ (univ : Finset (Fin k)).card by simpa using le)
  have inj : Injective e := fun _ _ eq ↦ inc.injective (congrArg (start L p x) eq)
  refine ⟨e, inj, ?_, inc⟩
  exact {
    visit := fun i j ↦ fam.visit i (e j)
    separate := fun i j ne ↦ fam.separate (e i) (e j) (inj.ne ne)
    first := fam.first.comp inj
    last := fam.last.comp inj
    cross := fun i j ↦ fam.cross (e i) (e j)
    spans := fun u i j ne ↦ fam.spans u (e i) (e j) (inj.ne ne) }

end GroupOptimization.GeneralDeltaIP.Packet
