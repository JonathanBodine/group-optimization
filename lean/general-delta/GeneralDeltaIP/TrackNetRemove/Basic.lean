import GeneralDeltaChallenges.TrackNetDetour
import GeneralDeltaIP.TrackNetOrder.Results

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Track
open scoped Classical

private theorem keepCluster {V : Type} {G G' : V → V → Prop} {F : Set V}
    (cl : cluster G F) (keep : ∀ x ∈ F, ∀ y ∈ F, G x y → G' x y) :
    cluster G' F := by
  intro x hx y hy
  refine ⟨hx, hy, ?_⟩
  have reach := (cl x hx y hy).2.2
  clear hy
  induction reach with
  | refl => exact .refl
  | tail _ edge ih =>
    exact .tail ih ⟨edge.1, edge.2.1, keep _ edge.1 _ edge.2.1 edge.2.2⟩

theorem removeTrack_of_trim (trim : Truncate) (iso : Isolate) : RemoveTrack := by
  intro R C S T K n A L U a i D ha path
  let Z : Fin (n+1) → Node K C n := point a
  have dis : Disjoint (early Z i) (late Z i) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r, rfl, lt⟩ ⟨s, eq, le⟩
    have same : s = r := (Prod.mk.inj (Sum.inl.inj eq)).2
    exact lt.not_ge (same ▸ le)
  obtain ⟨_, ⟨⟨r, rfl, low⟩, beginAt⟩, _, ⟨⟨s, rfl, high⟩, last⟩, direct | detour⟩ :=
    trim _ _ _ _ dis path
  · have adj : r.val + 1 = s.val ∨ s.val + 1 = r.val := direct.2.2
    exact .inl ⟨s, by omega, last⟩
  right
  obtain ⟨u, v, first, final, reach⟩ := detour
  obtain ⟨_, _, symm, extend⟩ := basic L
  have col (j : Fin (n+1)) (w) (edge : net L (insert a U) (Z j) w)
      (away : w ∉ early Z i ∪ late Z i) :
      ∃ c, w = Sum.inr c ∧ contacts L a c ∧ j = L.gap a c := by
    rcases w with ⟨b, t⟩ | c
    · have eq : a = b := edge.2.1
      subst b
      exact (away ((lt_or_ge t.val i).imp (fun lt ↦ ⟨t, rfl, lt⟩)
        (fun le ↦ ⟨t, rfl, le⟩))).elim
    · exact ⟨c, rfl, edge.2⟩
  obtain ⟨x, rfl, enter, startGap⟩ := col r u first reach.1.2
  obtain ⟨y, rfl, leave, endGap⟩ := col s v (symm _ _ _ final) reach.2.1.2
  obtain ⟨F, sub, fx, fy, cl⟩ := iso _ _ _ _ (symm _) reach
  have off (w) (hw : w ∈ F) : w ∉ Set.range Z := by
    rintro ⟨j, rfl⟩
    exact (sub hw).2 ((lt_or_ge j.val i).imp (fun lt ↦ ⟨j, rfl, lt⟩)
      (fun le ↦ ⟨j, rfl, le⟩))
  refine ⟨D, Set.Subset.rfl, x, y, F, fun _ h ↦ (sub h).1,
    ⟨enter, leave, startGap ▸ low, endGap ▸ high, fx, fy, keepCluster cl ?_⟩,
    startGap ▸ (show point a r ∈ D from beginAt), endGap ▸ (show point a s ∈ D from last)⟩
  exact fun u hu v hv ↦ extend U a ha u v (off u hu) (off v hv)

theorem omitDirect_of_remove (rm : RemoveTrack) : OmitDirect := by
  intro R C S T K n b A L U a i ha bound k D paths
  let E := {j | ∃ F ⊆ D j, around L U a i F}
  have small : Eᶜ.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro j hj l hl
    obtain ⟨s, hs, mem⟩ := (rm L U a i _ ha (paths.2 j)).resolve_right hj
    obtain ⟨t, ht, hit⟩ := (rm L U a i _ ha (paths.2 l)).resolve_right hl
    have same := Fin.ext (hs.trans ht.symm)
    exact by_contra fun ne ↦ Set.disjoint_left.mp (paths.1 ne) mem (same.symm ▸ hit)
  have rest : E.ncard ≤ b := by
    let e := (Fintype.equivFin E).symm
    choose F sub good using fun j ↦ show ∃ F ⊆ D (e j).val, around L U a i F from (e j).property
    have apart : Pairwise (fun j l ↦ Disjoint (F j) (F l)) := fun j l ne ↦
      (paths.1 ((Subtype.val_injective.comp e.injective).ne ne)).mono (sub j) (sub l)
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using bound F ⟨apart, good⟩
  have total := Set.ncard_add_ncard_compl E
  rw [Nat.card_fin] at total
  exact total ▸ Nat.add_le_add rest small

end GroupOptimization.GeneralDeltaIP.TrackNet
