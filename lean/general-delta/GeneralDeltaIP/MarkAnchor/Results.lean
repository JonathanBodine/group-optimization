import GeneralDeltaChallenges.MarkAnchor
import GeneralDeltaIP.MarkInside.Basic
import Mathlib.Combinatorics.Hall.Basic

/-! # Choosing one distinct majority vertex per triangle or star

In the graphic case every corner witnesses a vote. Hall's inequality
follows by applying the boundary condition to at most half the marks.
In the cographic case the centers are already distinct.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

namespace Choice

variable {ι C V : Type} [Fintype ι] [Fintype V] [Fintype C]
    {G : Ends ι V} {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool}
    {s d : ℕ} {Y : Set ι} {F T A : Finset C} {L : C → Set ι}

private theorem bound (net : Network G cog e a) (S : Finset C) :
    2 * min S.card (Fintype.card C - S.card) ≤
      (S.biUnion (fun c ↦ univ.image (a c))).card - 1 := by
  let D := {i | ∃ c ∈ S, i ∈ Set.range (e c)}
  have eq : side e univ D = S := by
    ext c
    have all (j) : e c j ∈ D ↔ c ∈ S := by
      constructor
      · rintro ⟨d,h,ℓ,he⟩
        have cd : d = c := by_contra fun ne ↦
          net.separate _ (mem_univ _) _ (mem_univ _) ne ℓ j he
        exact cd ▸ h
      exact fun h ↦ ⟨c,h,Set.mem_range_self _⟩
    simp [side,Thinning.votes_iff all]
  have subset : border G D ⊆ (↑(S.biUnion fun c ↦ univ.image (a c)) : Set V) := by
    rintro v ⟨⟨i,⟨c,hc,mem⟩,inc⟩,j,hj,hj'⟩
    have b : v ∈ border G (Set.range (e c)) :=
      ⟨⟨i,mem,inc⟩,j,fun h ↦ hj ⟨c,hc,h⟩,hj'⟩
    obtain ⟨k,hk⟩ := Selection.boundary (net.form c) b
    exact mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨k,mem_univ _,hk⟩⟩
  have size := Set.ncard_le_ncard subset
  rw [Set.ncard_coe_finset] at size
  have both := Thinning.partition e univ D
  rw [eq,card_univ] at both
  have cut := net.lower D
  rw [eq, show (side e univ Dᶜ).card = Fintype.card C - S.card by omega] at cut
  exact cut.trans (Nat.sub_le_sub_right size _)

private theorem hall (net : Network G cog e a) (S : Finset C) :
    S.card ≤ (S.biUnion (fun c ↦ univ.image (a c))).card := by
  have total := net.many
  have full := S.card_le_univ
  rcases le_total (2 * S.card) (Fintype.card C) with small | large
  · have := bound net S
    omega
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (show Fintype.card C / 2 ≤ S.card by omega)
  have low := bound net T
  have le : (T.biUnion fun c ↦ univ.image (a c)) ⊆ S.biUnion (fun c ↦ univ.image (a c)) := by
    intro v hv
    obtain ⟨c,hc,hit⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨c,sub hc,hit⟩
  have := card_le_card le
  omega

theorem graphic (net : Network G false e a) : ∃ p, Anchors G e p := by
  obtain ⟨p,inj,hit⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun c ↦ univ.image (a c))).mp (hall net)
  refine ⟨p,inj,fun c ↦ ?_⟩
  obtain ⟨j,_,eq⟩ := mem_image.mp (hit c)
  obtain ⟨_,x,y,z⟩ := (show IsCycle G (e c) (a c) from net.form c)
  rw [← eq]
  fin_cases j
  · exact .inl ⟨x.incident.1,y.incident.1⟩
  · exact .inr (.inl ⟨x.incident.2,z.incident.1⟩)
  exact .inr (.inr ⟨y.incident.2,z.incident.2⟩)

omit [Fintype V] in
theorem cographic (net : Network G true e a) : ∃ p, Anchors G e p := by
  choose p star using (show ∀ c, ∃ u, IsStar G (e c) u (a c) from net.form)
  refine ⟨p,?_,fun c ↦ .inl ⟨((star c).2.2.1 0).incident.1,
    ((star c).2.2.1 1).incident.1⟩⟩
  intro c d eq
  have h := ((star c).2.2.1 0).incident.1
  rw [eq] at h
  obtain ⟨j,hj⟩ := (star d).2.2.2 _ h
  exact by_contra fun ne ↦ net.separate c (mem_univ _) d (mem_univ _) ne _ _ hj.symm

end Choice

theorem assign : Assign := by
  intro ι C V _ _ _ G cog e a net
  cases cog
  · exact Choice.graphic net
  exact Choice.cographic net

end GroupOptimization.GeneralDeltaIP.Mark
