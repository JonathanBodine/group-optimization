import GeneralDeltaChallenges.GridFamilies
import GeneralDeltaIP.GridGoodFlat.Results
import GeneralDeltaIP.GridGrowth.Basic

/-! # Good flats under one step of growth and external contraction -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F : Set (Set E)} {j : ℕ}

/-- The second witness lies in the closure of the difference from the first.
An extra point outside both witnesses then raises the rank to the full level. -/
theorem Quality.upper (h : Quality U j F) : Quality U (j+1) (above U j F) := by
  refine ⟨fun _ hq ↦ ⟨hq.1,hq.2.1⟩,?_⟩
  rintro Q ⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩
  obtain ⟨fp,rp⟩ := h.1 P hp
  obtain ⟨fr,rr⟩ := h.1 R hr
  have sub : R ⊆ hull U (Q \ P) := by
    have cov : R ⊆ P ∪ hull U (Q \ P) := by
      intro i hi
      by_cases hin : i ∈ P
      · exact .inl hin
      exact .inr (sub_hull U _ ⟨rqsub hi,hin⟩)
    refine (goodCover U R P _ (h.2 R hr) fp (flat_hull _ _) cov).resolve_left ?_
    intro incl
    exact ne ((fp.hull_eq_of_rank incl (rr.trans rp.symm)).symm.trans fr)
  obtain ⟨e,eq,miss⟩ := Set.not_subset.mp out
  obtain ⟨ep,er⟩ := not_or.mp miss
  have less : rk U R < rk U (insert e R) :=
    lt_of_le_of_ne (Linking.mono U (Set.subset_insert e R))
      (fun same ↦ er (fr.contains_hull Set.Subset.rfl same.symm))
  have more := Linking.mono U (Set.insert_subset (sub_hull U (Q \ P) ⟨eq,ep⟩) sub)
  rw [rank_hull] at more
  refine (h.2 P hp).extend ⟨fp,fq,pq,by omega,?_⟩
  exact le_antisymm (Linking.mono U Set.sdiff_subset) (by omega)

theorem Quality.reduced (h : Quality U j F) (e : E) :
    Quality (center U {e}) j (reduceAt U F e) := by
  constructor
  · rintro _ ⟨P,⟨hp,off⟩,rfl⟩
    obtain ⟨fp,rp⟩ := h.1 P hp
    refine ⟨flat_hull _ _,?_⟩
    rw [rank_hull,fp.rank_project off Set.Subset.rfl,rp]
  rintro _ ⟨P,⟨hp,off⟩,rfl⟩
  exact goodProjection U P e (h.2 P hp) off

/-- Intersecting the two projected witnesses with Q recovers the witnesses.
This preserves both their distinctness and the point outside their union. -/
theorem Level.reduce_above (h : Level U j F) (e : E) :
    reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e) := by
  rintro _ ⟨Q,⟨⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩,off⟩,rfl⟩
  have p := Growth.restrict_hull (h P hp).1 pq fq off
  have r := Growth.restrict_hull (h R hr).1 rqsub fq off
  refine ⟨flat_hull _ _,?_,_,⟨P,⟨hp,fun mem ↦ off (pq mem)⟩,rfl⟩,
    _,⟨R,⟨hr,fun mem ↦ off (rqsub mem)⟩,rfl⟩,?_,hull_mono _ pq,hull_mono _ rqsub,?_⟩
  · rw [rank_hull,fq.rank_project off Set.Subset.rfl,rq]
  · intro same
    rw [same,r] at p
    exact ne p.symm
  intro cover
  apply out
  intro i hi
  rcases cover (sub_hull _ _ hi) with mem | mem
  · exact .inl (p.subset ⟨mem,hi⟩)
  exact .inr (r.subset ⟨mem,hi⟩)

theorem upperQuality : UpperQuality := by
  intro E _ U j F h
  exact ⟨h.upper,fun e ↦ ⟨h.reduced e,h.1.reduce_above e⟩⟩

end GroupOptimization.GeneralDeltaIP.Grid
