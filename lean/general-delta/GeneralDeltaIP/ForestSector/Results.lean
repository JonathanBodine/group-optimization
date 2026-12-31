import GeneralDeltaChallenges.ForestSector
import GeneralDeltaIP.ForestBuild.Results
import GeneralDeltaIP.ForestExpand.Results

/-! # The sector grown from the fourth deletion set -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open StarRepair
open scoped Classical

private theorem two_views {V : Type} {A : Fin 4 → Finset V}
    (disj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (v : V)
    (R : View → Prop) (ok : ∀ i : View, v ∉ A i.castSucc → R i) : many R := by
  by_cases h : v ∈ A (0 : View).castSucc
  · exact Or.inr (Or.inr ⟨ok 1 (Finset.disjoint_left.mp (disj (by decide)) h),
      ok 2 (Finset.disjoint_left.mp (disj (by decide)) h)⟩)
  by_cases k : v ∈ A (1 : View).castSucc
  · exact Or.inr (Or.inl ⟨ok 0 h,ok 2 (Finset.disjoint_left.mp (disj (by decide)) k)⟩)
  exact Or.inl ⟨ok 0 h,ok 1 k⟩

theorem last_disjoint {V : Type} {A : Fin 4 → Finset V}
    (disj : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    Disjoint (Finset.univ.biUnion fun i : View ↦ A i.castSucc) (A 3) := by
  apply Finset.disjoint_left.mpr
  intro v hv
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
  have ne : i.castSucc ≠ (3 : Fin 4) := (by decide : ∀ j : View, j.castSucc ≠ (3 : Fin 4)) i
  exact Finset.disjoint_left.mp (disj ne) hi

/-- The split works with any spanning forest meeting the growth conditions. -/
theorem sector_of_growth {V E : Type} [Fintype V] [Nonempty V] {a z : E → V}
    {A : Fin 4 → Finset V} (disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (G : Growth a z (Finset.univ.biUnion fun i : View ↦ A i.castSucc) (A 3)) :
    ∃ T, Realizes T G.up G.ht ∧ Sector a z A T (edgeSet a z G.U) := by
  let F := Finset.univ.biUnion (fun i : View ↦ A i.castSucc)
  have earlier (v : V) (i : View) (h : v ∈ A i.castSucc) : v ∈ F :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have removed_iff (v : V) : v ∈ removed A ↔ v ∈ F ∨ v ∈ A 3 := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      by_cases h3 : i = 3
      · exact Or.inr (h3 ▸ hi)
      let j : View := ⟨i.val,by omega⟩
      have eq : j.castSucc = i := Fin.ext rfl
      exact Or.inl (earlier v j (eq.symm ▸ hi))
    rintro (h|h)
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i.castSucc,Finset.mem_univ _,hi⟩
    exact Finset.mem_biUnion.mpr ⟨3,Finset.mem_univ _,h⟩
  have active (v : V) : G.up v ≠ v ↔ v ∈ G.U ∧ v ∉ A 3 := by
    constructor
    · exact fun ne ↦ ⟨by_contra fun h ↦ ne (G.zero v (Or.inl h)),
        fun h ↦ ne (G.zero v (Or.inr h))⟩
    exact fun h eq ↦ (ne_of_lt (G.back v h.1 h.2).2.1) (congrArg G.ht eq)
  have down (v : V) (ne : G.up v ≠ v) : G.ht (G.up v) < G.ht v := by
    obtain ⟨h,k⟩ := (active v).mp ne
    exact (G.back v h k).2.1
  obtain ⟨T,up,ht,self,root⟩ := paths G.up G.ht down
  have living (v : V) : v ∈ live T ↔ v ∈ G.U ∧ v ∉ A 3 := (self v).trans (active v)
  let P := edgeSet a z G.U
  have inP (v : V) (h : v ∈ G.U) (e : E) (hit : e ∈ star a z v) : e ∈ P := by
    refine ⟨hit.1,?_⟩
    rcases hit.2 with eq|eq
    · exact Or.inl (eq.symm ▸ h)
    exact Or.inr (eq.symm ▸ h)
  have reaches (e : E) (he : e ∈ P) (t : V) (endpt : t = a e ∨ t = z e)
      (out : t ∉ F) : t ∈ G.U := by
    rcases endpt with rfl|rfl
    · exact he.2.elim id fun hz ↦ G.closed e _ _ (Or.inr ⟨rfl,rfl⟩) hz out
    exact he.2.elim (fun ha ↦ G.closed e _ _ (Or.inl ⟨rfl,rfl⟩) ha out) id
  have covers (e : E) (i : View) (ha : a e ∉ A i.castSucc) (hz : z e ∉ A i.castSucc) :
      onDomain a z A e i := by
    intro v hv hit
    exact hit.2.elim (fun eq ↦ ha (eq.symm ▸ hv)) (fun eq ↦ hz (eq.symm ▸ hv))
  have outside (t : V) (h : t ∈ G.U) (i : View) : t ∉ A i.castSucc :=
    fun ht ↦ G.out t h (earlier t i ht)
  refine ⟨T,⟨up,ht,self,root⟩,⟨?_,?_,fun _ he ↦ he.1,?_,?_,?_,?_,?_,?_⟩⟩
  · constructor
    · intro v dead
      exact root v (by_contra fun ne ↦ dead ((self v).mpr ne))
    intro v hv
    rw [ht,up]
    exact down v ((self v).mp hv)
  · obtain ⟨o,_,least⟩ := Finset.exists_min_image Finset.univ G.ht Finset.univ_nonempty
    exact ⟨o,root o (by_contra fun ne ↦ (down o ne).not_ge (least _ (Finset.mem_univ _)))⟩
  · intro e he t endpt
    rw [living,removed_iff]
    exact ⟨fun h ↦ not_or_intro (G.out t h.1) h.2,
      fun h ↦ ⟨reaches e he t endpt (fun m ↦ h (Or.inl m)),fun m ↦ h (Or.inr m)⟩⟩
  · intro t ht
    have ne := (self t).mp ht
    obtain ⟨h,k⟩ := (living t).mp ht
    obtain ⟨hu,_,e,edge⟩ := G.back t h k
    rw [up]
    refine ⟨e,?_,edge,?_⟩
    · rcases edge with ⟨ha,hz⟩|⟨hz,ha⟩
      · exact ⟨by rw [ha,hz]; exact ne.symm,Or.inl (ha.symm ▸ h)⟩
      exact ⟨by rw [ha,hz]; exact ne,Or.inr (hz.symm ▸ h)⟩
    intro i
    apply covers
    · rcases edge with ⟨ha,_⟩|⟨_,ha⟩
      · exact outside _ (ha.symm ▸ h) i
      exact outside _ (ha.symm ▸ hu) i
    rcases edge with ⟨_,hz⟩|⟨hz,_⟩
    · exact outside _ (hz.symm ▸ hu) i
    exact outside _ (hz.symm ▸ h) i
  · intro e he
    rcases he.2 with h|h
    · exact two_views disj (z e) _ fun i hz ↦ covers e i (outside _ h i) hz
    exact two_views disj (a e) _ fun i ha ↦ covers e i ha (outside _ h i)
  · intro e _ ha hz i
    exact covers e i (outside _ ((living _).mp ha).1 i) (outside _ ((living _).mp hz).1 i)
  · intro t notRemoved
    by_cases h : t ∈ G.U
    · exact Or.inl (fun {e} he ↦ inP t h e he)
    right
    intro e he hp
    exact h (reaches e hp t (he.2.imp Eq.symm Eq.symm)
      (fun m ↦ notRemoved ((removed_iff t).mpr (Or.inl m))))
  intro e he v hv hit
  exact he (inP v (G.inU v hv) e hit)

theorem partition : Partition := by
  intro V E _ _ a z A disj
  obtain ⟨G⟩ := grow a z _ _ (last_disjoint disj)
  obtain ⟨T,_,ok⟩ := sector_of_growth disj G
  exact ⟨T,_,ok⟩

end GroupOptimization.GeneralDeltaIP.ForestLift
