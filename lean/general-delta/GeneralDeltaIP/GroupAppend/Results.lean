import GeneralDeltaIP.GroupLaws.Bump

/-! # Appending a new mark to an old group

The pair joining the new mark to the old one collapses to zero.
Clearing the new bit with that pair recovers the old lifting problem.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Finset Block
open scoped Classical

private theorem same_collapse {M I : Type} [Fintype M] {f g : M → I} {z : Bits M}
    (eq : ∀ m ∈ support z, f m = g m) : collapse f z = collapse g z := by
  funext i
  have sum (k : M → I) : collapse k z i = ∑ a, if k a = i then z a else 0 := by
    rw [collapse_apply,← sum_filter]
    congr 1
    ext a
    rw [Set.mem_toFinset,mem_filter,and_iff_right (mem_univ _)]
    rfl
  rw [sum f,sum g]
  apply sum_congr rfl
  intro a _
  by_cases ha : z a = 0
  · simp [ha]
  rw [eq a ha]

private theorem twice {J : Type} (z : Bits J) : z + z = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

theorem append : Append := by
  intro E M I _ _ _ T L s r g C y a b grp more ha hb hy
  have ne : a ≠ b := fun h ↦ hb (h ▸ ha)
  let f := fun m ↦ if m = b then g a else g m
  have unchanged (m) (hm : m ∈ active L) : f m = g m :=
    ite_eq_right (fun h : m = b ↦ hb (h ▸ hm))
  have same (z : Bits M) (hz : support z ⊆ active L) : collapse f z = collapse g z :=
    same_collapse fun m hm ↦ unchanged m (hz hm)
  have cancel : collapse f (pair a b) = 0 := by
    rw [collapse_pair,unchanged a ha,show f b = g a from by simp [f],pair,twice]
  have bit : pair a b b = 1 := by simp [pair,ne.symm]
  have outside (u) (hu : u ∈ L) : marks E M u b = 0 :=
    not_ne_iff.mp fun h ↦ hb (grp.mark hu h)
  have incl : L ≤ bump L y := le_sup_left
  have add (u) (hu : u ∈ L) : y + u ∈ bump L y := mem_bump.mpr (.inr ⟨u,hu,rfl⟩)
  have act : active (bump L y) = insert b (active L) := by
    ext m
    constructor
    · rintro ⟨x,hx,hne⟩
      rcases mem_bump.mp hx with h | ⟨u,hu,rfl⟩
      · exact Or.inr ⟨x,h,hne⟩
      have sub := support_add (marks E M y) (marks E M u)
      rw [hy] at sub
      have mem : m ∈ support (pair a b + marks E M u) := by
        rw [← hy,← map_add]
        exact hne
      rcases sub mem with pairmem | old
      · rcases mem_pair.mp pairmem with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact Or.inr ha
        · exact Or.inl rfl
      exact Or.inr (grp.mark hu old)
    rintro (rfl|⟨u,hu,hn⟩)
    · refine ⟨y,bump_mem L y,?_⟩
      change marks E M y m ≠ 0
      rw [hy,bit]
      exact one_ne_zero
    exact ⟨u,incl hu,hn⟩
  refine ⟨f,⟨more.2.2,grp.count,?_,grp.rank,grp.full,grp.weight,?_,?_⟩,act⟩
  · intro i
    obtain ⟨m,hm,hi⟩ := grp.cover i
    exact ⟨m,act.symm ▸ Set.mem_insert_of_mem b hm,(unchanged m hm).trans hi⟩
  · intro x hx z hz eq
    have zero : marks E M (x-z) = 0 := by rw [map_sub,eq,sub_self]
    rcases mem_bump.mp ((bump L y).sub_mem hx hz) with h|⟨u,hu,h⟩
    · exact sub_eq_zero.mp (grp.inj h L.zero_mem (zero.trans (map_zero _).symm))
    rw [h,map_add,hy] at zero
    have := congrFun zero b
    simp [bit,outside u hu] at this
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨fun _ h ↦ ⟨x,hx,h⟩,?_⟩
    rcases mem_bump.mp hx with h|⟨u,hu,rfl⟩
    · rw [same _ (grp.mark h)]
      exact grp.code h
    rw [map_add,hy,map_add,cancel,zero_add,same _ (grp.mark hu)]
    exact grp.code hu
  rw [act]
  rintro ⟨sub,hc⟩
  by_cases h : z b = 0
  · have old : support z ⊆ active L := by
      intro m hm
      rcases sub hm with rfl|mem
      · exact (hm h).elim
      exact mem
    rw [same _ old] at hc
    obtain ⟨u,hu,eq⟩ := grp.lift old hc
    exact ⟨u,incl hu,eq⟩
  have old : support (z + pair a b) ⊆ active L := by
    intro m hm
    have nm : m ≠ b := by
      rintro rfl
      apply hm
      rw [Pi.add_apply,bit,(by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ h,
        CharTwo.add_self_eq_zero]
    rcases support_add z (pair a b) hm with h₁|h₂
    · exact (sub h₁).resolve_left nm
    rcases mem_pair.mp h₂ with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ha
    exact (nm rfl).elim
  have code : collapse g (z + pair a b) ∈ C := by
    rw [← same _ old,map_add,cancel,add_zero]
    exact hc
  obtain ⟨u,hu,eq⟩ := grp.lift old code
  refine ⟨_,add u hu,?_⟩
  rw [map_add,hy,eq,add_left_comm,twice,add_zero]

end GroupOptimization.GeneralDeltaIP.Relations
