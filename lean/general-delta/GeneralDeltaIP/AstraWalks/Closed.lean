import GeneralDeltaChallenges.AstraWalksSigns
import GroupOptimization.EP.GainGraph

/-! # Splitting negative closed walks, including the parallel-edge case -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
open GeneralDeltaIP.Flow GainGraphs Finset Trails
open scoped Classical

variable {V I P G : Type} {f : I → Dart V} {p : P → State V} {γ : I → G}
  {X : Finset V} {S : Finset I} {x y : State V} {u v : V} {L : List (I × Bool)}


open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

private theorem start {M : List (I × Bool)} (h : Follows (physical f) u M v)
    (ne : M ≠ []) : u ∈ M.map (physical f).tail := by
  cases M with
  | nil => contradiction
  | cons e M => exact List.mem_cons.mpr (.inl h.1.symm)

private theorem noBacktrack (hw : Follows (physical f) u L u)
    (nd : (L.map (physical f).tail).Nodup) (neg : (L.map (physical f).gain).sum ≠ 0) :
    (L.map Prod.fst).Nodup := by
  by_contra bad
  let D : GainMultidigraph I (I × Bool) ℤ :=
    { tail := Prod.fst, head := Prod.fst, gain := fun _ ↦ 0 }
  obtain ⟨pre, e, mid, g, post, rfl, same⟩ := GainGraphs.duplicate_tails (D := D) L bad
  change e.1 = g.1 at same
  obtain ⟨a,hp,he⟩ := (follows_append _ _).mp hw
  obtain ⟨ae,rest⟩ := he
  obtain ⟨b,hm,hg⟩ := (follows_append _ _).mp rest
  obtain ⟨bg,hr⟩ := hg
  rw [List.map_append,List.map_cons,List.map_append,List.map_cons,
    List.nodup_append',List.nodup_cons,List.nodup_append',List.nodup_cons] at nd
  have diff : (physical f).tail e ≠ (physical f).tail g :=
    fun eq ↦ nd.2.1.1 (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl eq))))
  have rev : (physical f).head e = (physical f).tail g ∧
      (physical f).head g = (physical f).tail e ∧
      (physical f).gain e + (physical f).gain g = 0 := by
    rcases e with ⟨i,c⟩
    rcases g with ⟨j,d⟩
    change i = j at same
    subst j
    cases c <;> cases d <;> simp [physical] at diff ⊢ <;>
      generalize bit _ = r <;> generalize bit _ = s <;> revert r s <;> decide
  have m : mid = [] := by
    by_contra ne
    exact nd.2.1.2.2.2 (start hm ne) (List.mem_cons.mpr (.inl rev.1))
  have p : post ++ pre = [] := by
    by_contra ne
    have mem := start ((follows_append _ _).mpr ⟨_,hr,hp⟩) ne
    rw [rev.2.1,List.map_append,List.mem_append] at mem
    rcases mem with t|t
    · exact nd.2.1.1 (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr t))))
    exact nd.2.2 t (List.mem_cons.mpr (.inl rfl))
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp p
  apply neg
  simpa [m] using rev.2.2

private theorem extract {u : V} (L : List (I × Bool)) (hw : Follows (physical f) u L u)
    (neg : (L.map (physical f).gain).sum ≠ 0) : ∃ C, OddCycle f C ∧ C ⊆ L := by
  by_cases hd : (L.map (physical f).tail).Nodup
  · exact ⟨L,⟨⟨⟨u,hw⟩,fun e ↦ neg (by simp [e]),hd,noBacktrack hw hd neg⟩,neg⟩,List.Subset.refl _⟩
  obtain ⟨pre, e, mid, g, post, rfl, hef⟩ := GainGraphs.duplicate_tails L hd
  obtain ⟨v, hp, hrest⟩ := (follows_append _ _).mp hw
  obtain ⟨he, hrest⟩ := hrest
  obtain ⟨w, hm, hg⟩ := (follows_append _ _).mp hrest
  have hvw : v = w := he.symm.trans (hef.trans hg.1)
  subst w
  have hc : Follows (physical f) v (e :: mid) v := ⟨he, hm⟩
  have hOutside := (follows_append _ _).mpr ⟨v, hp, hg⟩
  by_cases pos : ((e :: mid).map (physical f).gain).sum = 0
  · have no : ((pre ++ g :: post).map (physical f).gain).sum ≠ 0 := by
      intro yes
      apply neg
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at pos yes ⊢
      rw [← add_assoc ((physical f).gain e), pos,zero_add, yes]
    obtain ⟨C,odd,sub⟩ := extract _ hOutside no
    refine ⟨C,odd,List.Subset.trans sub ?_⟩
    intro i hi
    simp only [List.mem_append,List.mem_cons] at hi ⊢
    tauto
  obtain ⟨C,odd,sub⟩ := extract _ hc pos
  refine ⟨C,odd,List.Subset.trans sub ?_⟩
  intro i hi
  simp only [List.mem_append,List.mem_cons] at hi ⊢
  tauto
termination_by L.length
decreasing_by
  all_goals subst_vars; simp
  omega

theorem closed : Closed := fun _ _ L h neg ↦ extract L h neg

end GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
