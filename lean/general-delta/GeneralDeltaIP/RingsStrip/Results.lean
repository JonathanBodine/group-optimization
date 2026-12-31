import GeneralDeltaChallenges.RingsStrip
import GeneralDeltaIP.SceneryCollapse.Results

/-! # Opening a strip below the protected rings -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open Scenery WallGraph

theorem openStrip : OpenStrip := by
  intro E V I G S p f i j n rim roots pos small A B
  let band := Terrace.active (fun x ↦ f x / 2) i j
  have eq : A ∪ B = Terrace.touches G S (fun x ↦ f x / 2) i j := by
    ext e
    simp only [A,B,row,gap,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have range (x) (h : x ∈ band) : 0 < f x ∧ f x < 2*n := by
    change i ≤ f x / 2 ∧ f x / 2 ≤ j at h
    omega
  have inside : vertices G.a G.b A ⊆ band := by
    have ends (e) (he : e ∈ A) : G.a e ∈ band ∧ G.b e ∈ band := by
      have same : G.a e ∈ band ↔ G.b e ∈ band := by
        simp only [band,Terrace.active,Set.mem_ofPred_eq,he.2.2]
      exact he.1.2.elim (fun h ↦ ⟨h,same.mp h⟩) (fun h ↦ ⟨same.mpr h,h⟩)
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact (ends e he).1
    exact (ends e he).2
  refine ⟨⟨?_,?_,?_⟩,Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2 ha.2),eq,?_⟩
  · rw [eq]
    exact fun _ he ↦ he.1
  · exact Set.disjoint_left.mpr fun x hx hr ↦ (range x (inside hx)).1.ne' (rim x hr)
  · exact fun k hk ↦ (range _ (inside hk)).2.not_ge (roots k)
  intro P c collapse
  obtain ⟨preserve,fix,_⟩ := collapseFix collapse
  have level (x) : f (c x) = f x := congrFun (preserve f (fun _ he ↦ he.1.2.2)) x
  have fixed (x) (h : x ∉ band) : c x = x := by
    apply fix
    rintro (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact h (inside (.inl ⟨e,he.1,rfl⟩))
    exact h (inside (.inr ⟨e,he.1,rfl⟩))
  constructor
  · refine ⟨⟨level,fun x hx ↦ fixed x (fun h ↦ (range x h).2.not_ge hx),?_,?_⟩,
      fun x hx ↦ fixed x (fun h ↦ (range x h).1.ne' hx),
      A ∩ P,fun _ he ↦ he.1.2.1,Set.subset_union_left,collapse⟩
    · intro e he
      have touch : e ∈ A ∪ B := he.imp And.left And.left
      rw [eq] at touch
      exact touch.2.imp (fun ha ↦ (range _ ha).2) (fun hb ↦ (range _ hb).2)
    rintro e he same (hit | hit)
    · exact collapse.constant e hit
    exact (hit.1.2 ⟨he,same⟩).elim
  intro X L
  have original (x) (hx : c x ∈ X) : x ∈ band := by
    obtain ⟨lo,hi⟩ := hx.2
    rw [level] at lo hi
    change i ≤ f x / 2 ∧ f x / 2 ≤ j
    omega
  have touched (e : E) (he : e ∈ G.graph \ S)
      (hit : c (G.a e) ∈ X ∨ c (G.b e) ∈ X) : e ∈ A ∪ B := by
    rw [eq]
    exact ⟨he,hit.imp (original _) (original _)⟩
  refine ⟨Subtype.val_injective,?_,fun e ↦ e.property.2,?_,?_,?_⟩
  · rintro _ ⟨⟨e,he⟩,rfl⟩
    rcases touched e he.1.1 (Or.inl he.2.1) with ha | hb
    · exact Or.inl ⟨ha,fun hp ↦ he.1.2 (Or.inl ⟨ha,hp⟩)⟩
    exact Or.inr ⟨hb,by_contra fun hp ↦ he.1.2 (Or.inr ⟨hb,hp⟩)⟩
  · apply Set.disjoint_left.mpr
    intro x hx hr
    have := hx.2.1
    have := rim x hr
    omega
  · intro k hk
    have := hk.2.2
    have := roots k
    omega
  intro e he
  exact ⟨fun ha ↦ he.2 (touched e he.1 (Or.inl ha)),
    fun hb ↦ he.2 (touched e he.1 (Or.inr hb))⟩

end GroupOptimization.GeneralDeltaIP.Rings
