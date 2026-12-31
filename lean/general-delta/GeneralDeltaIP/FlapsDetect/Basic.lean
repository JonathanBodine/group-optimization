import GeneralDeltaChallenges.FlapsPins

/-! # Distinguishing node pairs and realizing their equations by pins -/

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Relations WallGraph
open scoped Classical

theorem distinctOfRelatives (rel : Relatives) : Distinct := by
  intro E C V D c
  let test (i : V) := input D (fun _ v ↦ if v = i then 1 else 0)
  have eval (i x : V) (hx : x ∈ D.nodes c) (y : V) (hy : y ∈ D.nodes c)
      (ne : x ≠ y) : pair D c x y (test i) = 1 ↔ i ∈ ({x,y} : Set V) := by
    unfold test
    rw [(rel D).2.2 c x hx y hy]
    by_cases xi : x = i
    · subst i
      simp [Ne.symm ne]
    by_cases yi : y = i
    · subst i
      simp [xi]
    simp [xi,yi,Ne.symm xi,Ne.symm yi]
  intro x hx y hy ne
  constructor
  · intro zero
    have h := (eval x x hx y hy ne).mpr (Set.mem_insert _ _)
    rw [zero,LinearMap.zero_apply] at h
    exact zero_ne_one h
  intro u hu v hv uv
  constructor
  · intro eq
    ext i
    rw [← eval i x hx y hy ne, ← eval i u hu v hv uv,eq]
  intro eq
  have xu : x ∈ ({u,v} : Set V) := eq ▸ Set.mem_insert _ _
  have yu : y ∈ ({u,v} : Set V) := eq ▸ Set.mem_insert_of_mem _ rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at xu yu
  rcases xu with rfl|rfl <;> rcases yu with rfl|rfl
  · contradiction
  · rfl
  · exact add_comm _ _
  contradiction

theorem detectOfRelatives (rel : Relatives) (att : Attain) : Detect := by
  intro E C V D joined c x hx y hy ne
  obtain ⟨T,tied,ends⟩ := joined c x hx y hy ne
  let P := {e | D.tag e = c ∧ D.a e ∈ T ∧ D.b e ∈ T}
  refine ⟨(distinctOfRelatives rel D c x hx y hy ne).1,P,fun _ h ↦ h.1,?_⟩
  ext z
  rw [att,LinearMap.mem_ker]
  constructor
  · rintro ⟨h,rfl,pin⟩
    have ok (e) (tag : D.tag e = c) (a : D.a e ∈ T) (b : D.b e ∈ T) :
        h c (D.a e) = h c (D.b e) := by
      simpa only [tag] using pin e ⟨tag,a,b⟩
    have tx : x ∈ T ∩ D.nodes c := by rw [ends]; simp
    have ty : y ∈ T ∩ D.nodes c := by rw [ends]; simp
    have equal : h c x = h c y := by
      refine tied (h c) ?_ x tx.1 y ty.1
      rintro _ ha _ hb ⟨e,tag,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ok e tag ha hb
      exact (ok e tag hb ha).symm
    rw [(rel D).2.2 c x hx y hy,equal,CharTwo.add_self_eq_zero]
  intro zero
  let h := fun i v ↦ read D i v z
  have realize : input D h = z := (rel D).1 z
  have eq : h c y = h c x := by
    have a := (rel D).2.2 c x hx y hy h
    rw [realize,zero] at a
    exact add_left_cancel (a.symm.trans (CharTwo.add_self_eq_zero (h c x)).symm)
  let g (i : C) (v : V) := if i = c ∧ v ∈ T then h c x else h i v
  have agree (i) (v) (hv : v ∈ D.nodes i) : g i v = h i v := by
    unfold g
    split
    · next hmem =>
        obtain ⟨rfl,ht⟩ := hmem
        have m := ends ▸ (show v ∈ T ∩ D.nodes i from ⟨ht,hv⟩)
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
        rcases m with rfl|rfl
        · rfl
        exact eq.symm
    · rfl
  refine ⟨g,?_,?_⟩
  · refine Eq.trans ?_ realize
    funext i
    unfold input
    rw [agree _ _ i.property.1,agree _ _ (D.mem _)]
  rintro e ⟨he,ha,hb⟩
  simp [g,he,ha,hb]

end GroupOptimization.GeneralDeltaIP.Flaps
