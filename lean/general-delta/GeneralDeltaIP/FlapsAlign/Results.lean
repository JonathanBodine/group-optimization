import GeneralDeltaChallenges.FlapsScene
import GeneralDeltaIP.SceneryDivide.Results
import GeneralDeltaIP.Scenery.Results

/-! # Reconciling local potentials at the shared nodes of flaps -/

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Relations Scenery
open scoped Classical

theorem reconcile : Reconcile := by
  intro E C V M G S D A s l r inst complete x h eq
  let shift (c : C) (v : V) := h c v + h c (D.root c) + x (D.root c)
  have node (c) (v) (hv : v ∈ D.nodes c) : shift c v = x v := by
    by_cases root : v = D.root c
    · simp only [shift,root,CharTwo.add_self_eq_zero,zero_add]
    obtain ⟨j,tag,pairEq⟩ := complete.all c v hv _ (D.mem c) root
    have ord : l j = v ∧ r j = D.root c ∨ l j = D.root c ∧ r j = v := by
      have left : l j ∈ ({v,D.root c} : Set V) := pairEq ▸ Set.mem_insert _ _
      have right : r j ∈ ({v,D.root c} : Set V) := pairEq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have ne := (complete.ends j).2.2
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at left right
      grind
    have value : h (s j) (l j) + h (s j) (r j) = x (l j) + x (r j) := congrFun eq j
    have equal : h c v + h c (D.root c) = x v + x (D.root c) := by
      rcases ord with ⟨a,b⟩ | ⟨a,b⟩
      · rwa [tag,a,b] at value
      rwa [tag,a,b,add_comm,add_comm (x _)] at value
    unfold shift
    rw [equal,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  let p (v : V) := if hv : ∃ c, v ∈ A c then shift hv.choose v else x v
  have fixed (v) (outside : ∀ c, v ∉ A c) : p v = x v := by simp [p,outside]
  refine ⟨p,?_,fixed⟩
  rintro c v (inside | atNode)
  · have hit : ∃ i, v ∈ A i := ⟨c,inside⟩
    have same : hit.choose = c := by
      by_contra ne
      exact Set.disjoint_left.mp (inst.apart ne) hit.choose_spec inside
    simp only [p,dite_eq_left hit,same,shift]
  exact (fixed v (fun i hi ↦ Set.disjoint_left.mp (inst.nodes i c) hi atNode)).trans
    (node c v atNode).symm

theorem matchReadings : Match := by
  intro E C V M G S D A s l r F inst complete replace
  have direct (x : Bits V) (z : Bits E) :
      Correspond S D s l r (wave G G.graph x z) (rewritten G S l r x z) := by
    refine ⟨⟨fun _ ↦ x,?_,rfl⟩,fun _ ↦ rfl⟩
    funext e
    simp only [physical,inst.first,inst.last,Function.comp_apply,wave,
      ite_eq_left (inst.edges e.property)]
  constructor
  · intro u
    rw [totalSpec]
    constructor
    · rintro ⟨x,z,hz,rfl⟩
      exact ⟨_,(replace.reads _).mpr ⟨x,z,hz,rfl⟩,direct x z⟩
    rintro ⟨y,hy,⟨h,phys,proj⟩,rest⟩
    obtain ⟨x,z,hz,rfl⟩ := (replace.reads y).mp hy
    obtain ⟨p,localEq,fixed⟩ := reconcile G S D A s l r inst complete x h proj
    have extra := boundaryValues G p x (fun v hv ↦ fixed v
      (fun i hi ↦ Set.disjoint_left.mp (inst.rim i) hi hv))
    refine ⟨p,z,hz,?_⟩
    funext e
    by_cases he : e ∈ S
    · let i : S := ⟨e,he⟩
      obtain ⟨ha,hb⟩ := inst.ends i
      have left := localEq _ _ ha.symm
      have right := localEq _ _ hb.symm
      rw [wave,ite_eq_left (inst.edges he)]
      have fst : D.a i = G.a e := congrFun inst.first i
      have snd : D.b i = G.b e := congrFun inst.last i
      rw [← fst,← snd,left,right]
      refine Eq.trans ?_ (congrFun phys i)
      change _ = h (D.tag i) (D.a i) + h (D.tag i) (D.b i)
      rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,
        add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    refine Eq.trans ?_ (rest ⟨e,he⟩).symm
    change wave G G.graph p z e = wave G G.graph x z e
    by_cases hg : e ∈ G.graph
    · have agree (v) (hv : v ∈ WallGraph.vertices G.a G.b (G.graph \ S)) : p v = x v :=
        fixed v (fun i hi ↦ Set.disjoint_left.mp (inst.extra i) hi hv)
      rw [wave,wave,ite_eq_left hg,ite_eq_left hg,
        agree _ (Or.inl ⟨e,⟨hg,he⟩,rfl⟩),agree _ (Or.inr ⟨e,⟨hg,he⟩,rfl⟩)]
    simp only [wave,ite_eq_right hg,extra]
  intro y hy
  obtain ⟨x,z,_,rfl⟩ := (replace.reads y).mp hy
  exact ⟨_,direct x z⟩

end GroupOptimization.GeneralDeltaIP.Flaps
