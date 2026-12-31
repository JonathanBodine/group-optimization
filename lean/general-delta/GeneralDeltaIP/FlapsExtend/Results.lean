import GeneralDeltaChallenges.FlapsExtend
import GeneralDeltaIP.FlapsReplace.Results
import GeneralDeltaIP.DeviceOrdinary.Results

/-! # Adjoining singleton pieces without changing exterior coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Relations WallGraph
open scoped Classical

variable {E C V M : Type} {S : Set E} {D : Pieces S C V} {s : M → C} {l r : M → V}
  {u v : V}

private def addSingles (D : Pieces S C V) (u v : V) (ne : u ≠ v) :
    Pieces E (C ⊕ ↥Sᶜ) V where
  tag e := if h : e ∈ S then .inl (D.tag ⟨e,h⟩) else .inr ⟨e,h⟩
  a e := if h : e ∈ S then D.a ⟨e,h⟩ else u
  b e := if h : e ∈ S then D.b ⟨e,h⟩ else v
  nodes := Sum.elim D.nodes (fun _ ↦ {u,v})
  root := Sum.elim D.root (fun _ ↦ u)
  mem := by
    rintro (c|e)
    · exact D.mem c
    exact Set.mem_insert _ _
  small := by
    rintro (c|e)
    · exact D.small c
    change ({u,v} : Set V).ncard ≤ 3
    rw [Set.ncard_pair ne]
    decide

private theorem full_pair {x y : V} (hx : x ∈ ({u,v} : Set V)) (hy : y ∈ ({u,v} : Set V))
    (h : x ≠ y) : ({u,v} : Set V) = {x,y} := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (h rfl).elim
  · rfl
  · exact Set.pair_comm _ _
  exact (h rfl).elim

private theorem add_joined (ne : u ≠ v) (old : Joined D) :
    Joined (addSingles D u v ne) := by
  let B := addSingles D u v ne
  rintro (c|e) x hx y hy diff
  · obtain ⟨T,tied,eq⟩ := old c x hx y hy diff
    refine ⟨T,?_,eq⟩
    intro w onEdges
    apply tied w
    rintro i hi j hj ⟨k,hk,edge⟩
    have mem : k.val ∈ S := k.property
    have tag : D.tag k = c := hk
    refine onEdges i hi j hj ⟨k.val,?_,?_⟩
    · change B.tag k.val = .inl c
      simp [B,addSingles,mem,tag]
    simpa only [Interior.join,addSingles,dite_eq_left mem] using edge
  have pairEq := full_pair (u := u) (v := v) hx hy diff
  refine ⟨{u,v},?_,Set.inter_self _ |>.trans pairEq⟩
  intro w onEdges
  have miss : e.val ∉ S := e.property
  have val : w u = w v := by
    refine onEdges u (by simp) v (by simp) ⟨e.val,?_,Or.inl ?_⟩
    · change B.tag e.val = .inr e
      simp [B,addSingles,miss]
    simp [addSingles,miss]
  intro i hi j hj
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [val]

private theorem add_complete (ne : u ≠ v) (old : Complete D.nodes s l r) :
    Complete (addSingles D u v ne).nodes (Sum.map s (id : ↥Sᶜ → ↥Sᶜ))
      (Sum.elim l fun _ ↦ u) (Sum.elim r fun _ ↦ v) := by
  constructor
  · rintro (j|e)
    · exact old.ends j
    exact ⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ (Set.mem_singleton _),ne⟩
  · rintro (c|e) x hx y hy diff
    · obtain ⟨j,hj,eq⟩ := old.all c x hx y hy diff
      exact ⟨.inl j,congrArg Sum.inl hj,eq⟩
    exact ⟨.inr e,rfl,full_pair hx hy diff⟩
  rintro (i|i) (j|j) eq pairs
  · exact congrArg Sum.inl (old.unique i j (Sum.inl.inj eq) pairs)
  · contradiction
  · contradiction
  exact congrArg Sum.inr (Sum.inr.inj eq : i = j)

theorem extend : Extend := by
  intro E C V M _ _ _ _ S D s l r joined comp
  obtain ⟨u,v,ne⟩ := exists_pair_ne V
  let B := addSingles D u v ne
  refine ⟨B,_,_,_,add_joined ne joined,add_complete ne comp,?_⟩
  intro x y
  constructor
  · rintro ⟨⟨h,phys,proj⟩,same⟩
    let k : C ⊕ ↥Sᶜ → Bits V := Sum.elim h (fun e ↦ Pi.single u (x e.val))
    refine ⟨k,?_,?_⟩
    · funext e
      by_cases he : e ∈ S
      · simpa [physical,B,addSingles,he,k] using congrFun phys ⟨e,he⟩
      simp [physical,B,addSingles,he,k,ne.symm]
    funext j
    cases j with
    | inl j => exact congrFun proj j
    | inr e => simpa [projected,k,ne.symm] using same e
  rintro ⟨k,phys,proj⟩
  refine ⟨⟨k ∘ Sum.inl,?_,funext fun j ↦ congrFun proj (.inl j)⟩,?_⟩
  · funext e
    simpa [physical,B,addSingles,e.property] using congrFun phys e.val
  intro e
  have miss : e.val ∉ S := e.property
  have eq : k (.inr e) u + k (.inr e) v = x e.val := by
    simpa [physical,B,addSingles,miss] using congrFun phys e.val
  exact eq.symm.trans (congrFun proj (.inr e))

theorem partialReplacement : Partial := by
  intro E C V M _ _ _ _ S D s l r joined comp U W source target
  obtain ⟨B,t,a,b,joinB,compB,iff⟩ := extend S D s l r joined comp
  apply substitute B t a b joinB compB U W
  · simpa only [iff] using source
  simpa only [iff] using target

theorem identity : Identity := Device.ordinary

end GroupOptimization.GeneralDeltaIP.Flaps
