import GeneralDeltaIP.AstraStars.Build
import GeneralDeltaIP.FabricPort.Results

/-! # Full local row readings on every separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP Polyhedra StarRefinement Assembly Signed Matrix Finset
open PortChart (Bin Triple)
open scoped Classical

variable {n b k p e : ℕ} {S : SignedTree n b k}

open Fabric Binary

theorem tripleLive (v : S.Valid) (u : Fin b) (j : Fin k) (f : Fin 3 → Fin (S.cols u))
    (he : S.slot u j = .triple f) (i : Fin 3) :
    ¬ Kernel (S.display u) (Pi.single (f i) (1 : Bin)) := by
  have shape := v.shape u
  have line := (v.line u j (by simp [he,Slot.short])).1
  rw [he] at line
  cases d : S.display u with
  | matrix r A =>
    rw [d] at shape
    have := shape.2.2 j
    simp [he,Slot.short] at this
  | graphic r G =>
    rw [d] at shape
    intro bad
    have loop := (cycles_spec _ _).mpr bad
    change _ ∈ dual (Binary.rowSpace G.incidence) at loop
    rw [PathTest.incidence_tension] at loop
    let y : Fin r → Bin := Pi.single (G.head (f i)) (1 : Bin)
    have hz := mem_dual.mp loop _ ⟨y,rfl⟩
    rw [dotProduct_single,mul_one] at hz
    have off := shape.1 (f i)
    change y (G.head (f i)) - y (G.tail (f i)) = 0 at hz
    simp [y,off] at hz
  | cographic r G =>
    rw [d] at line
    rintro ⟨a,ha⟩
    let x : Fin (S.cols u) → ℤ := fun t ↦ (a (G.head t)).val - (a (G.tail t)).val
    have lift (t) : x t = 0 ↔ (Pi.single (f i) (1 : Bin) : Fin (S.cols u) → Bin) t = 0 := by
      simp only [ha,x,sub_eq_zero,Int.ofNat_inj]
      exact ⟨fun h ↦ ZMod.val_injective 2 h,congrArg ZMod.val⟩
    have const := (line x (fun t ht ↦ (lift t).mpr (Pi.single_eq_of_ne
      (fun e ↦ ht ⟨i,e.symm⟩) _))).mp ⟨fun l ↦ (a l).val,fun _ ↦ rfl⟩
    have inj := v.distinct u j
    rw [he] at inj
    change Function.Injective f at inj
    obtain ⟨t,ne⟩ := exists_ne i
    have z := (lift (f t)).mpr (Pi.single_eq_of_ne (inj.ne ne) _)
    have := (lift _).mp ((const _ ⟨i,rfl⟩ _ ⟨t,rfl⟩).trans z)
    simp at this

theorem localLive (v : S.Valid) (h : singletonLive S) (u : Fin b) (j : Fin k)
    (i : Fin (S.cols u)) (hi : i ∈ (S.slot u j).uses) :
    ∃ y ∈ bag S false u, y i = 1 := by
  by_contra! all
  have zero (y) (hy : y ∈ bag S false u) : y i = 0 :=
    (by decide : ∀ z : Bin, z ≠ 1 → z = 0) _ (all y hy)
  have ker : Pi.single i (1 : Bin) ∈ cycles (S.display u) := by
    rw [← dual_dual (cycles _)]
    exact mem_dual.mpr fun y hy ↦ by rw [dotProduct_single,zero y hy,zero_mul]
  have loop := (cycles_spec _ _).mp ker
  cases he : S.slot u j with
  | empty => rw [he] at hi; exact hi
  | single t =>
    rw [he] at hi
    obtain rfl : i = t := hi
    exact h u j i he loop
  | triple f =>
    rw [he] at hi
    obtain ⟨a,rfl⟩ := hi
    exact tripleLive v u j f he a loop

theorem transfer (v : S.Valid) (h : singletonLive S) {u w : Fin b} {j : Fin k}
    (size : arity (S.slot u j) = arity (S.slot w j)) (x : Local S u) (hx : x ∈ bag S false u) :
    ∃ y ∈ bag S false w, marker y (S.slot w j) = marker x (S.slot u j) := by
  have hit := localLive v h w j
  cases e : S.slot u j <;> cases d : S.slot w j <;> simp [e,d,arity] at size
  · exact ⟨0,Submodule.zero_mem _,rfl⟩
  · rename_i i t
    obtain ⟨z,hz,eq⟩ := hit t (by rw [d]; exact rfl)
    exact ⟨x i • z,Submodule.smul_mem _ _ hz,by simp [marker,eq]⟩
  rename_i f g
  let U := (bag S false w).map (raw (.triple g))
  have ev (y) (hy : y ∈ U) : PortChart.even y := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact Fabric.triangle v w j g d z hz
  exact Fabric.pin U ev _ (Fabric.triangle v u j f e x hx) fun i zero ↦ by
    obtain ⟨z,hz,eq⟩ := hit (g i) (by rw [d]; exact Set.mem_range_self _)
    exact absurd (eq.symm.trans (zero _ ⟨z,hz,rfl⟩)) one_ne_zero

private theorem splice {J : Finset (Fin k)} {j : Fin k} (fresh : j ∉ J)
    {x y : Words S} (hx : x ∈ lanes S false J) (hy : y ∈ lanes S false J)
    (eq : endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j y) :
    ∃ z ∈ lanes S false (insert j J), ∀ v,
      atNode S v z = atNode S v (if v ∈ S.tree.branch j then y else x) := by
  let z : Words S := fun s ↦ if s.1 ∈ S.tree.branch j then y s else x s
  have node (v : Fin b) :
      atNode S v z = atNode S v (if v ∈ S.tree.branch j then y else x) := by
    funext i
    by_cases h : v ∈ S.tree.branch j <;> simp [atNode,z,h]
  rw [mem_lanes] at hx hy
  refine ⟨z,mem_lanes.mpr ⟨?_,?_⟩,node⟩
  · intro v
    rw [node]
    split
    · exact hy.1 v
    exact hx.1 v
  intro l hl
  simp only [endWord,LinearMap.comp_apply,node]
  rcases mem_insert.mp hl with rfl|hl
  · rw [ite_eq_right (S.tree.outside _),ite_eq_left (S.tree.inside _)]
    exact eq
  have ne : j ≠ l := fun e ↦ fresh (e.symm ▸ hl)
  simp only [S.tree.cut j l ne]
  split
  · exact hy.2 l hl
  exact hx.2 l hl

private theorem partialLift (tree : S.Valid) (h : singletonLive S) (J : Finset (Fin k)) :
    ∀ u, ∀ y ∈ bag S false u, ∃ x ∈ lanes S false J, atNode S u x = y := by
  induction J using Finset.induction_on with
  | empty =>
    intro u y hy
    let x : Words S := fun s ↦ if h : s.1 = u then y (h ▸ s.2) else 0
    have here : atNode S u x = y := by funext i; simp [atNode,x]
    refine ⟨x,mem_lanes.mpr ⟨?_,by simp⟩,here⟩
    intro v
    by_cases e : v = u
    · subst v
      rwa [here]
    have zero : atNode S v x = 0 := by funext i; simp [atNode,x,e]
    rw [zero]
    exact Submodule.zero_mem _
  | @insert j J fresh ih =>
    intro u y hy
    obtain ⟨x,hx,here⟩ := ih u y hy
    -- Extend a second word anchored at the opposite endpoint of the new edge.
    have matchAt (v w : Fin b) (size : Signed.arity (S.slot v j) = Signed.arity (S.slot w j)) :
        ∃ z ∈ lanes S false J, endWord S w j z = endWord S v j x := by
      obtain ⟨c,hc,eq⟩ := transfer tree h size (atNode S v x) ((mem_lanes.mp hx).1 v)
      obtain ⟨z,hz,atw⟩ := ih w c hc
      refine ⟨z,hz,?_⟩
      rw [endWord,LinearMap.comp_apply,atw]
      exact eq
    by_cases side : u ∈ S.tree.branch j
    · obtain ⟨z,hz,eq⟩ := matchAt _ _ (tree.paired j).symm
      obtain ⟨w,hw,nodes⟩ := splice fresh hz hx eq
      exact ⟨w,hw,by rw [nodes,ite_eq_left side,here]⟩
    obtain ⟨z,hz,eq⟩ := matchAt _ _ (tree.paired j)
    obtain ⟨w,hw,nodes⟩ := splice fresh hx hz eq.symm
    exact ⟨w,hw,by rw [nodes,ite_eq_right side,here]⟩

theorem extendRow (v : S.Valid) (h : singletonLive S) (u : Fin b) :
    ∀ y ∈ bag S false u, ∃ x ∈ joined S false, atNode S u x = y :=
  partialLift v h univ u

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
