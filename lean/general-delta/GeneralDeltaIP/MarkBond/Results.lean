import GeneralDeltaIP.MarkBond.Cut
import GeneralDeltaIP.WingSize.Results
import GeneralDeltaIP.WingTriple.Results

/-! # A dual triangle is a vertex star

On the shore without internal edges, choose one endpoint of the first
marked edge. Its vertex indicator gives a nonzero tension supported on
the triple. Three-connectivity forces it to use all three edges and
excludes parallel edges to the same neighbor.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Function
open scoped Classical

namespace Bond

variable {ι V : Type} {G : Ends ι V} {e : Fin 3 → ι}

theorem endpoint {p : V → ZMod 2} {d : ZMod 2}
    (cut : ∀ j, j ∈ Set.range e ↔ p (G.head j) ≠ p (G.tail j))
    (empty : interior G p d = ∅) :
    ∃ u, Incident G (e 0) u ∧ ∀ j, Incident G j u → j ∈ Set.range e := by
  have diff := (cut (e 0)).mp ⟨0,rfl⟩
  have pick : ∃ u, Incident G (e 0) u ∧ p u = d := by
    rcases (by decide : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c) _ _ d diff with h | h
    · exact ⟨G.head (e 0),.inr rfl,h⟩
    exact ⟨G.tail (e 0),.inl rfl,h⟩
  obtain ⟨u,hu,eq⟩ := pick
  refine ⟨u,hu,fun j hj ↦ (cut j).mpr fun same ↦ ?_⟩
  have mem : j ∈ interior G p d := by
    rcases hj with h | h
    · exact ⟨same.trans ((congrArg p h).trans eq),(congrArg p h).trans eq⟩
    exact ⟨(congrArg p h).trans eq,same.symm.trans ((congrArg p h).trans eq)⟩
  rw [empty] at mem
  exact mem

variable [Fintype ι]

theorem all_incident (hc : ThreeConnected (tension G)) (inj : Injective e) {u : V}
    (hu : Incident G (e 0) u) (outside : ∀ j, Incident G j u → j ∈ Set.range e)
    (distinct : ∀ i, G.head (e i) ≠ G.tail (e i)) :
    ∀ i, Incident G (e i) u := by
  let x := G.diff (Pi.single u 1)
  have nz : x (e 0) ≠ 0 := by
    have ne := distinct 0
    rcases hu with h | h
    · rw [h] at ne
      simp [x,Ends.diff,h,ne]
    rw [h] at ne
    simp [x,Ends.diff,h,ne.symm]
  intro i
  by_contra miss
  have size : Nat.card ↥(Set.range e \ {e i}) = 2 := by
    rw [Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem (Set.mem_range_self i),
      Set.ncard_range_of_injective inj,Nat.card_fin]
  have supp : support x ⊆ Set.range e \ {e i} := by
    intro j hj
    have hit : Incident G j u := by
      by_contra h
      exact hj (by simp [x,Ends.diff,not_or.mp h |>.1,not_or.mp h |>.2])
    exact ⟨outside j hit,fun eq ↦ miss ((show j = e i from eq) ▸ hit)⟩
  exact nz (congrFun (Wing.Triple.no_pair hc size ⟨_,rfl⟩ supp) (e 0))

theorem neighbors (hc : ThreeConnected (tension G)) (inj : Injective e) {u : V}
    (hit : ∀ i, Incident G (e i) u) (distinct : ∀ i, G.head (e i) ≠ G.tail (e i)) :
    ∃ a : Fin 3 → V, Injective a ∧ (∀ i, a i ≠ u) ∧ ∀ i, Meets G (e i) u (a i) := by
  have pick (i) : ∃ a, a ≠ u ∧ Meets G (e i) u a := by
    rcases hit i with h | h
    · exact ⟨_,fun eq ↦ distinct i (eq.trans h.symm),.inl ⟨h,rfl⟩⟩
    exact ⟨_,fun eq ↦ distinct i (h.trans eq.symm),.inr ⟨rfl,h⟩⟩
  choose a ne meets using pick
  have value (v : V → ZMod 2) (i) : G.diff v (e i) = v (a i) - v u := by
    change v (G.head (e i)) - v (G.tail (e i)) = _
    rcases meets i with h | h
    · rw [h.1,h.2]
    rw [h.1,h.2]
    exact (by decide : ∀ x y : ZMod 2, x - y = y - x) _ _
  refine ⟨a,?_,ne,meets⟩
  intro i j eq
  apply inj
  apply (Wing.simple_connected hc).distinct _ (Set.mem_univ _) _ (Set.mem_univ _)
  rintro _ ⟨v,rfl⟩
  rw [value,value,eq]

end Bond

theorem star : Star := by
  intro ι V _ _ G e internal large tri
  have hc : ThreeConnected (tension G) := ⟨internal.1,fun S ↦ (internal.2 S).1⟩
  obtain ⟨p,cut⟩ := Bond.potential tri
  obtain ⟨d,empty⟩ := Bond.empty_shore internal large tri.1 cut
  obtain ⟨u,hu,outside⟩ := Bond.endpoint cut empty
  have ne (i) : G.head (e i) ≠ G.tail (e i) := fun h ↦
    (cut (e i)).mp ⟨i,rfl⟩ (congrArg p h)
  have hit := Bond.all_incident hc tri.1 hu outside ne
  obtain ⟨a,inj,apart,edges⟩ := Bond.neighbors hc tri.1 hit ne
  exact ⟨u,a,inj,apart,edges,outside⟩

end GroupOptimization.GeneralDeltaIP.Mark
