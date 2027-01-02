import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TreeWithTUBranchesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Absorption

variable {n k : ℕ} {D : Ports n k} {V : BinarySpace (Fin n)}
    {V₀ : BinarySpace D.Center} {W : ∀ j, BinarySpace (D.Side j)}

private theorem absorbingCenterPorts_aux_forms {p : ℕ} (hp : p = 0 ∨ p = 1 ∨ p = 3)
    (t : Fin p → ZMod 2) :
    (∀ x ∈ allowed p, t ⬝ᵥ x = 0) ∨ ∃ a, ∀ x ∈ allowed p, t ⬝ᵥ x = x a := by
  rcases hp with rfl | rfl | rfl
  · left
    simp [dotProduct]
  · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (t 0) with h | h
    · left
      simp [dotProduct, h]
    · exact .inr ⟨0, fun x _ ↦ by simp [dotProduct, h]⟩
  · have forms : ∀ a b c : ZMod 2, ∃ i : Fin 4, ∀ x y z : ZMod 2, x + y + z = 0 →
        a*x + b*y + c*z = if i = 0 then 0 else if i = 1 then x else if i = 2 then y else z :=
      by decide
    obtain ⟨i, hi⟩ := forms (t 0) (t 1) (t 2)
    have test (x : Fin 3 → ZMod 2) (hx : x ∈ allowed 3) :
        t ⬝ᵥ x = if i = 0 then 0 else if i = 1 then x 0 else if i = 2 then x 1 else x 2 := by
      rw [dotProduct, Fin.sum_univ_three]
      apply hi
      simpa [allowed, LinearMap.mem_ker, Fin.sum_univ_three] using hx
    fin_cases i
    · left
      exact test
    · exact .inr ⟨0, test⟩
    · exact .inr ⟨1, test⟩
    · exact .inr ⟨2, test⟩

private theorem absorbingCenterPorts_aux_kernel (P : D.Retained V₀)
    (h : D.Readings V₀ W) (j : Fin k) (x : Fin (D.p j) → ZMod 2)
    (hx : x ∈ allowed (D.p j)) (hz : ∀ a, x (P.keep j a) = 0) :
    x ∈ D.absorbed V₀ j := by
  let C : BinarySpace (Fin (D.p j)) :=
    (V₀ ⊓ LinearMap.ker (read (ZMod 2) (Subtype.val : ↥(Set.range (D.port j))ᶜ → D.Center))).map
      (read _ (D.port j))
  have mem (y) : y ∈ C ↔ y ∈ D.absorbed V₀ j := by
    constructor
    · rintro ⟨w, ⟨hw, h0⟩, rfl⟩
      refine ⟨w, hw, fun e he ↦ ?_, rfl⟩
      by_contra hn
      exact he (congrFun (LinearMap.mem_ker.mp h0) ⟨e, hn⟩)
    · rintro ⟨w, hw, hs, rfl⟩
      refine ⟨w, ⟨hw, LinearMap.mem_ker.mpr (funext fun e ↦ ?_)⟩, rfl⟩
      exact show w e = 0 from by_contra fun hn ↦ e.property (hs hn)
  have sub (y) (hy : y ∈ D.absorbed V₀ j) : y ∈ allowed (D.p j) := by
    obtain ⟨w, hw, _, rfl⟩ := hy
    rw [← (h j).2.2.2]
    exact ⟨w, hw, rfl⟩
  rw [← mem, ← Shared.Binary.dual_dual C]
  refine Shared.Binary.mem_dual.mpr fun t ht ↦ ?_
  rcases absorbingCenterPorts_aux_forms (h j).1 t with zero | ⟨a, ha⟩
  · exact zero x hx
  rw [ha x hx]
  have van : a ∈ Set.range (P.keep j) := by
    rw [P.range]
    intro y hy
    rw [← ha y (sub y hy), dotProduct_comm]
    exact Shared.Binary.mem_dual.mp ht _ ((mem y).mpr hy)
  obtain ⟨b, rfl⟩ := van
  exact hz b

private theorem absorbingCenterPorts_aux_join (P : D.Retained V₀)
    (h : D.Readings V₀ W) (join : D.Join V V₀ W) :
    P.reduced.Join V P.center (P.branch W) := by
  intro x
  rw [join]
  constructor
  · rintro ⟨z, w, ⟨hz, hw⟩, hx, hy⟩
    refine ⟨_, _, ⟨Submodule.mem_map_of_mem hz, fun j ↦
      ⟨Submodule.mem_map_of_mem (hw j).1, fun a ↦ (hw j).2 (P.keep j a)⟩⟩, hx, hy⟩
  · rintro ⟨_, w, ⟨⟨z, hz, rfl⟩, hw⟩, hx, hy⟩
    choose u hu eu using fun j ↦ Submodule.mem_map.mp (hw j).1
    let δ := fun j ↦ (u j ∘ Sum.inr) - (z ∘ D.port j)
    have fix (j) : δ j ∈ D.absorbed V₀ j := by
      apply absorbingCenterPorts_aux_kernel P h
      · apply Submodule.sub_mem
        · rw [← (h j).2.1]
          exact ⟨u j, hu j, rfl⟩
        · rw [← (h j).2.2.2]
          exact ⟨z, hz, rfl⟩
      · intro a
        exact sub_eq_zero.mpr ((congrFun (eu j) (.inr a)).trans ((hw j).2 a))
    choose c hc hs he using fix
    refine ⟨(show D.Center → ZMod 2 from z) + ∑ j, c j, u, ⟨V₀.add_mem hz (V₀.sum_mem fun j _ ↦ hc j), ?_⟩, ?_, ?_⟩
    · intro j
      refine ⟨hu j, fun a ↦ ?_⟩
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j]
      · have eq : u j (.inr a) - z (D.port j a) = c j (D.port j a) := congrFun (he j) a
        exact (sub_eq_iff_eq_add'.mp eq)
      · intro i _ hij
        by_contra hn
        obtain ⟨b, hb⟩ := hs i hn
        exact hij (congrArg (fun e : D.Center ↦ Sum.elim (fun _ ↦ j) Sigma.fst e) hb)
      · simp
    · intro e
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
      · exact hx e
      intro i _
      by_contra hn
      obtain ⟨a, ha⟩ := hs i hn
      cases ha
    · exact fun j e ↦ (hy j e).trans (congrFun (eu j).symm (.inl e))

private theorem absorbingCenterPorts_aux_realize (part : D.Partition)
    (join : D.Join V V₀ W) (ext : D.Extends V₀ W)
    (j : Fin k) (w : D.Side j → ZMod 2) (hw : w ∈ W j)
    (z : D.Center → ZMod 2) (hz : z ∈ V₀) (agree : ∀ a, w (.inr a) = z (D.port j a)) :
    ∃ x ∈ V, (∀ e : D.X j, x e = w (.inl e)) ∧
      (z = 0 → ∀ e : ↥(D.X j)ᶜ, x e = 0) := by
  obtain ⟨u, _, hu⟩ := ext z hz
  let v : ∀ i, D.Side i → ZMod 2 := if z = 0 then 0 else u
  have good (i) : v i ∈ W i ∧ ∀ a, v i (.inr a) = z (D.port i a) := by
    unfold v
    split
    · subst z
      exact ⟨(W i).zero_mem, fun _ ↦ rfl⟩
    exact hu i
  obtain ⟨x, hx, hy⟩ := absorbingCenterPorts_aux_glue part z (Function.update v j w)
  refine ⟨x, (join x).mpr ⟨z, _, ⟨hz, ?_⟩, hx, hy⟩, fun e ↦ ?_, ?_⟩
  · intro i
    by_cases he : i = j
    · subst i
      rw [Function.update_self]
      exact ⟨hw, agree⟩
    rw [Function.update_of_ne he]
    exact good i
  · rw [hy j e, Function.update_self]
  intro he e
  by_cases h : e.val ∈ ⋃ i, D.X i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    have ne : i ≠ j := by rintro rfl; exact e.property hi
    exact (hy i ⟨_, hi⟩).trans (by rw [Function.update_of_ne ne]; simp [v, he])
  · have hc : e.val ∈ D.E₀ := by rw [part.2]; exact h
    exact (hx ⟨_, hc⟩).trans (by rw [he]; rfl)

private theorem absorbingCenterPorts_aux_physical (P : D.Retained V₀)
    (part : D.Partition) (h : D.Readings V₀ W) (join : D.Join V V₀ W)
    (join' : P.reduced.Join V P.center (P.branch W))
    (ext : P.reduced.Extends P.center (P.branch W))
    (same : ∀ j, (P.branch W j).map (read _ Sum.inr) =
      P.center.map (read _ (P.reduced.port j))) :
    P.reduced.PhysicalParts V (P.branch W) := by
  intro j
  constructor
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, w, ⟨_, hw⟩, _, hy⟩ := (join' x).mp hx
      exact ⟨w j, (hw j).1, funext fun e ↦ (hy j e).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      have port := Submodule.mem_map_of_mem (f := read _ Sum.inr) hw
      rw [same] at port
      obtain ⟨z, hz, he⟩ := port
      obtain ⟨x, hx, hy, _⟩ := absorbingCenterPorts_aux_realize (D := P.reduced) part join' ext j w hw z hz
        (fun a ↦ congrFun he.symm a)
      exact ⟨x, hx, funext hy⟩
  intro y
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    obtain ⟨z, w, ⟨hz, hw⟩, hxz, hxw⟩ := (join x).mp hx
    have zero (e : Fin n) (he : e ∉ D.X j) : x e = 0 :=
      congrFun (LinearMap.mem_ker.mp h0) ⟨e, he⟩
    have support : Function.support z ⊆ Set.range (D.port j) := by
      rintro (e | ⟨i,a⟩) hn
      · exfalso
        apply hn
        rw [← hxz e]
        apply zero
        have hc : e.val ∉ ⋃ j, D.X j := part.2.subset e.property
        exact fun he ↦ hc (Set.mem_iUnion.mpr ⟨j, he⟩)
      · by_cases hi : i = j
        · subst i
          exact ⟨a, rfl⟩
        exfalso
        apply hn
        rw [show Sum.inr (Sigma.mk i a) = D.port i a from rfl, ← (hw i).2]
        apply (h i).2.2.1 _ (hw i).1 _ a
        intro e
        rw [← hxw i e]
        exact zero _ (Set.disjoint_left.mp (part.1 hi) e.property)
    refine ⟨_, Submodule.mem_map_of_mem (hw j).1, funext (hxw j), fun a ↦ ?_⟩
    have keep : P.keep j a ∈ Set.range (P.keep j) := ⟨a, rfl⟩
    rw [P.range] at keep
    exact ((hw j).2 _).trans (keep _ ⟨z, hz, support, rfl⟩)
  · rintro ⟨w, hw, rfl, h0⟩
    obtain ⟨x, hx, hy, hs⟩ := absorbingCenterPorts_aux_realize (D := P.reduced) part join' ext j w hw 0
      P.center.zero_mem h0
    exact ⟨x, ⟨hx, LinearMap.mem_ker.mpr (funext (hs rfl))⟩, funext hy⟩

/-- Claim 10.A (Ports that the center can absorb), Step 1 of Theorem B.
Assume the inexact pair with regular comparison, the graphic center and
its exact branches of order at most two, after any duality,
and retain the coordinates vanishing on Cⱼ. The projected spaces still join to
V, have precisely the projected readings, realize the projections and sections,
and allow every center vector to extend. -/
theorem absorbingCenterPorts {n k : ℕ} (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (D : Ports n k) (H₀ : Graph D.Center) (W : ∀ j, BinarySpace (D.Side j))
    (h : D.GraphicCenter L V H₀ W) (P : D.Retained H₀.cut) :
    let D' := P.reduced
    let V₀' := P.center
    let W' := P.branch W
    D'.Join V V₀' W' ∧
    (∀ j, V₀'.map (read _ (D'.port j)) = P.readings j ∧
      (W' j).map (read _ Sum.inr) = P.readings j ∧ D'.Determined j (W' j)) ∧
    D'.PhysicalParts V W' ∧ D'.Extends V₀' W' := by
  obtain ⟨_, _, part, _, _, _, _, readings, join⟩ := h
  have join' := absorbingCenterPorts_aux_join P readings join
  have ports (j) :
      P.center.map (read _ (P.reduced.port j)) = P.readings j ∧
      (P.branch W j).map (read _ Sum.inr) = P.readings j ∧
      P.reduced.Determined j (P.branch W j) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold Ports.Retained.center Ports.Retained.readings
      erw [← (readings j).2.2.2, ← Submodule.map_comp, ← Submodule.map_comp]; rfl
    · unfold Ports.Retained.branch Ports.Retained.readings
      erw [← (readings j).2.1, ← Submodule.map_comp, ← Submodule.map_comp]; rfl
    · rintro _ ⟨w, hw, rfl⟩ he a
      exact (readings j).2.2.1 w hw he (P.keep j a)
  have same (j) := (ports j).2.1.trans (ports j).1.symm
  have ext : P.reduced.Extends P.center (P.branch W) := by
    intro z hz
    have ready (j) : z ∘ P.reduced.port j ∈ (P.branch W j).map (read _ Sum.inr) := by
      rw [same j]
      exact ⟨z, hz, rfl⟩
    choose w hw he using fun j ↦ Submodule.mem_map.mp (ready j)
    exact ⟨w, hz, fun j ↦ ⟨hw j, fun a ↦ congrFun (he j) a⟩⟩
  exact ⟨join', ports, absorbingCenterPorts_aux_physical P part readings join join' ext same, ext⟩

end Absorption
end GroupOptimization.DeltaModularIP
end
