import GeneralDeltaChallenges.BoxGrid
import GeneralDeltaIP.InteriorSeries.Results
import GeneralDeltaIP.InteriorStars.Basic
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Extra edges that cost at most one grid coordinate -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Binary Function Relations Grid Replication Interior Block Wing Mark.PanelDuality
open scoped Classical

private theorem cheap_units {E I : Type} [Fintype E] {U : Space E} {P : Set E} {g : I → E}
    (inj : Injective g) (off : ∀ i, g i ∉ P)
    (cheap : ∀ e ∈ P, (∀ y ∈ center U (P ∪ Set.range g)ᶜ, y e = 0) ∨
      ∃ i, ∀ y ∈ center U (P ∪ Set.range g)ᶜ, y e = y (g i)) :
    Units (dual U) P g := by
  intro e he
  have candidate : ∃ w ∈ dual (center U (P ∪ Set.range g)ᶜ),
      Set.EqOn w (Pi.single e 1) P ∧ (w ∘ g = 0 ∨ ∃ i, w ∘ g = Pi.single i 1) := by
    have ne (i) : g i ≠ e := fun h ↦ off i (h.symm ▸ he)
    rcases cheap e he with zero|⟨i,eq⟩
    · refine ⟨Pi.single e 1,mem_dual.mpr ?_,fun _ _ ↦ rfl,.inl ?_⟩
      · intro y hy
        rw [dotProduct_single,mul_one,zero y hy]
      exact funext fun j ↦ Pi.single_eq_of_ne (ne j) _
    refine ⟨Pi.single e 1 + Pi.single (g i) 1,mem_dual.mpr ?_,?_,.inr ⟨i,?_⟩⟩
    · intro y hy
      rw [dotProduct_add,dotProduct_single,dotProduct_single,eq y hy,
        CharTwo.add_self_eq_zero]
    · intro d hd
      have h : d ≠ g i := fun eq ↦ off i (eq ▸ hd)
      simp [h]
    funext j
    simp [Pi.single_apply,ne,inj.eq_iff]
  obtain ⟨w,hw,pin,marked⟩ := candidate
  obtain ⟨x,hx,agree⟩ := dual_center.mp hw
  refine ⟨x,hx,fun d hd ↦ (agree d (fun h ↦ h (.inl hd))).trans (pin hd),?_⟩
  have same : x ∘ g = w ∘ g := funext fun j ↦
    agree _ (fun h ↦ h (.inr (Set.mem_range_self j)))
  rwa [same]

theorem cheapSeries : CheapSeries := by
  intro E I _ _ n a z l f il ends inj cheap
  let U := LinearMap.range (Clique.cuts a z)
  let P := (Set.range l)ᶜ
  let g := l ∘ f
  have val (x : Bits (Vertex n)) (e) : Clique.cuts a z x (l e) = difference n x e := by
    rw [value]
    rcases ends e with ⟨h,k⟩|⟨h,k⟩ <;> simp [Clique.cuts,h,k,add_comm]
  have grid : copies U l = gradient n := by
    unfold copies U Grid.gradient
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun x ↦ funext (val x))
  have target : pinRead (dual U) P g = copies (dual (gradient n)) f := by
    have eq : center U ∅ = U := by ext; simp [mem_center_iff]
    have d := dual_copies (V := U) (H := ∅) il (fun i ↦ Set.notMem_empty _)
    rw [eq,Set.empty_union,grid] at d
    rw [d,copies_comp]
    rfl
  have off (i) : g i ∉ P := fun h ↦ h (Set.mem_range_self (f i))
  rw [← target]
  apply seriesOfUnits _ _ _ (il.comp inj) off
  apply cheap_units (il.comp inj) off
  have quiet (y) (hy : y ∈ center U (P ∪ Set.range g)ᶜ) :
      ∃ x, Quiet f x ∧ Clique.cuts a z x = y := by
    obtain ⟨⟨x,rfl⟩,zero⟩ := mem_center_iff.mp hy
    refine ⟨x,?_,rfl⟩
    intro e miss
    rw [← val]
    apply zero
    rintro (h|⟨i,hi⟩)
    · exact h (Set.mem_range_self e)
    exact miss ⟨i,il hi⟩
  intro e _
  rcases cheap e with zero|⟨i,eq⟩
  · left
    intro y hy
    obtain ⟨x,hx,rfl⟩ := quiet y hy
    change x (a e) + x (z e) = 0
    rw [zero x hx,CharTwo.add_self_eq_zero]
  refine .inr ⟨i,fun y hy ↦ ?_⟩
  obtain ⟨x,hx,rfl⟩ := quiet y hy
  exact (eq x hx).trans (val x (f i)).symm

end GroupOptimization.GeneralDeltaIP.BoxGrid
