import GeneralDeltaIP.MarkFlags.Read
import GeneralDeltaIP.MarkLayout.Basic

/-! # Extending one block to a word supported on its pad -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Layers

open Binary Wing
open scoped Classical

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {D : Fin n → Set ι} {g : Fin n → Ports ι} {f : Fin n → Fin 3 → ι}
  {b : Fin n → Bool} {i : Fin n}

theorem assemble (lay : Layout D f)
    (ports : ∀ j, Boundary B (D j) (g j) ∧ Local (D j) (g j))
    {y : ι → ZMod 2} (hy : y ∈ B) {z : Fin 3 → ZMod 2}
    (eq : ∀ j, g i j y = decode (b i) z j) :
    ∃ u ∈ assembly B D f g (shape b), (∀ a ∉ pad D f i, u a = 0) ∧
      (∀ a ∈ D i, u a = y a) ∧ ∀ j, u (f i j) = z j := by
  let u := fun a ↦ if ha : a ∈ Set.range (f i) then z ha.choose else (D i).indicator y a
  have off (a) (ha : a ∉ pad D f i) : u a = 0 := by
    have h : a ∉ Set.range (f i) := fun h ↦ ha (.inr h)
    exact (dite_eq_right h).trans (Set.indicator_of_notMem (fun h ↦ ha (.inl h)) y)
  have block (a) (ha : a ∈ D i) : u a = y a := by
    have h := Set.disjoint_left.mp (lay.apart i) ha
    exact (dite_eq_right h).trans (Set.indicator_of_mem ha y)
  have extval (j) : u (f i j) = z j := by
    have h : f i j ∈ Set.range (f i) := ⟨_,rfl⟩
    exact (dite_eq_left h).trans (congrArg z (lay.inj i h.choose_spec))
  have away (k) (ne : k ≠ i) (a) (ha : a ∈ pad D f k) : u a = 0 :=
    off a (Set.disjoint_left.mp (lay.separate k i ne) ha)
  refine ⟨u,mem_assembly.mpr ⟨fun a ha ↦ off a (fun h ↦ ha (Set.mem_iUnion.mpr ⟨i,h⟩)),?_,?_⟩,
    off,block,extval⟩
  · intro k
    by_cases h : k = i
    · subst k
      exact mem_project.mpr ⟨y,hy,funext fun a ↦ (block _ a.property).symm⟩
    exact mem_project.mpr ⟨0,B.zero_mem,funext fun a ↦ (away k h _ (.inl a.property)).symm⟩
  intro k
  change g k 2 u = g k 0 u + g k 1 u ∧
    ∀ j, g k j u = decode (b k) (u ∘ f k) j
  by_cases h : k = i
  · subst k
    have read := (ports i).2 _ _ block
    have vals : u ∘ f i = z := funext extval
    rw [read,read,read,vals]
    exact ⟨parity (ports i).1 hy,fun j ↦ (read j).trans (eq j)⟩
  have zero (j) : g k j u = 0 :=
    ((ports k).2 u 0 (fun a ha ↦ away k h a (.inl ha)) j).trans (map_zero _)
  have vals : u ∘ f k = 0 := funext fun j ↦ away k h _ (.inr ⟨j,rfl⟩)
  simp [zero, vals]

end GroupOptimization.GeneralDeltaIP.Mark.Layers
