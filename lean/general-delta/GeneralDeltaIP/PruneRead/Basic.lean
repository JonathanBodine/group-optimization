import GeneralDeltaChallenges.PruneGrid
import GeneralDeltaIP.GridRead.Results

/-! # Reading a coordinate minor from a projection -/

namespace GroupOptimization.GeneralDeltaIP.Prune.LineRead

open Binary Grid Relations Function
open scoped Classical

variable {n m : ℕ} {r s : Fin (m+1) ↪o Fin (n+1)}
    {a b : Fin m → Fin n} {p q : Fin (n+1) → Fin (m+1)}

/-- Projection is harmless if all pins and output coordinates survive. -/
theorem retained {E I : Type} {U : Space E} {V : Space I} {P S : Set E}
    {f : I → E} (inj : Injective f) (sub : P ⊆ S) (inside : ∀ i, f i ∈ S)
    (off : ∀ i, f i ∉ P) (eq : pinRead U P f = V) :
    HasMinor (project U S) V := by
  let g : I → S := fun i ↦ ⟨_,inside i⟩
  have gi : Injective g := fun _ _ h ↦ inj (congrArg Subtype.val h)
  refine (readMinor _ _).mpr ⟨Subtype.val ⁻¹' P,g,gi,fun i ↦ off i,?_⟩
  rw [← eq]
  ext x
  rw [mem_pinRead,mem_pinRead]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hy
    exact ⟨z,hz,fun i hi ↦ zero ⟨i,sub hi⟩ hi,rfl⟩
  rintro ⟨z,hz,zero,rfl⟩
  exact ⟨_,mem_project.mpr ⟨z,hz,rfl⟩,fun i hi ↦ zero _ hi,rfl⟩

def edge (r s : Fin (m+1) ↪o Fin (n+1)) (a b : Fin m → Fin n) : Edge m → Edge n :=
  Sum.map (Prod.map a s) (Prod.map r b)

def vertex (r s : Fin (m+1) ↪o Fin (n+1)) : Vertex m → Vertex n :=
  Prod.map r s

/-- Along each selected line pin every segment except the axis positions. -/
def pins (r s : Fin (m+1) ↪o Fin (n+1)) (a b : Fin m → Fin n) : Set (Edge n) :=
  {e | Sum.elim (fun i ↦ i.2 ∈ Set.range s ∧ i.1 ∉ Set.range a)
    (fun j ↦ j.1 ∈ Set.range r ∧ j.2 ∉ Set.range b) e}

theorem edge_inj (hr : Axis r a p) (hs : Axis s b q) : Injective (edge r s a b) := by
  rintro (x|x) (y|y) eq
  · obtain ⟨h,k⟩ := Prod.mk.inj (Sum.inl.inj eq)
    exact congrArg Sum.inl (Prod.ext (hr.inj h) (s.injective k))
  · cases eq
  · cases eq
  obtain ⟨h,k⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact congrArg Sum.inr (Prod.ext (r.injective h) (hs.inj k))

theorem vertex_inj : Injective (vertex r s) := by
  intro x y eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  exact Prod.ext (r.injective h) (s.injective k)

theorem sub : pins r s a b ⊆ lines r s := by
  rintro (e|e) h <;> exact h.1

theorem inside (e : Edge m) : edge r s a b e ∈ lines r s := by
  cases e <;> exact ⟨_,rfl⟩

theorem off (e : Edge m) : edge r s a b e ∉ pins r s a b := by
  cases e <;> exact fun h ↦ h.2 ⟨_,rfl⟩

end GroupOptimization.GeneralDeltaIP.Prune.LineRead
