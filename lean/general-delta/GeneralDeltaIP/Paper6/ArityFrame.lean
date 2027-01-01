import GeneralDeltaIP.Paper6.ArityRigid

/-! # Deleting the auxiliary labels from a two-level partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E H R : Type} {A : Space E} {U : Space H} {K : Set H} {D : Set E}
  {g : Bits E →ₗ[F] Bits R} {u : E → H} {q p : H → H}

/-- A physical presentation inside a binary host. All anchor-parallel
classes lie entirely in the private domain. -/
structure Frame (A : Space E) (g : Bits E →ₗ[F] Bits R) (U : Space H)
    (u : E → H) (K : Set H) : Prop where
  labels : Injective u
  pos : Set.range u = Kᶜ
  red : Redundant U K
  ker : LinearMap.ker g ≤ A
  order : ∀ D, width A g D = cutOrder U (u '' D)
  pass : ∀ S, One K S → cutOrder U S ≤ 1 → ¬ Disjoint K S → keep A (u ⁻¹' S) ≤ A

theorem Uniform.single {Y : Set H} (a : Uniform p Y) (sub : u '' D ⊆ Y) :
    Single (p ∘ u) D :=
  fun i hi j hj ↦ a (sub ⟨i,hi,rfl⟩) (sub ⟨j,hj,rfl⟩)

theorem Three.push (d : Three (q ∘ u) D) : Triple q (u '' D) := by
  obtain ⟨x,hx,y,hy,z,hz,ne⟩ := d
  exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,ne⟩

namespace Frame

variable (h : Frame A g U u K)
include h

theorem dis (D : Set E) : Disjoint K (u '' D) := by
  rw [Set.disjoint_right]
  rintro _ ⟨i,_,rfl⟩
  exact show u i ∈ Kᶜ from h.pos ▸ (show u i ∈ Set.range u from ⟨i,rfl⟩)

theorem cover {j} (sub : D ⊆ fiber (p ∘ u) j)
    (w : Whole (q ∘ u) D) (coarse : ∀ ⦃x y⦄, q x = q y → p x = p y)
    (out : Disjoint K (fiber p j)) : Whole q (u '' D) := by
  rintro _ y eq ⟨i,hi,rfl⟩
  have hy : y ∈ fiber p j := (coarse eq).symm.trans (sub hi)
  have mem : y ∈ Set.range u := h.pos.symm ▸
    (show y ∈ Kᶜ from Set.disjoint_right.mp out hy)
  obtain ⟨z,rfl⟩ := mem
  exact ⟨z,w eq hi,rfl⟩

theorem trim (p : H → H) (j) :
    u '' fiber (p ∘ u) j = fiber p j \ K := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,Set.disjoint_right.mp (h.dis _) ⟨x,hx,rfl⟩⟩
  rintro ⟨hy,out⟩
  obtain ⟨i,rfl⟩ := (show y ∈ Set.range u by rwa [h.pos])
  exact ⟨i,hy,rfl⟩

theorem three {j} (out : Disjoint K (fiber p j)) (t : Triple q (fiber p j)) :
    Three (q ∘ u) (fiber (p ∘ u) j) := by
  have mem (i) (hi : i ∈ fiber p j) : i ∈ Set.range u := by
    rw [h.pos]
    exact Set.disjoint_right.mp out hi
  obtain ⟨x,hx,y,hy,z,hz,ne⟩ := t
  obtain ⟨i,rfl⟩ := mem x hx
  obtain ⟨k,rfl⟩ := mem y hy
  obtain ⟨l,rfl⟩ := mem z hz
  exact ⟨i,hx,k,hy,l,hz,ne⟩

theorem outside (upper : Upper U K q p) {j}
    (miss : ¬ keep A (fiber (p ∘ u) j) ≤ A) : Disjoint K (fiber p j) := by
  by_contra bad
  obtain ⟨i,eq,_⟩ := upper.first bad
  apply miss
  change keep A (u ⁻¹' fiber p j) ≤ A
  exact h.pass _ (eq.symm ▸ upper.lower.anchor _) (eq.symm ▸ upper.lower.thin _) bad

theorem collection (upper : Upper U K q p) (w : Whole (p ∘ u) D)
    (miss : ∀ i ∈ D, ¬ keep A (fiber (p ∘ u) ((p ∘ u) i)) ≤ A) : Whole p (u '' D) := by
  rintro _ y eq ⟨i,hi,rfl⟩
  have out := h.outside upper (miss i hi)
  have mem : y ∈ Set.range u := by
    rw [h.pos]
    exact Set.disjoint_right.mp out eq.symm
  obtain ⟨z,rfl⟩ := mem
  exact ⟨z,w eq hi,rfl⟩

end Frame

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
