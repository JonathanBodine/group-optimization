import GeneralDeltaChallenges.CellMinor
import GeneralDeltaIP.Pair.Cells
import GeneralDeltaIP.Binary.Projection

/-! # Eliminating a public pair

Subtracting a multiple of a public pair clears one of its coordinates.
On a cell that uses this coordinate, at most one new vertex appears
while the eliminated vertex disappears. Other cells are unchanged.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Pair.CellMinor

open Binary Function Finset
open scoped Classical

variable {ι V C : Type} {A : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}
    {x : ι → ZMod 2} {u : V} {S : Set ι}

def merge (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (x : ι → ZMod 2) (u : V) :=
  f - ((LinearMap.proj u).comp f).smulRight (f x)

theorem merge_apply (y : ι → ZMod 2) : merge f x u y = f y - f y u • f x := rfl

theorem merge_zero (hu : f x u ≠ 0) (y : ι → ZMod 2) : merge f x u y u = 0 := by
  have one : f x u = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hu
  simp [merge_apply,one]

/-- If x vanishes on the retained labels, the extra kernel words
are corrected by x without changing their retained coordinates. -/
theorem project_merge (hx : x ∈ A) (hs : restrictCoords (ZMod 2) S x = 0) (u : V) :
    project (A ⊓ LinearMap.ker (merge f x u)) S = project (A ⊓ LinearMap.ker f) S := by
  ext v
  constructor
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    refine mem_project.mpr ⟨y - f y u • x,⟨A.sub_mem hy (A.smul_mem _ hx),?_⟩,?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub,map_smul]
      exact LinearMap.mem_ker.mp h
    rw [map_sub,map_smul,hs,smul_zero,sub_zero]
  rintro ⟨y,⟨hy,h⟩,rfl⟩
  refine mem_project.mpr ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
  simp [merge_apply,LinearMap.mem_ker.mp h]

variable [Fintype V]

theorem cells_merge (h : Cells A tag f) (hx : x ∈ A) (hu : f x u ≠ 0)
    (pair : Nat.card (support (f x)) ≤ 2) : Cells A tag (merge f x u) := by
  refine ⟨h.1,?_,?_⟩
  · intro y hy
    simp only [merge_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,
      ← mul_sum,h.2.1 y hy,h.2.1 x hx,mul_zero,sub_zero]
  intro c
  obtain ⟨W,hw,sub⟩ := h.2.2 c
  by_cases hw' : u ∈ W
  · refine ⟨(W ∪ support (f x)) \ {u},?_,?_⟩
    · change ((W ∪ support (f x)) \ {u}).ncard ≤ 3
      change W.ncard ≤ 3 at hw
      change (support (f x)).ncard ≤ 2 at pair
      rw [Set.ncard_sdiff_singleton_of_mem (Or.inl hw')]
      have inter : 0 < (W ∩ support (f x)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨u,hw',hu⟩
      have := Set.ncard_union_add_ncard_inter W (support (f x))
      omega
    intro y hy hc v hv
    refine ⟨?_,fun eq ↦ hv ((show v = u from eq).symm ▸ merge_zero hu y)⟩
    by_contra hn
    have a : f y v = 0 := by_contra fun hne ↦ hn (Or.inl (sub y hy hc hne))
    have b : f x v = 0 := by_contra fun hne ↦ hn (Or.inr hne)
    exact hv (by simp [merge_apply,a,b])
  refine ⟨W,hw,fun y hy hc ↦ ?_⟩
  have zero : f y u = 0 := by_contra fun hn ↦ hw' (sub y hy hc hn)
  simpa only [merge_apply,zero,zero_smul,sub_zero] using sub y hy hc

end GroupOptimization.GeneralDeltaIP.Pair.CellMinor
