import GeneralDeltaChallenges.CliqueFocus
import GeneralDeltaIP.SignedEars.Basic
import GeneralDeltaIP.WingCost.Basic

/-! # Connectivity of folded components through exterior contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function Signed Finset
open scoped Classical

variable {E M : Type} {A : Space E} {tag : E → E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {x : Bits E} {v : M} {O : Set M}

theorem Independent.boundary_witness [Fintype E] (split : Independent A tag)
    (hx : x ∈ A) (hit : f x v ≠ 0) : ∃ e ∈ support x, v ∈ boundary A tag f (tag e) := by
  let w (i : E) := (tag ⁻¹' {i}).indicator x
  have total : ∑ i, w i = x := by
    funext e
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem (tag e) (mem_univ _)]
    · exact Set.indicator_of_mem (show e ∈ tag ⁻¹' {tag e} from rfl) x
    intro i _ ne
    exact Set.indicator_of_notMem (show e ∉ tag ⁻¹' {i} from Ne.symm ne) x
  simp only [← total,map_sum,Finset.sum_apply] at hit
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  have mem : w i ∈ privateSpace A tag i :=
    Wing.mem_center_iff.mpr ⟨split {i} x hx,fun _ he ↦ Set.indicator_of_notMem he x⟩
  have nz : w i ≠ 0 := fun eq ↦ hi (by rw [eq,map_zero]; rfl)
  obtain ⟨e,he⟩ := Function.ne_iff.mp nz
  have inside : e ∈ tag ⁻¹' {i} := by
    by_contra out
    exact he (Set.indicator_of_notMem out x)
  refine ⟨e,fun zero ↦ he ((Set.indicator_of_mem inside x).trans zero),?_⟩
  rw [show tag e = i from inside]
  exact ⟨_,⟨w i,mem,rfl⟩,hi⟩

namespace Coupled

variable {T : E → Set M} {i j l : E}

theorem via (h : Coupled T O i j) (hv : v ∈ O) (hj : v ∈ T j) (hl : v ∈ T l) :
    Coupled T O i l := by
  have first := Signed.Joined.extend h (z := Sum.inl v) (b := 0)
    (show (stars T).adj (.inr j) (.inl v) 0 from ⟨hj,trivial⟩) hv
  exact first.extend (z := Sum.inr l) (b := 0) ⟨hl,trivial⟩ trivial

/-- No exterior coordinate can receive a contribution from both sides
of a union of whole connected components of the exterior graph. -/
theorem closed [Fintype E] (split : Independent A tag) (f : Bits E →ₗ[ZMod 2] Bits M)
    (O : Set M) (i : E) :
    ClosedOn (fold A f O) (tag ⁻¹' {j | Coupled (boundary A tag f) O i j}) := by
  let S := {j | Coupled (boundary A tag f) O i j}
  intro x hx
  let y := (tag ⁻¹' S).indicator x
  have hy : y ∈ A := split S x hx.1
  refine ⟨hy,LinearMap.mem_ker.mpr ?_⟩
  funext v
  have zero : f x v = 0 := congrFun (LinearMap.mem_ker.mp hx.2) v
  change f y v = 0
  by_contra hit
  obtain ⟨e,he,ve⟩ := split.boundary_witness hy hit
  have inside : tag e ∈ S := by
    by_contra out
    exact he (Set.indicator_of_notMem (show e ∉ tag ⁻¹' S from out) x)
  have other : f (x-y) v ≠ 0 := by
    rw [map_sub,Pi.sub_apply,zero,zero_sub,neg_ne_zero]
    exact hit
  obtain ⟨d,hd,vd⟩ := split.boundary_witness (A.sub_mem hx.1 hy) other
  have reach : d ∈ tag ⁻¹' S := via inside v.property ve vd
  exact hd (sub_eq_zero.mpr (Set.indicator_of_mem reach x).symm)

end Coupled

theorem foldConnections : FoldConnections := by
  intro E M _ A tag t f O split pieces e e' eq
  let S := tag ⁻¹' {j | Coupled (boundary A tag f) O (tag e) j}
  let D := t ⁻¹' {t e}
  have inside : e ∈ S := Signed.Joined.refl trivial
  have component : Component (fold A f O) D := pieces.2 e
  have closed : ClosedOn (fold A f O) (D ∩ S) := by
    intro x hx
    have same : (D ∩ S).indicator x = D.indicator (S.indicator x) := by
      funext i
      by_cases hi : i ∈ D <;> simp [Set.indicator,hi]
    rw [same]
    exact component.2.1 _ (Coupled.closed split f O (tag e) x hx)
  have all := component.2.2 _ Set.inter_subset_left ⟨e,rfl,inside⟩ closed
  exact (all.symm.subset (show e' ∈ D from eq.symm)).2

end GroupOptimization.GeneralDeltaIP.Clique
