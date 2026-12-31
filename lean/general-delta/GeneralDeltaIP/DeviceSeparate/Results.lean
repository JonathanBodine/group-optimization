import GeneralDeltaIP.DeviceSeparate.Separate
import GeneralDeltaIP.WingCost.Basic

/-! # Solving the slot equations by extension in the private space -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Matrix Binary Function Relations Block
open scoped Classical

variable {E M I : Type} [Fintype E] {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {B : Set E} {a : I → M}

private theorem solve {y : Bits E} (hy : y ∈ Y) (v : Bits E) (D : Set E) :
    (∃ x ∈ Y, f x = f y ∧ Set.EqOn x v D) ↔
    ∀ z ∈ equations Y f, support z ⊆ D → z ⬝ᵥ y = z ⬝ᵥ v := by
  constructor
  · rintro ⟨x,hx,eq,same⟩ z hz sub
    have diff : y - x ∈ Y ⊓ LinearMap.ker f :=
      ⟨Y.sub_mem hy hx,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
    have dot := mem_dual.mp hz _ diff
    rw [dotProduct_comm, dotProduct_sub,sub_eq_zero] at dot
    refine dot.trans (Finset.sum_congr rfl ?_)
    intro e _
    by_cases zero : z e = 0
    · rw [zero,zero_mul,zero_mul]
    rw [same (sub zero)]
  intro tests
  let W := (Y ⊓ LinearMap.ker f) ⊔ center (⊤ : Space E) D
  have diff : v - y ∈ W := by
    rw [← dual_dual W,mem_dual]
    intro z hz
    unfold W at hz
    rw [dual_sup] at hz
    have sub : support z ⊆ D := by
      intro e he
      by_contra out
      have one : Pi.single e (1 : ZMod 2) ∈ center (⊤ : Space E) D :=
        Wing.mem_center_iff.mpr ⟨Submodule.mem_top,fun i hi ↦
          Pi.single_eq_of_ne (fun eq : i = e ↦ out (eq ▸ hi)) _⟩
      have zero := mem_dual.mp hz.2 _ one
      rw [single_dotProduct,one_mul] at zero
      exact he zero
    rw [dotProduct_sub,tests z hz.1 sub,sub_self]
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp diff
  refine ⟨y+u,Y.add_mem hy hu.1,by rw [map_add,LinearMap.mem_ker.mp hu.2,add_zero],?_⟩
  intro e he
  have at_e := congrFun eq e
  rw [Pi.add_apply,(Wing.mem_center_iff.mp hw).2 e he,add_zero,Pi.sub_apply] at at_e
  rw [Pi.add_apply,at_e,add_sub_cancel]

theorem slots_iff [Fintype I] {op : Bits I →ₗ[ZMod 2] Bits I} (h : Slots Y f B a op) :
    ∃ P ⊆ B, ∃ l : I → E, Injective l ∧ Set.range l ⊆ B ∧ Disjoint P (Set.range l) ∧
      ∀ y ∈ Y, ∀ w, (∃ x ∈ center Y P, f x = f y ∧ x ∘ l = w) ↔ op w = f y ∘ a := by
  obtain ⟨D,sub,l,inj,inside,tests⟩ := h
  refine ⟨D \ Set.range l,Set.sdiff_subset.trans sub,l,inj,inside.trans sub,
    Set.disjoint_left.mpr (fun _ hx ↦ hx.2),?_⟩
  intro y hy w
  let v : Bits E := ∑ i, Pi.single (l i) (w i)
  have hit (i) : v (l i) = w i := by
    unfold v
    rw [Finset.sum_apply,Fintype.sum_eq_single i,Pi.single_eq_same]
    exact fun j ne ↦ Pi.single_eq_of_ne (fun eq ↦ ne (inj eq.symm)) _
  have zero (e) (out : e ∉ Set.range l) : v e = 0 := by
    unfold v
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun eq ↦ out ⟨i,eq.symm⟩) _
  have dot (z : Bits E) : z ⬝ᵥ v = (z ∘ l) ⬝ᵥ w := by
    simp only [v,dotProduct_sum,dotProduct_single]
    rfl
  rw [← tests y hy w]
  simp_rw [← dot]
  rw [← solve hy v D]
  constructor
  · rintro ⟨x,hx,eq,same⟩
    obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
    refine ⟨x,mem,eq,?_⟩
    intro e he
    by_cases h : e ∈ Set.range l
    · obtain ⟨i,rfl⟩ := h
      exact (congrFun same i).trans (hit i).symm
    exact (off e ⟨he,h⟩).trans (zero e h).symm
  rintro ⟨x,hx,eq,same⟩
  refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,fun e he ↦ (same he.1).trans (zero e he.2)⟩,eq,?_⟩
  exact funext fun i ↦ (same (inside ⟨i,rfl⟩)).trans (hit i)

end GroupOptimization.GeneralDeltaIP.Device
