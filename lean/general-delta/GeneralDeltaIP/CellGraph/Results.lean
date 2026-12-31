import GeneralDeltaIP.CellGraph.Graphic
import GeneralDeltaIP.CellGraph.Local

/-! # Combining the public readings and one private bit per cell

Each column contributes to only its own cell. The private bits enforce
the independent domains, on which summing the public outputs recovers
the prescribed public equation.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Binary Function Finset
open scoped Classical

namespace CellGraph

variable {ι V C : Type} [Fintype C]

theorem splitCells (tag : ι → C) (x : ι → ZMod 2) :
    ∑ c, (tag ⁻¹' {c}).indicator x = x := by
  funext i
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem (tag i) (mem_univ _) (fun c _ ne ↦
    Set.indicator_of_notMem (show i ∉ tag ⁻¹' {c} from Ne.symm ne) x)]
  exact Set.indicator_of_mem rfl x

def combine (r : C → (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (g : C → (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (V ⊕ C → ZMod 2) where
  toFun x := Sum.elim (∑ c, g c x) (fun c ↦ r c x)
  map_add' x y := by
    funext j
    cases j <;> simp [map_add,sum_add_distrib]
  map_smul' a x := by
    funext j
    cases j <;> simp [map_smul,Finset.mul_sum]

variable (r : C → (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (g : C → (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))

theorem combine_zero (x : ι → ZMod 2) :
    combine r g x = 0 ↔ (∀ c, r c x = 0) ∧ ∑ c, g c x = 0 := by
  constructor
  · intro h
    exact ⟨fun c ↦ congrFun h (.inr c),funext fun v ↦ congrFun h (.inl v)⟩
  rintro ⟨hr,hg⟩
  funext j
  cases j with
  | inl v => exact congrFun hg v
  | inr c => exact hr c

theorem combine_card [Fintype V] (c : C) (x : ι → ZMod 2)
    (off : ∀ d, d ≠ c → r d x = 0 ∧ g d x = 0) :
    Nat.card (support (combine r g x)) ≤
      Nat.card (support (g c x)) + (if r c x = 0 then 0 else 1) := by
  let W : Set (V ⊕ C) := if r c x = 0 then ∅ else {Sum.inr c}
  have hw : W.ncard = (if r c x = 0 then 0 else 1) := by
    by_cases hz : r c x = 0 <;> simp [W,hz]
  have sub : support (combine r g x) ⊆ Sum.inl '' support (g c x) ∪ W := by
    rintro (v|d) hv
    · have eq : ∑ d, g d x = g c x :=
        sum_eq_single_of_mem c (mem_univ _) (fun d _ ne ↦ (off d ne).2)
      refine .inl ⟨v,?_,rfl⟩
      change (∑ d, g d x) v ≠ 0 at hv
      rwa [eq] at hv
    right
    change r d x ≠ 0 at hv
    by_cases he : d = c
    · subst d
      simp [W,hv]
    exact (hv (off d he).1).elim
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,← hw]
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_right (Set.ncard_image_le) _))

end CellGraph

open CellGraph

theorem cellGraph_of_local : LocalEdges → CellGraph := by
  rintro localEdges ι _ J ⟨C,V,_,_,tag,A,f,rfl,cells,size⟩ h big
  choose r g domain read off edge using fun c ↦ onCell localEdges cells h big c (size c)
  refine ⟨V ⊕ C,inferInstance,combine r g,fun i ↦ ?_,?_⟩
  · apply (combine_card r g (tag i) (Pi.single i 1) ?_).trans (edge _ i rfl)
    exact fun d ne ↦ off d i (Ne.symm ne)
  ext x
  rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,combine_zero]
  have eq (hx : x ∈ A) : ∑ c, g c x = f x := by
    simp_rw [fun c ↦ read c x hx]
    rw [← map_sum,splitCells]
  constructor
  · rintro ⟨hx,hf⟩
    exact ⟨fun c ↦ (domain c x).mpr (cells.1 {c} x hx),(eq hx).trans hf⟩
  rintro ⟨hr,hg⟩
  have hx : x ∈ A := by
    rw [← splitCells tag x]
    exact A.sum_mem fun c _ ↦ (domain c x).mp (hr c)
  exact ⟨hx,(eq hx).symm.trans hg⟩

end GroupOptimization.GeneralDeltaIP.Pair
