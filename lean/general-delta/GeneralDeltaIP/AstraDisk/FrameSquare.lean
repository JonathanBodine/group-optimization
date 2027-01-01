import GeneralDeltaIP.AstraDisk.CornerBox
import GeneralDeltaIP.AstraDisk.Trace
import GeneralDeltaIP.AstraDisk.AnnulusCut

/-! # Parametrizing a reference closed square -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric Topology Filter EuclideanGeometry Schoenflies.Plane
open scoped OnePoint

variable {U V C D A B E F S T K L : Set Sphere} {p q : Bridge C D U V}
    {x y : Sphere}

structure Trace (K : Set Sphere) (x y : Sphere) where
  f : unitInterval → Sphere
  cont : Continuous f
  inj : Injective f
  source : f 0 = x
  target : f 1 = y
  cover : range f = K

def Arc.trace (a : Arc x y K) : Trace K x y :=
  ⟨a.choose,a.choose_spec.1,a.choose_spec.2.1,a.choose_spec.2.2.1,
    a.choose_spec.2.2.2.1,a.choose_spec.2.2.2.2⟩

lemma Trace.mem (a : Trace K x y) (i : unitInterval) : a.f i ∈ K :=
  a.cover.le (mem_range_self _)

abbrev Bar (p : Bridge C D U V) := Trace p.path p.a p.b
abbrev square := ↥unitInterval × ↥unitInterval

namespace Frame

def coord (t : unitInterval) := 2 * t.val - 1
def pt (z : square) : Plane := WithLp.toLp 2 ![coord z.1,coord z.2]
def grid (z : square) : Sphere := pt z

lemma coord_inj : Injective coord := by
  intro x y e
  apply Subtype.ext
  unfold coord at e
  linarith

lemma coord_le (t) : |coord t| ≤ 1 := by
  rw [abs_le,coord]
  constructor <;> linarith [t.property.1,t.property.2]

lemma coord_end (t) : |coord t| = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro e
    rcases abs_cases (coord t) with h|h
    · right
      apply coord_inj
      rw [← h.1,e]
      norm_num [coord]
    left
    apply coord_inj
    rw [h.1] at e
    have : t = 0 := by simpa [coord] using e
    rw [this]
  rintro (rfl|rfl) <;> norm_num [coord]

lemma grid_inj : Injective grid := by
  intro i j e
  have he : pt i = pt j := OnePoint.coe_injective e
  exact Prod.ext (coord_inj (congrArg (fun p : Plane ↦ p 0) he))
    (coord_inj (congrArg (fun p : Plane ↦ p 1) he))

lemma grid_cont : Continuous grid := by
  apply OnePoint.continuous_coe.comp
  unfold pt
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous fun z : square ↦ coord z.1
    unfold coord
    fun_prop
  change Continuous fun z : square ↦ coord z.2
  unfold coord
  fun_prop

lemma pt_onto : range pt = closedSquare 0 1 := by
  ext p
  change p ∈ range pt ↔ supNorm (p-0) ≤ 1
  rw [sub_zero,supNorm,max_le_iff]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨coord_le z.1,coord_le z.2⟩
  rintro ⟨u,v⟩
  rw [abs_le] at u v
  let z : square := (⟨(p 0+1)/2,by constructor <;> linarith⟩,
    ⟨(p 1+1)/2,by constructor <;> linarith⟩)
  refine ⟨z,?_⟩
  ext i
  fin_cases i
  · change 2*((p 0+1)/2)-1 = p 0
    ring
  change 2*((p 1+1)/2)-1 = p 1
  ring

lemma grid_range : range grid = OnePoint.some '' closedSquare 0 1 := by
  rw [← pt_onto,← range_comp]
  rfl

lemma grid_border (z : square) :
    grid z ∈ OnePoint.some '' frontier (closedSquare 0 1) ↔
     (z.1 = 0 ∨ z.1 = 1) ∨ z.2 = 1 ∨ z.2 = 0 := by
  rw [grid,OnePoint.coe_injective.mem_set_image,mem_frontier_closedSquare]
  simp only [PiLp.zero_apply,sub_zero]
  change max |coord z.1| |coord z.2| = 1 ↔ _
  rw [or_comm (a := z.2 = 1),← coord_end,← coord_end]
  have u := coord_le z.1
  have v := coord_le z.2
  rcases le_total |coord z.1| |coord z.2| with h|h
  · rw [max_eq_right h]
    exact ⟨Or.inr,(Or.rec (fun e ↦ le_antisymm v (e ▸ h)) id)⟩
  rw [max_eq_left h]
  exact ⟨Or.inl,(Or.rec id (fun e ↦ le_antisymm u (e ▸ h)))⟩

end Frame

end GroupOptimization.GeneralDeltaIP.Astra.Disk
