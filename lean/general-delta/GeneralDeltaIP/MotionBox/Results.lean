import GeneralDeltaIP.MotionBox.Joint
import GeneralDeltaIP.CubeDegree.Expansion
import GeneralDeltaIP.PairPins.Results
import GeneralDeltaIP.MidpointBox.Results

/-! # Bounding the number of outward pins at a temporary maximum -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset

variable {n s : ℕ} {H : Type} [AddCommGroup H] {x z y : Fin n → ℤ}

/-- Each site reads at most three membership bits, even if some
positions are grounded or repeated. -/
theorem mark_degree (A : Fin s → Placement n) (l : Fin s → (Fin 3 → ℤ) → H)
    (x z : Fin n → ℤ) : PolyHit.Degree 3 (fun P ↦ mark A l (push x z P)) := by
  apply PolyHit.Degree.sum (s := univ)
    (f := fun j P ↦ l j (lower (A j) (push x z P)))
  intro j _
  let U := fun k ↦ match A j k with
    | none => (∅ : Finset (Fin n))
    | some (i, _) => {i}
  apply PolyHit.localDegree (univ.biUnion U)
  · have small (k) : (U k).card ≤ 1 := by unfold U; split <;> simp
    exact card_biUnion_le.trans ((sum_le_sum fun k _ ↦ small k).trans (by simp))
  intro P Q same
  apply congrArg (l j)
  funext k
  cases h : A j k with
  | none => simp [lower, layer, place, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have mem : i ∈ univ.biUnion U := mem_biUnion.mpr ⟨k, mem_univ _, by simp [U, h]⟩
    simp [lower, layer, place, h, push, same i mem]

private def obey (x z : Fin n → ℤ) (T : Finset (Fin n)) (u : Fin n → ℤ) : Prop :=
  ∀ i ∈ T, (z i - x i) * (u i - z i) ≤ 0

private theorem obey_mid (T : Finset (Fin n)) {u v : Fin n → ℤ}
    (hu : obey x z T u) (hv : obey x z T v) :
    obey x z T (evenMid u v) ∧ obey x z T (oddMid u v) := by
  constructor <;> intro i hi <;>
    have a := hu i hi <;> have b := hv i hi <;>
    simp only [mul_nonpos_iff, evenMid, oddMid, evenHalf, oddHalf] at a b ⊢ <;> omega

/-- A unit improvement using only changed coordinates is a disjoint
motion. Its outward component misses all the imposed pins. -/
private theorem motion_of_unit (T : Finset (Fin n)) (near : ∀ i, |z i - x i| ≤ 1)
    (obeys : obey x z T y) (step : ∀ i, |y i - z i| ≤ 1)
    (fixed : ∀ i, z i = x i → y i = z i) :
    ∃ P N, Disjoint P N ∧ Disjoint P T ∧ turn x z P N = y := by
  let P := univ.filter fun i ↦ 0 < (z i - x i) * (y i - z i)
  let N := univ.filter fun i ↦ (z i - x i) * (y i - z i) < 0
  refine ⟨P, N, disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_⟩
  · exact fun _ hp hn ↦ (mem_filter.mp hp).2.not_ge (mem_filter.mp hn).2.le
  · exact fun _ hp ht ↦ (mem_filter.mp hp).2.not_ge (obeys _ ht)
  funext i
  have a := abs_le.mp (near i)
  have b := abs_le.mp (step i)
  have f := fixed i
  rcases (show z i - x i = -1 ∨ z i - x i = 0 ∨ z i - x i = 1 by omega) with e | e | e <;>
    simp [turn, P, N, e] <;> (try split_ifs) <;> omega

private theorem inward_near (near : ∀ i, |z i - x i| ≤ 1) (N : Finset (Fin n)) :
    ∀ i, |turn x z ∅ N i - x i| ≤ 1 := by
  intro i
  have h := abs_le.mp (near i)
  by_cases hi : i ∈ N <;> simp [turn, hi, abs_le]
  omega

theorem motionBox : MotionBox := by
  intro H _ _ t hit n s A D w l c x z sm md even dx center dz near temporary
  have law := jointLaw A D w c x z
    (fun j ↦ sitePairReward (A j) (sm j) (dz j).1 (dz j).2)
  have condition : ∀ P N, joint A D x z P N → Disjoint P N →
      mark A l (push x z P) = mark A l (push x z ∅) → jointReward A w c x z P N ≤ 0 := by
    intro P N admissible sep same
    obtain ⟨inward, outward, bound⟩ := joint_push c sm even near dx dz sep admissible
    have eq : push x z ∅ = x := by funext i; simp [push]
    rw [eq] at same
    have hi := center _ (push_even even P) outward same
    obtain ⟨leg, gain⟩ := joint_turn A D w c even near (disjoint_empty_left N)
    have lo := temporary _ (leg.mp inward) (inward_near near N)
    omega
  obtain ⟨T, size, pins⟩ := Stable.Motion.pairPins hit law (mark_degree A l x z) condition
  refine ⟨T, size, ?_⟩
  intro y dy hy
  by_contra! better
  have localMid := md.restrict (P := obey x z T) (fun _ _ ↦ obey_mid T)
  have here : obey x z T z := by simp [obey]
  obtain ⟨u, ⟨du, hu⟩, improved, step, fixed⟩ := midpointBox localMid even ⟨dz, here⟩ near
    (fun v hv ↦ temporary v hv.1) ⟨y, ⟨dy, hy⟩, better⟩
  obtain ⟨P, N, sep, avoids, eq⟩ := motion_of_unit T near hu step fixed
  obtain ⟨leg, gain⟩ := joint_turn A D w c even near sep
  rw [eq] at leg gain
  have control := pins P N (leg.mpr du) avoids
  omega

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
