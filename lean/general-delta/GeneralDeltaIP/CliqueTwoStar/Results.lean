import GeneralDeltaIP.CliqueTwoStar.Projection
import GeneralDeltaIP.CliqueLift.Results

/-! # Bounding the size of a pair of binary stars in a saturated minor

Lift the minor and then project to the indicated labels. In this projection
the prescribed rows form the entire chart. Each leaf row reads one on the
long column regardless of the coefficient of the center.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Cap Module Saturation Binary
open scoped Classical

namespace Star

variable {κ : Type} {m : ℕ} {U : Submodule (ZMod 2) (κ → ZMod 2)}
    {a x : κ} {r q : Fin m → κ}

theorem odd (h : StarChart U a x r q)
    (A : Matrix (Fin (m+1)) ↥(labels a x r q) ℚ)
    (rows : ∀ i, ∃ w ∈ project U (labels a x r q),
      (∀ j, w (basis a x r q j) = if i = j then 1 else 0) ∧ ∀ j, digit (A i j) (w j)) :
    OddStar A 0 (long a x r q) Fin.succ (pairs a x r q) := by
  have get (i) : ∃ z ∈ U, (∀ j, z (basis a x r q j) = if i = j then 1 else 0) ∧
      ∀ j : labels a x r q, digit (A i j) (z j) := by
    obtain ⟨w,hw,unit,ok⟩ := rows i
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hw
    exact ⟨z,hz,unit,ok⟩
  obtain ⟨z,hz,unit,ok⟩ := get 0
  have mid : z a = 1 := unit 0
  have zero (j : Fin m) : z (r j) = 0 := by
    have eq := unit j.succ
    rw [basis_succ,ite_eq_right (Fin.succ_ne_zero j).symm] at eq
    exact eq
  have leaf (i : Fin m) : digit (A i.succ (long a x r q)) 1 ∧
      ∀ j, digit (A i.succ (pairs a x r q j)) (if i = j then 1 else 0) := by
    obtain ⟨y,hy,val,yes⟩ := get i.succ
    have off : y a = 0 := (val 0).trans (ite_eq_right (Fin.succ_ne_zero _))
    have one (j : Fin m) : y (r j) = if i = j then 1 else 0 := by
      have eq := val j.succ
      simp only [basis_succ,Fin.succ_inj] at eq
      exact eq
    obtain ⟨t,ht⟩ := h.2.2
    constructor
    · have eq : y x = 1 := by simp [ht y hy,off,one]
      exact eq ▸ (show digit (A i.succ (long a x r q)) (y x) from yes _)
    intro j
    have eq : y (q j) = if i = j then 1 else 0 := by rw [h.2.1 y hy,off,zero_add,one]
    exact eq ▸ (show digit (A i.succ (pairs a x r q j)) (y (q j)) from yes _)
  refine ⟨⟨_,ok _⟩,fun i ↦ ⟨?_,(leaf i).1⟩,fun i ↦ (leaf i).2⟩
  have eq : z (q i) = 1 := by rw [h.2.1 z hz,mid,zero,add_zero]
  exact eq ▸ (show digit (A 0 (pairs a x r q i)) (z (q i)) from ok _)

end Star

theorem twoStar_of_chart (limit : ChartLimit) : TwoStar := by
  intro D _
  obtain ⟨h,bound⟩ := limit (palette D)
  refine ⟨max 4 h,le_max_left ..,?_⟩
  intro ι _ L cap κ _ U minor m a x r q star
  obtain ⟨M,le,eq⟩ := liftMinor L U minor
  obtain ⟨N,le',red⟩ := Lifting.projection M (Star.labels a x r q)
  rw [eq] at red
  obtain ⟨rank,onto⟩ := Star.read star
  have dim : finrank ℚ N = m+1 := by rw [← finrank_modTwo,red,rank]
  obtain ⟨A,pal,rows⟩ := rationalChart N (le'.trans (le.trans cap)) (Star.basis a x r q) dim
    (by rwa [red])
  rw [red] at rows
  exact (bound _ _ _ _ _ pal (Star.odd star A rows)).trans (le_max_right ..)

end GroupOptimization.GeneralDeltaIP.Clique
