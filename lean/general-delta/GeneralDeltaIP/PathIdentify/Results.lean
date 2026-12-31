import GeneralDeltaChallenges.PathBasis
import GeneralDeltaIP.PathSpace.Binary

/-! # Identifying the unselected vertices at a common root -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Matrix Polyhedra
open scoped Classical

variable {r m n : ℕ}

theorem site_succ {f : Fin r → Fin m} (inj : Function.Injective f)
    (v : Fin m) (i : Fin r) : site f v = i.succ ↔ v = f i := by
  by_cases h : ∃ j, f j = v
  · simp only [site,dite_eq_left h,Fin.succ_inj]
    exact ⟨fun eq ↦ eq ▸ h.choose_spec.symm,fun eq ↦ inj (h.choose_spec.trans eq)⟩
  have ne : v ≠ f i := fun eq ↦ h ⟨i,eq.symm⟩
  simp [site,h,ne,Ne.symm (Fin.succ_ne_zero i)]

theorem identify_ok : Identify := by
  intro m n r G f s inj nz
  have minor : ((identify G f).select s).reducedIncidence 0 = G.incidence.submatrix f s := by
    ext i j
    simp [Digraph.reducedIncidence,Digraph.select,identify,Digraph.incidence,site_succ inj]
  constructor
  · apply (reduced_det_iff_tree _ 0).mp
    rw [minor]
    have cast : ((G.incidence.submatrix f s).det : ZMod 2) ≠ 0 := by
      rw [Int.cast_det]
      exact nz
    exact fun eq ↦ cast (by rw [eq,Int.cast_zero])
  rw [incidence_tension,incidence_tension]
  rintro _ ⟨u,rfl⟩
  exact ⟨u ∘ site f,rfl⟩

end GroupOptimization.GeneralDeltaIP.PathTest
