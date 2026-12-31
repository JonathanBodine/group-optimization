import GeneralDeltaChallenges.CliqueSpokes
import GeneralDeltaIP.CliqueGrow.Results
import GeneralDeltaIP.CliqueWordPlane.Results
import GeneralDeltaIP.CliqueArmLists.Systems

/-! # Single contacts and the parity of their hub readings -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function Finset
open scoped Classical

variable {E M : Type} {k : ℕ} {X : Space E} {t : E → E} {R Y : Set M}
  {u v : M} {x : Bits E} {z : Bits M} {i : E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

theorem Single.one (h : Single R v z) : z v = 1 := by
  simpa [h.1] using congrFun h.2 v

theorem Single.other (h : Single R v z) (hu : u ∈ R) (ne : u ≠ v) : z u = 0 := by
  simpa [hu,ne] using congrFun h.2 u

theorem hub_add (Y : Set M) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (x y : Bits E) :
    hub Y f g (x+y) = hub Y f g x + hub Y f g y := by
  unfold hub
  rw [map_add,map_add]
  rfl

namespace Spokes

variable [Fintype M]

/-- A traversal between two visible contacts has no remaining hub coordinates. -/
theorem vanishes (vis : Visible X t f g R Y) (e : Pair.Elementary (privateSpace X t i) x)
    (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v) (nu : f x u ≠ 0) (nv : f x v ≠ 0) :
    hub Y f g x = 0 := by
  obtain ⟨eq,zero⟩ := vis.pair i _ e _ hu _ hv ne nu nv
  refine Prod.ext (funext fun j ↦ ?_) zero
  change f x j = 0
  rw [eq]
  by_contra nz
  have inside : j.val ∈ R :=
    (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)) ((support_pair ne).subset nz)
  exact Set.disjoint_left.mp vis.apart inside j.property

theorem single (vis : Visible X t f g R Y) (e : Pair.Elementary (privateSpace X t i) x)
    (hv : v ∈ R) (nv : f x v ≠ 0) (nz : hub Y f g x ≠ 0) :
    Single R v (f x) := by
  refine ⟨hv,funext fun j ↦ ?_⟩
  by_cases eq : j = v
  · subst j
    simp [hv,(show f x v = 1 from (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nv)]
  rw [Pi.single_eq_of_ne eq]
  by_cases hj : j ∈ R
  · rw [Set.indicator_of_mem hj]
    exact by_contra fun nj ↦ nz (vanishes vis e hj hv eq nj nv)
  exact Set.indicator_of_notMem hj _

theorem parity (vis : Visible X t f g R Y) (hx : x ∈ X) (one : Single R u (f x)) :
    ∑ y, (hub Y f g x).1 y = 1 := by
  have eq (j : M) : f x j = (Pi.single u 1 : Bits M) j + Y.indicator (f x) j := by
    by_cases hj : j ∈ R
    · rw [← one.2,Set.indicator_of_mem hj,
        Set.indicator_of_notMem (Set.disjoint_left.mp vis.apart hj),add_zero]
    rw [← one.2,Set.indicator_of_notMem hj,zero_add]
    by_cases hy : j ∈ Y
    · exact (Set.indicator_of_mem hy _).symm
    rw [Set.indicator_of_notMem hy]
    exact by_contra fun nz ↦ hy ((vis.live _ hx nz).resolve_left hj)
  have total : (∑ j, Y.indicator (f x) j) = ∑ y, (hub Y f g x).1 y := by
    rw [← sum_subset (subset_univ Y.toFinset)
      (fun j _ out ↦ Set.indicator_of_notMem (fun h ↦ out (Set.mem_toFinset.mpr h)) (f x))]
    symm
    apply sum_bij (fun y _ ↦ y.val)
    · exact fun y _ ↦ Set.mem_toFinset.mpr y.property
    · exact fun _ _ _ _ h ↦ Subtype.ext h
    · exact fun j hj ↦ ⟨⟨j,Set.mem_toFinset.mp hj⟩,mem_univ _,rfl⟩
    exact fun y _ ↦ (Set.indicator_of_mem y.property (f x)).symm
  have even := vis.even x hx
  rw [sum_congr rfl (fun j _ ↦ eq j),sum_add_distrib,total] at even
  simp only [Pi.single_apply,sum_ite_eq',mem_univ,ite_true] at even
  exact add_left_cancel (even.trans (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm)

end Spokes

end GroupOptimization.GeneralDeltaIP.Clique
