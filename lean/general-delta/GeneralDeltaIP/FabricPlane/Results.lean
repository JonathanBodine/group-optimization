import GeneralDeltaChallenges.FabricPlane
import GeneralDeltaIP.Binary.Duality

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Binary PortChart
open scoped Classical

private theorem bit_cases (x : Bin) : x = 0 ∨ x = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

private theorem test (y : Triple) :
    (∀ v, even v → y ⬝ᵥ v = 0) ∨ ∃ i, ∀ v, even v → y ⬝ᵥ v = v i := by
  have form (v : Triple) (hv : even v) :
      y ⬝ᵥ v = (y 0 + y 2) * v 0 + (y 1 + y 2) * v 1 := by
    simp [dotProduct,Fin.sum_univ_succ,show v 2 = v 0 + v 1 from hv]
    ring
  rcases bit_cases (y 0 + y 2) with a|a <;> rcases bit_cases (y 1 + y 2) with b|b
  · exact .inl fun v hv ↦ by simp [form v hv,a,b]
  · exact .inr ⟨1,fun v hv ↦ by simp [form v hv,a,b]⟩
  · exact .inr ⟨0,fun v hv ↦ by simp [form v hv,a,b]⟩
  exact .inr ⟨2,fun v hv ↦ by simpa [form v hv,a,b] using
    (show v 2 = v 0 + v 1 from hv).symm⟩

theorem pin : Pin := by
  intro U evenU t ht support
  rw [← dual_dual U]
  apply mem_dual.mpr
  intro y hy
  rcases test y with zero|⟨i,h⟩
  · exact zero t ht
  rw [h t ht]
  apply support i
  intro v hv
  rw [← h v (evenU v hv),dotProduct_comm]
  exact mem_dual.mp hy _ hv

private theorem two_zero {v : Triple} (hv : even v) {i j : Fin 3}
    (hi : v i = 0) (hj : v j = 0) (ne : i ≠ j) : v = 0 := by
  change v 2 = v 0 + v 1 at hv
  have both : v 0 = 0 ∧ v 1 = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all
  funext k
  fin_cases k <;> simp [hv,both]

theorem shrink : Shrink := by
  intro U evenU
  by_cases zero : ∀ v ∈ U, v = 0
  · refine ⟨some,fun t ht ↦ ⟨ht,?_⟩⟩
    exact ⟨fun h ↦ (show t = 0 from h).symm ▸ U.zero_mem,zero t⟩
  push Not at zero
  obtain ⟨v,hv,nz⟩ := zero
  by_cases dead : ∃ i, ∀ w ∈ U, w i = 0
  · obtain ⟨i,hi⟩ := dead
    refine ⟨![some i,none,some i],fun t ht ↦ ⟨?_,?_⟩⟩
    · simp [PortChart.even,select]
    have iff' : t ∈ U ↔ t i = 0 := by
      refine ⟨hi t,fun z ↦ pin U evenU t ht ?_⟩
      intro j hj
      by_cases e : i = j
      · exact e ▸ z
      exact (nz (two_zero (evenU _ hv) (hi _ hv) (hj _ hv) e)).elim
    rw [iff']
    constructor
    · exact fun h ↦ congrFun h 0
    intro z
    funext j
    fin_cases j <;> simp [select,z]
  refine ⟨fun _ ↦ none,fun t ht ↦ ⟨?_,?_⟩⟩
  · simp [PortChart.even,select]
  refine ⟨fun _ ↦ pin U evenU t ht fun i h ↦ (dead ⟨i,h⟩).elim,?_⟩
  exact fun _ ↦ rfl

theorem reading : Read := by
  intro E _ _ g f evenG vanish
  by_cases zero : ∀ x, f x = 0
  · exact .inl zero
  push Not at zero
  obtain ⟨x,nz⟩ := zero
  let U := (LinearMap.ker f).map g
  have off : g x ∉ U := by
    rintro ⟨y,hy,h⟩
    have eq := vanish (x-y) (by rw [map_sub,h,sub_self])
    rw [map_sub,LinearMap.mem_ker.mp hy,sub_zero] at eq
    exact nz eq
  have evenU : ∀ v ∈ U, even v := by
    rintro _ ⟨y,_,rfl⟩
    exact evenG y
  have hit := mt (pin U evenU _ (evenG x)) off
  push Not at hit
  obtain ⟨i,ker,active⟩ := hit
  have kill (y) (hy : f y = 0) : g y i = 0 :=
    ker _ ⟨y,LinearMap.mem_ker.mpr hy,rfl⟩
  refine .inr ⟨i,fun y ↦ ?_⟩
  rcases bit_cases (f y) with hy|hy
  · exact hy.trans (kill y hy).symm
  have hx := (bit_cases _).resolve_left nz
  have eq := kill (y-x) (by rw [map_sub,hx,hy,sub_self])
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at eq
  rw [eq,hy,(bit_cases _).resolve_left active]

end GroupOptimization.GeneralDeltaIP.Fabric
