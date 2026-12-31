import GeneralDeltaIP.DeviceSmall.Basic

/-! # Turning all active private triples into pair differences -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Function Relations Binary Finset
open scoped Classical

theorem turnSmall : TurnSmall := by
  intro I C _ _ X K t four sub ind small
  let T := Small.active K t
  choose r inj ran free using Small.enumerate four sub ind small
  have apart : Apart r univ := by
    refine ⟨fun c _ ↦ inj c,fun c _ d _ ne ↦ ?_⟩
    rw [ran,ran]
    exact Set.disjoint_left.mpr fun i hi hj ↦
      ne (Subtype.ext ((show t i = c.val from hi).symm.trans hj))
  let u := turn r univ
  have val (c : T) (i : I) (hi : t i = c.val) (x : Bits I) :
      u x i = x i + parity (r c) x := by
    obtain ⟨j,rfl⟩ := (ran c).symm.subset hi
    exact apart.turn_link (mem_univ c) x j
  have off (i : I) (hi : t i ∉ T) (x : Bits I) : u x i = x i := by
    apply turn_off
    intro c _ mem
    have eq : t i = c.val := (ran c).subset mem
    exact hi (eq.symm ▸ c.property)
  have localMap : LocalMap t u := by
    intro i x zero
    by_cases hi : t i ∈ T
    · let c : T := ⟨t i,hi⟩
      have kill (j) : x (r c j) = 0 := zero _ ((ran c).subset (Set.mem_range_self j))
      rw [val c i rfl,zero i rfl]
      simp [parity,kill]
    exact (off i hi x).trans (zero i rfl)
  refine ⟨T,inferInstance,r,apart,fun c _ ↦ free c,?_,localMap,?_,?_⟩
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    by_cases live : ∃ j, t j = t i ∧ x j ≠ 0
    · obtain ⟨j,ji,nz⟩ := live
      let c : T := ⟨t i,x,hx,j,ji,nz⟩
      have one (k : I) (hk : t k = t i) : x k = 1 := by
        have inside : k ∈ t ⁻¹' {t j} := hk.trans ji.symm
        have h := (Small.full four sub ind small hx nz).2
        exact (Set.indicator_of_mem inside x).symm.trans
          ((congrFun h k).trans (Set.indicator_of_mem inside 1))
      have ones (l) : x (r c l) = 1 := one _ ((ran c).subset (Set.mem_range_self l))
      change u x i = 0
      rw [val c i rfl,one i rfl,parity,ones,ones,ones]
      decide
    exact localMap i x (fun j eq ↦ by_contra fun nz ↦ live ⟨j,eq,nz⟩)
  · intro i
    by_cases hi : t i ∈ T
    · let c : T := ⟨t i,hi⟩
      obtain ⟨l,hl⟩ := (ran c).symm.subset (show t i = c.val from rfl)
      obtain ⟨j,k,ne,agree⟩ := (by decide : ∀ l : Fin 3, ∃ j k : Fin 3, j ≠ k ∧
        ∀ v : Bits (Fin 3), v l + parity id v = 0 → v j = v k) l
      by_contra! zero
      apply ne
      apply inj c
      apply (simple X four).1.2 _ _ rfl
      intro x hx
      apply agree (x ∘ r c)
      have h := zero (u x) ⟨x,hx,rfl⟩
      rw [← hl,apart.turn_link (mem_univ c)] at h
      exact h
    obtain ⟨x,hx,nz⟩ := (simple X four).1.1 i
    exact ⟨u x,⟨x,hx,rfl⟩,fun h ↦ nz ((off i hi x).symm.trans h)⟩
  intro i j eq same
  apply (simple X four).1.2 i j rfl
  intro x hx
  have h := same (u x) ⟨x,hx,rfl⟩
  by_cases hi : t i ∈ T
  · let c : T := ⟨t i,hi⟩
    rw [val c i rfl,val c j eq.symm] at h
    exact add_right_cancel h
  rwa [off i hi,off j (eq ▸ hi)] at h

end GroupOptimization.GeneralDeltaIP.Device
