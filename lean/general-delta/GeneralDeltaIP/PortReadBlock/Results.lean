import GeneralDeltaChallenges.PortReader

/-! # Extracting the two public coefficients over any field -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix PortSign

variable {K : Type} [Field K] {L : Type} [Fintype L] {r : ℕ} {B : Board L r}

private theorem cast_dot (x y : L → ℤ) :
    (fun j ↦ (x j : K)) ⬝ᵥ (fun j ↦ (y j : K)) = ((x ⬝ᵥ y : ℤ) : K) := by
  simp [dotProduct]

private theorem vanish {T : Matrix (Fin r) L ℤ} {z : L → ℤ} (hz : T *ᵥ z = 0)
    {w} (hw : w ∈ spanRows K T) : w ⬝ᵥ (fun j ↦ (z j : K)) = 0 := by
  let f : (L → K) →ₗ[K] K :=
    { toFun := fun x ↦ x ⬝ᵥ (fun j ↦ (z j : K))
      map_add' := fun _ _ ↦ add_dotProduct _ _ _
      map_smul' := fun _ _ ↦ smul_dotProduct _ _ _ }
  have le : spanRows K T ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (fun j ↦ (T i j : K)) ⬝ᵥ (fun j ↦ (z j : K)) = 0
    rw [cast_dot,show T i ⬝ᵥ z = 0 from congrFun hz i,Int.cast_zero]
  exact le hw

theorem private_zero (h : B.Valid) {w} (hw : w ∈ spanRows K B.T) :
    w ⬝ᵥ (fun j ↦ (B.x j : K)) = 0 ∧ w ⬝ᵥ (fun j ↦ (B.y j : K)) = 0 :=
  ⟨vanish h.kerX hw,vanish h.kerY hw⟩

theorem readBlock : ReadBlock := by
  intro K _ L _ r B h
  let f : (L → K) →ₗ[K] (L → K) :=
    { toFun := fun w ↦ w - express K B w
      map_add' := by
        intro x y
        funext j
        simp only [Pi.sub_apply,Pi.add_apply,express,add_dotProduct]
        ring
      map_smul' := by
        intro c x
        funext j
        simp only [Pi.sub_apply,Pi.smul_apply,express,smul_dotProduct,smul_eq_mul,
          RingHom.id_apply]
        ring }
  suffices spanRows K (twin B.T B.a B.b) ≤ (spanRows K B.T).comap f from
    fun _ hw ↦ this hw
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero =>
    let u := fun j ↦ (B.a j : K)
    change u - express K B u ∈ spanRows K B.T
    have eq : express K B u = u := by
      funext j
      rcases h.left with ⟨zero,_⟩ | one
      · simp [express,u,zero]
      simp [express,u,cast_dot,one,h.apart.2]
    rw [eq,sub_self]
    exact Submodule.zero_mem _
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      let v := fun j ↦ (B.b j : K)
      change v - express K B v ∈ spanRows K B.T
      have eq : express K B v = v := by
        funext j
        rcases h.right with ⟨zero,_⟩ | one
        · simp [express,v,zero]
        simp [express,v,cast_dot,one,h.apart.1]
      rw [eq,sub_self]
      exact Submodule.zero_mem _
    | succ i =>
      let w := (B.T.map (Int.castRingHom K)).row i
      have hw : w ∈ spanRows K B.T := Submodule.subset_span ⟨i,rfl⟩
      obtain ⟨x,y⟩ := private_zero h hw
      change w - express K B w ∈ spanRows K B.T
      have eq : express K B w = 0 := by funext j; simp [express,x,y]
      rwa [eq,sub_zero]

end GroupOptimization.GeneralDeltaIP.PortMap
