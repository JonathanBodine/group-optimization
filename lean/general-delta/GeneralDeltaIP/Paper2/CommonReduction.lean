import GeneralDeltaIP.Paper2.CommonCap

/-! # The map from the saturated sum modulo p onto G/pG -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)}
variable {p : ℕ} [Fact p.Prime]

def reduction (L R : Submodule ℚ (ι → ℚ)) (p : ℕ) [Fact p.Prime] :
    modP p (L ⊔ R) →ₗ[ZMod p] ModN (G L R) p :=
  let f : integralPoints (L ⊔ R) →+ ModN (G L R) p :=
    (ModN.mkQ p).comp (relations L R).mkQ.toAddMonoidHom
  let q : ModN (integralPoints (L ⊔ R)) p →ₗ[ZMod p] ModN (G L R) p :=
    ModN.liftEquiv'.symm ⟨f,by intro z; simp [← Nat.cast_smul_eq_nsmul (ZMod p)]⟩
  q.comp (modPEquiv (p := p) (L ⊔ R)).symm.toLinearMap

theorem eval (x : integralPoints (L ⊔ R)) :
    reduction L R p (primeReduction (p := p) (L ⊔ R) x) =
      ModN.mkQ p ((relations L R).mkQ x) := by
  unfold reduction
  rw [← modPEquiv_mkQ,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem onto : Function.Surjective (reduction L R p) := by
  intro y
  obtain ⟨z,rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ (G L R) p)).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (relations L R).mkQ_surjective z
  exact ⟨_,eval (p := p) x⟩

theorem in_relations {x : integralPoints (L ⊔ R)}
    (h : reduction L R p (primeReduction (p := p) (L ⊔ R) x) = 0) :
    ∃ y ∈ relations L R, primeReduction (p := p) (L ⊔ R) y = primeReduction (L ⊔ R) x := by
  rw [eval] at h
  change Submodule.Quotient.mk (p := LinearMap.range (LinearMap.lsmul ℤ (G L R) p))
    ((relations L R).mkQ x) = 0 at h
  obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨a,rfl⟩ := (relations L R).mkQ_surjective z
  change (p:ℤ) • (relations L R).mkQ a = (relations L R).mkQ x at hz
  refine ⟨x - (p:ℤ) • a,?_,?_⟩
  · apply (Submodule.Quotient.mk_eq_zero _).mp
    change (relations L R).mkQ (x - (p:ℤ) • a) = 0
    rw [map_sub,map_smul,hz,sub_self]
  · rw [map_sub,(primeReduction_eq_zero_iff (p := p) _ _).mpr ⟨a,rfl⟩,sub_zero]

theorem image_ker :
    (LinearMap.ker (reduction L R p)).map (modP p (L ⊔ R)).subtype = modP p L ⊔ modP p R := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,rfl⟩ := primeReduction_surjective (p := p) _ u
    obtain ⟨y,hy,e⟩ := in_relations (LinearMap.mem_ker.mp hu)
    rw [← e]
    change y.val ∈ integralPoints L ⊔ integralPoints R at hy
    obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,?_⟩
    change (fun i ↦ (a i : ZMod p)) + (fun i ↦ (b i : ZMod p)) = fun i ↦ (y.val i : ZMod p)
    rw [← h]
    ext; simp
  · intro hv
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    have h : a+b ∈ integralPoints L ⊔ integralPoints R :=
      Submodule.mem_sup.mpr ⟨a,ha,b,hb,rfl⟩
    let x : integralPoints (L ⊔ R) := ⟨a+b, sup_le_sum L R h⟩
    refine ⟨primeReduction (p := p) (L ⊔ R) x,?_,?_⟩
    · change reduction L R p (primeReduction (L ⊔ R) x) = 0
      rw [eval,Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero (relations L R)).mpr (show x ∈ relations L R from h),
        map_zero]
    · ext; simp [x]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
