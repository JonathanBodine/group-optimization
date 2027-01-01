import GeneralDeltaChallenges.Paper2Prime
import GeneralDeltaIP.Saturation.Basis

/-! # Reduction of the full lattice modulo any prime -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Module Saturation

variable {ι κ : Type} {p : ℕ} [Fact p.Prime] (L : Submodule ℚ (ι → ℚ))

def primeReduction : integralPoints L →+ modP p L where
  toFun z := ⟨fun i => (z.val i : ZMod p), z.val, z.property, rfl⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem primeReduction_apply (z : integralPoints L) (i : ι) :
    (primeReduction (p := p) L z).val i = (z.val i : ZMod p) := rfl

theorem primeReduction_surjective : Function.Surjective (primeReduction (p := p) L) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

theorem primeReduction_eq_zero_iff (z : integralPoints L) :
    primeReduction (p := p) L z = 0 ↔ ∃ w : integralPoints L, (p : ℤ) • w = z := by
  constructor
  · intro h
    have hd (i : ι) : (p : ℤ) ∣ z.val i := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z.val i) p).mp
        (congrArg (fun x : modP p L => x.val i) h)
    choose w hw using hd
    have heq : (p : ℤ) • w = z.val := by
      ext i
      exact (hw i).symm
    have hmem : w ∈ integralPoints L :=
      (smul_mem_integralPoints_iff (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0)).mp (heq.symm ▸ z.property)
    exact ⟨⟨w, hmem⟩, Subtype.ext heq⟩
  · rintro ⟨w, rfl⟩
    apply Subtype.ext
    funext i
    change (((p : ℤ) * w.val i : ℤ) : ZMod p) = 0
    simp

/-- The canonical identification of the lattice modulo its p-fold multiples with its
coordinatewise reduction. -/
def modPEquiv : ModN (integralPoints L) p ≃ₗ[ZMod p] modP p L := by
  let f : ModN (integralPoints L) p →ₗ[ZMod p] modP p L :=
    ModN.liftEquiv'.symm ⟨primeReduction (p := p) L, by
      intro z
      simp [← Nat.cast_smul_eq_nsmul (ZMod p)]⟩
  have hf (z : integralPoints L) : f (ModN.mkQ p z) = primeReduction (p := p) L z := rfl
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ (integralPoints L) p)).mkQ_surjective x
    change primeReduction (p := p) L z = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (primeReduction_eq_zero_iff (p := p) L z).mp hx
  · intro x
    obtain ⟨z, rfl⟩ := primeReduction_surjective (p := p) L x
    exact ⟨ModN.mkQ p z, hf z⟩

@[simp] theorem modPEquiv_mkQ (z : integralPoints L) :
    modPEquiv (p := p) L (ModN.mkQ p z) = primeReduction (p := p) L z := rfl

variable {L}

/-- Any integral lattice basis reduces to a basis of the space over the prime field. -/
def primeBasis (b : Basis κ ℤ (integralPoints L)) : Basis κ (ZMod p) (modP p L) :=
  (ModN.basis b).map (modPEquiv (p := p) L)

@[simp] theorem primeBasis_apply (b : Basis κ ℤ (integralPoints L)) (i : κ) :
    primeBasis (p := p) b i = primeReduction (p := p) L (b i) := by
  simp [primeBasis, ModN.basis_apply_eq_mkQ]

variable (L) [Fintype ι]

theorem finrank_modP : finrank (ZMod p) (modP p L) = finrank ℚ L := by
  let b := Free.chooseBasis ℤ (integralPoints L)
  rw [finrank_eq_card_basis (primeBasis (p := p) b), finrank_eq_card_basis (rationalBasis b)]

end GroupOptimization.GeneralDeltaIP.Paper.S2
