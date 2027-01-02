import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

/-! # Pricing signed readings using bounded potential optimization -/


/-! # A uniform program for fixed signed packing and group bounds -/


/-! # Pricing near a displayed direct sum of signed factors -/


/-! # Grounded potential pricing using only the displayed incidence matrix -/


/-! # Applying mixed splitting to a pure signed display

Take the private block to be empty. The regularity certificate for
that block is already part of the wiring representation.
-/


/-! # Strongly polynomial optimization with an original-row signed comparison -/


/-! # Using the original inequality matrix as the signed comparison -/


/-! # A short signed comparison when few rows are exceptional -/


/-! # Computing a suitable signed matrix from the actual input -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core

open Finset Matrix Module Cap
open scoped Classical

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {D k : ℕ}

theorem chooseAct {x : Ω → Value} {P : Ω → Value → Prop}
    (seed : Act E (fun _ ↦ Seed.seed true)) (h : Act E x)
    (body : ∀ F : Env Ω, SP F x → ∃ y, SP F y ∧ ∀ i, P i (y i)) : Computes E P := by
  obtain ⟨_,hx⟩ := h
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,hx.out.1,hx.out.2⟩
  obtain ⟨y,hy,ok⟩ := body F (Run.arg _)
  obtain ⟨_,run⟩ := Seed.Integral.simulated (hy.integer (fun _ ↦ rfl))
  obtain ⟨_,hu⟩ := seed
  exact ⟨y,⟨_,(hu.pair hx).comp run⟩,ok⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core

end

/-! # Strongly polynomial IP for signed rows with bounded exceptions -/


/-! # Separating the two shores of a cut

Independent projections enlarge the space by exactly the cut order.
The cap multiplies across this separation. For the two individual
projected caps, a nonregular section on the opposite shore gives the
stronger bound of half the original cap.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Cut

open Matrix Module Cap Binary
open scoped Classical

private theorem opposite {N : ℕ} (s : Fin N → Bool) (d : Bool) :
    (shore s d)ᶜ = shore s (!d) := by
  ext i
  cases d <;> simp [shore]

private theorem split_padded {ι : Type} (S : Set ι)
    (U : Submodule ℚ (S → ℚ)) (V : Submodule ℚ (↥(Sᶜ : Set ι) → ℚ)) :
    padded S U ⊔ padded Sᶜ V = cutSum S U V := by
  apply le_antisymm
  · refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨hu,hz⟩ := mem_cutSum.mp hx
      exact mem_cutSum.mpr ⟨hu,(bot_le : ⊥ ≤ V) hz⟩
    obtain ⟨hv,hz⟩ := mem_cutSum.mp hx
    rw [compl_compl] at hz
    exact mem_cutSum.mpr ⟨(bot_le : ⊥ ≤ U) hz,hv⟩
  intro x hx
  obtain ⟨hu,hv⟩ := mem_cutSum.mp hx
  obtain ⟨y,zero,eq⟩ := exists_zero_extension S (restrictCoords ℚ S x)
  refine Submodule.mem_sup.mpr ⟨y,mem_cutSum.mpr ⟨eq.symm ▸ hu,
    by rw [Submodule.mem_bot,zero]⟩,x-y,mem_cutSum.mpr ⟨?_,?_⟩,by abel⟩
  · rwa [map_sub,zero,sub_zero]
  rw [compl_compl, Submodule.mem_bot, map_sub,eq,sub_self]

theorem padded_sup {N : ℕ} (X : Submodule ℚ (Fin N → ℚ)) (s : Fin N → Bool) :
    Binary.padded (shore s false) (Binary.project X (shore s false)) ⊔
      Binary.padded (shore s true) (Binary.project X (shore s true)) = separate X s := by
  have eq : shore s true = (shore s false)ᶜ := (opposite s false).symm
  rw [eq]
  exact split_padded _ _ _

end GroupOptimization.DeltaModularIP.Shared.Gain.Cut

/-! # Admissibility of the two recursive calls -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {n D C a k : ℕ}

def glued (s : Fin n → Bool) (L R : Block n) : Duo n :=
  ⟨s, fun d ↦ if d then R else L⟩

structure Projects (X : Submodule ℚ (Fin n → ℚ)) (s : Fin n → Bool) (d : Bool)
    (B : Block n) : Prop where
  full : LinearIndependent ℚ (overQ B.T).row
  space : rowSpace B.T = Binary.padded (shore s d) (Binary.project X (shore s d))
  support : ∀ r j, s j ≠ d → B.T r j = 0

variable {s : Fin n → Bool} {X : Submodule ℚ (Fin n → ℚ)} {L R : Block n}

theorem glued_space (l : Projects X s false L) (r : Projects X s true R) :
    (glued s L R).space = separate X s :=
  (congrArg₂ (· ⊔ ·) l.space r.space).trans (padded_sup X s)

end GroupOptimization.DeltaModularIP.Shared.Gain.Cut

end
