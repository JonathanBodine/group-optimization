import GeneralDeltaIP.Paper3.CliqueMap

/-!
# Deleting a block of rows and pivoting one column at a time
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {E M : Type} [Fintype M] [DecidableEq M]
    {U : Space E} {A : Mat M E}

omit [Fintype M] in
theorem restrict_single {S : Set M} (i : S) :
    restrictCoords (ZMod 2) S (Pi.single i.val 1) = Pi.single i 1 := by
  ext j
  simp [Pi.single_apply,Subtype.ext_iff]

theorem erase_block (shows : Shows U A) (full : Complete A) (S : Set M) :
    Shows (center U (labelsOn A S)) (colMap (restrictCoords (ZMod 2) Sᶜ) A) ∧
    Complete (colMap (restrictCoords (ZMod 2) Sᶜ) A) := by
  refine ⟨shows_center shows _ Subtype.val _ ?_ ?_,
    complete_map full _ Subtype.val (fun j ↦ restrict_single j)⟩
  · intro e he
    exact funext fun i ↦ show A.col e i.val = 0 from
      by_contra fun hn ↦ i.property (he hn)
  intro v h i
  by_cases hi : i ∈ S
  · obtain ⟨e,he⟩ := full.units i
    have h' : e ∈ labelsOn A S := by
      intro j hj
      by_cases eq : j = i
      · exact eq.symm ▸ hi
      simp [he,eq] at hj
    have hz : restrictCoords (ZMod 2) Sᶜ (Pi.single i 1) = 0 := by
      ext j
      have ne : j.val ≠ i := fun eq ↦ j.property (eq.symm ▸ hi)
      simp [ne]
    rw [hz,dotProduct_zero]
    simpa [he] using h _ h'
  rw [restrict_single (S := Sᶜ) ⟨i,hi⟩,dotProduct_single_one]
  rfl

def pivot (z : Bits M) (w : M) : Bits M →ₗ[ZMod 2] Bits ↥({w}ᶜ : Set M) :=
  (restrictCoords _ _).comp
    (LinearMap.id + (LinearMap.proj w : Bits M →ₗ[ZMod 2] ZMod 2).smulRight z)

omit [Fintype M] [DecidableEq M] in
theorem pivot_apply (z x : Bits M) (w : M) :
    pivot z w x = restrictCoords (ZMod 2) {w}ᶜ (x + x w • z) := rfl

theorem pivot_step (shows : Shows U A) (full : Complete A) (e : E) (w : M)
    (hw : A.col e w = 1) :
    Shows (center U {e}) (colMap (pivot (A.col e) w) A) ∧
    Complete (colMap (pivot (A.col e) w) A) := by
  refine ⟨shows_center shows _ Subtype.val _ ?_ ?_,complete_map full _ Subtype.val ?_⟩
  · rintro j (rfl : j = e)
    rw [pivot_apply,hw,one_smul,show A.col j + A.col j = 0 from
      funext fun _ ↦ CharTwo.add_self_eq_zero _,map_zero]
  · intro v hv i
    rw [pivot_apply]
    have h : v ⬝ᵥ A.col e = 0 := hv e (Set.mem_singleton e)
    have hz : restrictCoords (ZMod 2) ({w}ᶜ : Set M)ᶜ
        (Pi.single i 1 + (Pi.single i 1 : Bits M) w • A.col e) = 0 := by
      ext j
      have eq : j.val = w := not_not.mp j.property
      simp [eq,show A w e = 1 from hw,CharTwo.add_self_eq_zero]
    change v i = restrictCoords (ZMod 2) {w}ᶜ v ⬝ᵥ _
    rw [← dotProduct_restrictCoords _ _ _ hz,dotProduct_add,dotProduct_single_one,
      dotProduct_smul,h,smul_zero,add_zero]
  intro i
  have ne : w ≠ i.val := fun eq ↦ i.property (show i.val = w from eq.symm)
  rw [pivot_apply, Pi.single_eq_of_ne ne, zero_smul, add_zero, restrict_single]

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
