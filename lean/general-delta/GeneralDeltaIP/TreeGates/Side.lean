import GeneralDeltaChallenges.QuietPacking
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Extract

/-! # Cutting a signed solution where its trace is zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Layout

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n e b l : ℕ} {D : Arena N n e} (L : Layout D b l)

@[simp] theorem left_mem (U : Finset (Fin b)) (j : Fin l) (i : Fin N) :
    L.ρ (.inl i) ∈ L.side U j ↔ L.home i ∈ U := by simp [side]

@[simp] theorem right_mem (U : Finset (Fin b)) (j h : Fin l) (i : Fin 3) :
    L.ρ (.inr (h,i)) ∈ L.side U j ↔ h ≠ j ∧ L.S.tree.parent h ∈ U := by simp [side]

theorem sides_disjoint (U : Finset (Fin b)) (j : Fin l) :
    Disjoint (L.side U j) (L.side Uᶜ j) := by
  rw [disjoint_left]
  intro a
  obtain ⟨i,rfl⟩ := L.ρ.surjective a
  rcases i with i|⟨h,i⟩ <;> simp_all

theorem balanced (j : Fin l) : D.Balanced (L.trace j) := by
  intro u hu
  have h := Traces.traceSum ((L.read u).mp hu).1
    (mem_univ (L.S.tree.parent j)) (j := j) (Or.inl rfl)
  simpa [L.fixed, trace] using h

def mask (U : Finset (Fin b)) (j : Fin l) (u : Fin n → ℤ) (a : Fin n) :=
  if a ∈ L.side U j then u a else 0

theorem mask_on (U : Finset (Fin b)) (j : Fin l) (u : Fin n → ℤ) :
    On (L.side U j) (L.mask U j u) := fun a ha ↦ by simp [mask, ha]

theorem mask_sum (U : Finset (Fin b)) (j : Fin l) {u : Fin n → ℤ}
    (hz : u ∘ L.trace j = 0) : L.mask U j u + L.mask Uᶜ j u = u := by
  funext a
  obtain ⟨i,rfl⟩ := L.ρ.surjective a
  rcases i with i|⟨h,i⟩
  · by_cases he : L.home i ∈ U <;> simp [mask, he]
  · by_cases eq : h = j
    · subst h
      have z : u (L.ρ (.inr (j,i))) = 0 := congrFun hz i
      simp [mask, z]
    by_cases he : L.S.tree.parent h ∈ U <;> simp [mask, he, eq]

theorem mask_ker (U : Finset (Fin b)) (j : Fin l)
    (same : ∀ h, j ≠ h → (L.S.tree.parent h ∈ U ↔ L.S.tree.child h ∈ U))
    {u : Fin n → ℤ} (hu : D.E *ᵥ u = 0) (hz : u ∘ L.trace j = 0) :
    D.E *ᵥ L.mask U j u = 0 := by
  obtain ⟨joint, pins⟩ := (L.read _).mp hu
  apply (L.read _).mpr
  refine ⟨?_, fun i hi ↦ by simp [mask, pins i hi]⟩
  intro v hv
  have orig (a i) (he : L.S.pos v a = some i) :
      L.mask U j u (L.ρ (.inl a)) = if v ∈ U then u (L.ρ (.inl a)) else 0 := by
    have own := (L.own a v).mp (by simp [he])
    simp [mask, own]
  have edge (h) (hh : L.S.incident v h) (i) :
      L.mask U j u (L.ρ (.inr (h,i))) = if v ∈ U then u (L.ρ (.inr (h,i))) else 0 := by
    by_cases eq : h = j
    · subst h
      have z : u (L.ρ (.inr (j,i))) = 0 := congrFun hz i
      simp [mask, z]
    rcases hh with rfl|rfl
    · simp [mask, eq]
    · simp [mask, eq, same _ (Ne.symm eq)]
  by_cases inside : v ∈ U
  · obtain ⟨z, ker, lab, link⟩ := joint v hv
    exact ⟨z, ker, fun a i he ↦ by simp [lab a i he, orig a i he, inside],
      fun h hh i ↦ by simp [link h hh i, edge h hh i, inside]⟩
  obtain ⟨z, ker, lab, link⟩ := Traces.zeros (U := univ) (R := ℤ) L.valid v hv
  exact ⟨z, ker, fun a i he ↦ by simp [lab a i he, orig a i he, inside],
    fun h hh i ↦ by simp [link h hh i, edge h hh i, inside]⟩

end GroupOptimization.GeneralDeltaIP.Packing.Layout
