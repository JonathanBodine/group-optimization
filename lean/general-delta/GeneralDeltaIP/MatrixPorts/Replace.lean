import GeneralDeltaIP.MatrixPorts.Collect
import GeneralDeltaIP.MatrixPorts.Types

/-!
# Replacing paid columns by representatives of the same type

Keep every reversible value in place. For each paid value, move it
to the matching signed column. The resulting terms have the same
matrix images as the originals, even when destinations coincide.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

namespace Rules

variable {a c r : ℕ} {U : Rules a} {e : Fin c ≃ U.Token}
    {A : Matrix (Fin r) (Fin a) ℤ} {S R : Finset (Fin c)}

private theorem move {τ : Fin c → Fin 243}
    (types : ∀ t u, τ t = τ u →
      A *ᵥ Pi.single (e t).val (U.sign (e t)) = A *ᵥ Pi.single (e u).val (U.sign (e u)))
    (sub : S.image τ ⊆ R.image τ) {j : Fin a} {x : ℤ} (fit : Fits e S j x) :
    ∃ w : Fin a → ℤ, A *ᵥ w = A *ᵥ Pi.single j x ∧ (∀ l, Fits e R l (w l)) ∧
      (¬ U.ok j (-x) → ∃ l, ¬ U.ok l (-w l)) := by
  by_cases free : U.ok j (-x)
  · have good : Fits e R j x := ⟨fit.1, fit.2.1, fun h ↦ (h free).elim⟩
    exact ⟨Pi.single j x, rfl, fits_single good, fun h ↦ (h free).elim⟩
  obtain ⟨t, ht, rfl⟩ := fit.2.2 free
  obtain ⟨u, hu, same⟩ := mem_image.mp (sub (mem_image_of_mem τ ht))
  have hx : U.Cost (e t).val x := ⟨fit.1, fit.2.1, free⟩
  have eq := (U.cost (e t)).unique fit.1 fit.2.1 hx.ne
  have h := U.cost (e u)
  have good : Fits e R (e u).val (U.sign (e u)) := ⟨h.1, h.2.1, fun _ ↦ ⟨u, hu, rfl⟩⟩
  refine ⟨Pi.single (e u).val (U.sign (e u)), ?_, fits_single good, fun _ ↦ ⟨(e u).val, ?_⟩⟩
  · rw [eq]
    exact types u t same
  simpa using h.2.2

theorem stable_types (tu : A.IsTotallyUnimodular) (rank : (overQ A).rank ≤ 5)
    (e : Fin c ≃ U.Token) :
    ∃ τ : Fin c → Fin 243, ∀ S, Admits A e S → ∀ R, S.image τ ⊆ R.image τ → Admits A e R := by
  obtain ⟨τ, types⟩ := column_types tu rank (fun t ↦ (e t).val) (fun t ↦ U.sign (e t))
    (fun t ↦ (U.cost (e t)).1)
  refine ⟨τ, ?_⟩
  rintro S ⟨x, ker, fit, j, paid⟩ R sub
  choose w eq good keep using fun i ↦ move types sub (fit i)
  refine collect tu w ?_ good ⟨j, keep j paid⟩
  rw [mulVec_sum]
  simp_rw [eq, mulVec_single]
  rw [← ker]
  funext i
  rw [Finset.sum_apply]
  rfl

end Rules

end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts
