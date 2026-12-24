import TrimodularIP.Positive.Restriction
import TrimodularIP.Sites.Fibers

/-!
# Restricting the local hypotheses of Section 10 to the coordinates of Section 5
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Finset Sites Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n s : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {j : κ} {S : Set ι} {I : Finset ι} {P : Matrix (Fin n) (Fin s) ℤ}
  {u : Fin s → S} {i k : ι} {m : κ → ℤ}


/-- The chart of Lemma 5.2 retains all row names, even for identically
zero rows. This lets the same finset I index the two local geometries. -/
structure Restriction (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (S : Set ι) (I : Finset ι) (P : Matrix (Fin n) (Fin s) ℤ)
    (u : Fin s → S) : Prop where
  source : MassRows D F γ
  chart : Face.Chart D S P u
  data : Projection.LocalData (D * P) (F * realMat P) (γ ᵥ* P) I

theorem Local.restriction [Fintype κ] (h : Local D F γ j S I) (hi : I.Nonempty) :
    ∃ (s : ℕ) (P : Matrix (Fin n) (Fin s) ℤ) (u : Fin s → S), Restriction D F γ S I P u := by
  obtain ⟨s,P,u,c,hb⟩ := Face.build_chart h.rows S
  exact ⟨s,P,u,h.rows,c,h.chart_data hi c hb⟩

namespace Restriction
variable (c : Restriction D F γ S I P u)
include c

theorem ray (r : Fin s → ℤ) :
    PositionRay (D * P) r ↔ PositionRay D (P *ᵥ r) := by
  rw [positionRay_iff c.data.rows.rounding,positionRay_iff c.source.rounding,← c.chart.extreme]
  unfold PrimitiveExtremeRay
  simp only [c.chart.cone,restrict_eval]

theorem supported (r : Fin s → ℤ) : On D S (realVec (P *ᵥ r)) := by
  rw [realVec_mulVec]
  exact c.chart.supported _

theorem onto {x : Fin n → ℤ} (hx : On D S (realVec x)) :
    ∃ r : Fin s → ℤ, P *ᵥ r = x := by
  refine ⟨Face.read D u *ᵥ x,c.chart.lift x ?_⟩
  unfold On at hx
  rw [← realVec_mulVec] at hx
  simpa using hx

theorem lift {r : Fin s → ℤ} (hi : i ∈ I) :
    Projection.IsLift (D * P) I i r ↔ Lift D S I i (P *ᵥ r) := by
  constructor
  · intro h
    refine ⟨(c.ray r).mp h.1,c.supported r,fun k hk ↦ ?_⟩
    rw [realVec_mulVec,← restrict_eval,(Projection.lift_mem c.data h).2 k hk]
    simp [Projection.bit]
  · rintro ⟨hr,_,he⟩
    have ht := (c.ray r).mpr hr
    refine ⟨ht,(Projection.ray_fiber c.data ht (singleton_subset_iff.mpr hi)).mp
      ⟨ht.nonneg,fun k hk ↦ ?_⟩⟩
    rw [restrict_eval,← realVec_mulVec,he k hk]
    simp [Projection.bit]

theorem count {r : Fin s → ℤ} (hr : PositionRay (D * P) r) :
    sumAt D I (realVec (P *ᵥ r)) = (Projection.footprint (D * P) I r).card := by
  rw [realVec_mulVec,sumAt,← restrict_eval]
  rw [sum_congr (s₂ := I) rfl (fun i hi ↦ Projection.reading_bit c.data hr hi)]
  have he : Projection.footprint (D * P) I r ⊆ I := filter_subset _ _
  simp only [Projection.bit,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr he]
  simp

theorem noTwo (hn : NoTwo D S I) : Projection.NoTwo (D * P) I := by
  intro r hr he
  apply hn _ ((c.ray r).mp hr) (c.supported r)
  rw [c.count hr,he]
  norm_num

end Restriction

end GroupOptimization.TrimodularIP.Positive
