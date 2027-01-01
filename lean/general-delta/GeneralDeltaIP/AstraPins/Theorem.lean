import GeneralDeltaIP.AstraPins.Persistent
import GeneralDeltaIP.AstraPins.Packing
import GeneralDeltaIP.AstraThree.Complete
import GeneralDeltaIP.AstraSystems.Limit
import GeneralDeltaIP.MixedSplitting.Results

/-! # Lemma 18.3. Uniform bounds in either parameterization. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pins

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S6
open Terminals (Frame)
open Paper.S6.Signed Gain.Reading Stable.Clause

variable {t m n c r p D q : ℕ} {A : Mat ℤ m t} {F : Frame n}
    {T : Mat ℤ r n} {C : Fin c → Finset (Fin t)}

theorem reduced (h : Coupled F) (p : Cap.rowSpace T = F.space)
    (b : Cap.rho (Cap.rowSpace T) ≤ D) (one : T *ᵥ (1 : Fin n → ℤ) = 0)
    (lim : Gain.PackLimit T univ c) : Flow.WingFamily (D+c) n (Cap.rowSpace T) := by
  obtain ⟨R,_,result⟩ := Three.algorithm (Ω := Unit) (n := fun _ ↦ n)
    (F := fun _ ↦ F) (fun _ ↦ h)
  obtain ⟨d,r⟩ := Three.finish F _ h (result ())
  have x := r (Fintype.equivFin _)
  exact Three.Region.wing x.catalogue (x.rowSpace.trans p.symm) one lim b

theorem capPins (c D : ℕ) :
    ∃ K, ∀ {n r : ℕ} (F : Frame n) (T : Mat ℤ r n), Coupled F →
      Cap.rowSpace T = F.space → Cap.rho (Cap.rowSpace T) ≤ D → Limit c K T := by
  obtain ⟨K,b⟩ := Flow.pin_display Flow.wingPin (D+c) c
  refine ⟨K,?_⟩
  intro n r F T h p cap one lim
  obtain ⟨Z,z,ok⟩ := b T (reduced h p cap one lim) one lim
  exact ⟨Z,z,persist ok⟩

theorem fewPins : FewPins := by
  constructor
  · intro c D _ _
    obtain ⟨K,hK⟩ := capPins c D
    refine ⟨K,?_⟩
    intro n r F T h p b
    apply hK F T h p
    rwa [p,← Cap.rho_dual F.space]
  intro c q _
  obtain ⟨K,hK⟩ := capPins c (2^q)
  refine ⟨K,?_⟩
  intro n r F T h p pack
  exact hK F T h p (by rw [p]; exact (minorBound F h pack).2)

end GroupOptimization.GeneralDeltaIP.Astra.Pins
