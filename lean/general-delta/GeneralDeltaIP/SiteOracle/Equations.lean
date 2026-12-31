import GeneralDeltaChallenges.SiteOracle
import GeneralDeltaIP.RegularBase.Base
import GeneralDeltaIP.HeightDisplay.Linear
import GeneralDeltaIP.SortedLift.Channels
import GeneralDeltaIP.ThinTransport.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

namespace SitePricing

open TrimodularIP.Margin TrimodularIP.Program

open private cast_kernel from GeneralDeltaIP.ThinTransport.Results

variable {D : Site n k} {r g : ℕ} {H : Matrix (Fin r) (Fin n) ℤ}

def request (D : Site n k) (h : Fin 3 → ℤ) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (a : L.G) (H : Matrix (Fin r) (Fin n) ℤ) : Base :=
  ⟨n,r,H,H *ᵥ shift D.a D.b D.c 1 h,⟨L.m,L.G,L.add,L.e,γ,a⟩,.bit false⟩

theorem ready (valid : D.Valid) (h : Fin 3 → ℤ) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (a : L.G) (ord : L.m ≤ g)
    (cert : Cap.Presents H (Binary.dual (Cap.rowSpace D.T))) :
    (request D h L γ a H).Ready regularDisplay 1 g := by
  obtain ⟨_,_,_,given⟩ := valid
  have cap : Cap.rho (Cap.rowSpace H) ≤ 1 := by
    rw [cert.2,Cap.rho_dual]
    exact Cap.rho_le_iff.mpr (Binary.tu_lift (private_data given).1).1
  exact ⟨cert.1,cap,ord,cap⟩

theorem feasible (valid : D.Valid) (h : Fin 3 → ℤ) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (a : L.G) (cert : Cap.Presents H (Binary.dual (Cap.rowSpace D.T)))
    (x : Fin n → ℤ) :
    (request D h L γ a H).feasible D.I x ↔ D.accepts h x ∧ Gain.label γ x = a := by
  obtain ⟨_,_,_,given⟩ := valid
  obtain ⟨_,U,eq,ker⟩ := HeightsFrame.dualMatrix (private_data given).2.1
  have same := cert.2.trans eq.symm
  let z := shift D.a D.b D.c 1 h
  have e : H *ᵥ x = H *ᵥ z ↔ Fiber D.T D.a D.b D.c 1 h x := by
    change _ ↔ ∃ v, (realMatrix D.T)ᵀ *ᵥ v = realGain (x-z)
    rw [← ker,← sub_eq_zero,← mulVec_sub,← cast_kernel]
    exact ⟨real_kernel_mono same.ge,real_kernel_mono same.le⟩
  change D.I.Contains x ∧ H *ᵥ x = H *ᵥ z ∧ Gain.label γ x = a ↔ _
  rw [e,Site.accepts,and_assoc]

end SitePricing
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
