import GroupOptimization.GroupConstrainedIP.Lemmas.Localization.AdjoinRegion

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Localization
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n D : ℕ} {F : Mat ℤ p n} {a b : Vec ℤ p} {l u : Option ℤ}

variable {L : Labelling.{0} n} {g : L.G} {w : Vec ℚ (n+1)}

def join (L : Labelling.{0} n) (g : L.G) : Labelling.{0} (n+1) :=
  ⟨L.m,L.G,L.add,L.e,attach L.γ g,L.r⟩

theorem lastReading (F : Mat ℤ p n) (a : Vec ℤ p) (x : Vec ℝ (n+1)) :
    (realMat (border F a) *ᵥ x) (Fin.last p) = x (Fin.last n) := by
  rw [← eta x,read_real,last,last]

def good (F : Mat ℤ p n) (a b : Vec ℤ p) (l u : Option ℤ)
    (L : Labelling.{0} n) (g : L.G) (x : Vec ℤ n) (t : ℤ) :=
  ColumnRelaxed F a b l u (intVec ℚ x) t ∧ evaluate L.γ x + t • g = L.r

theorem castAttach (x : Vec ℤ n) (t : ℤ) :
    toReal (attach (intVec ℚ x) (t : ℚ)) = intVec ℝ (attach x t) := by
  ext i;induction i using Fin.lastCases <;> simp [intVec,toReal,ratVec]

theorem int_iff (x : Vec ℤ n) (t : ℤ) :
    valid F a b l u (intVec ℝ (attach x t)) ∧ evaluate (attach L.γ g) (attach x t) = L.r ↔
      good F a b l u L g x t := by
  rw [← castAttach,rat_valid,eval]
  rfl

end GroupOptimization.GroupConstrainedIP.Localization
