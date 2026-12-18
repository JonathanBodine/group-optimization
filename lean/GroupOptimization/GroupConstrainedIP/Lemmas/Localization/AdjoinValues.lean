import GroupOptimization.GroupConstrainedIP.Lemmas.Localization.AdjoinNear

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Localization
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n D : ℕ} {F : Mat ℤ p n} {a b : Vec ℤ p} {l u : Option ℤ}

def cost (c : Fractions n) (ct : Fractions 1) (x : Vec ℚ n) (t : ℚ) :=
  c.val ⬝ᵥ x + ct.val 0 * t

def plug (c : Fractions n) (ct : Fractions 1) : Fractions (n+1) :=
  ⟨attach c.num (ct.num 0),attach c.den (ct.den 0),
    all.mpr ⟨fun j ↦ by simpa using c.pos j,by simpa using ct.pos 0⟩⟩

def front (x : Fractions (n+1)) : Fractions n := ⟨drop x.num,drop x.den,fun i ↦ x.pos i.castSucc⟩
def back (x : Fractions (n+1)) : Fractions 1 :=
  ⟨fun _ ↦ x.num (Fin.last n),fun _ ↦ x.den (Fin.last n),fun _ ↦ x.pos _⟩

@[simp] theorem rejoin (x : Fractions (n+1)) :
    attach (front x).val ((back x).val 0) = x.val := eta x.val

def display (z : Bool) (x : Fractions (n+1)) :=
  withResult (.pair (.bit z) (.pair (.fractions (front x)) (.fractions (back x))))

theorem cost_eq (c : Fractions n) (ct : Fractions 1) (x : Vec ℚ n) (t : ℚ) :
    (plug c ct).val ⬝ᵥ attach x t = cost c ct x t := by
  simp [cost,dotProduct,plug,Fin.sum_univ_castSucc,Fractions.val]

theorem intCost (w : Vec ℚ (n+1)) (x : Vec ℤ n) (t : ℤ) :
    evaluate w (attach x t) = w ⬝ᵥ attach (intVec ℚ x) (t : ℚ) := by
  simp [evaluate,intVec,dotProduct,Fin.sum_univ_castSucc,mul_comm]

variable {c : Fractions n} {ct : Fractions 1}

end GroupOptimization.GroupConstrainedIP.Localization
