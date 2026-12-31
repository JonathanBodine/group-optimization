import GeneralDeltaIP.Motions.Frame
import GeneralDeltaIP.ArmRounding.Results

/-!
# Midpoint lifts and the price homomorphism

The two signed midpoints supply a reversible diagonal motion. On its
box, basis labels and values extend by evaluation at the two chosen
positions. The same formula works when the second axis is zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Motions

open Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {m r J : ℕ}

private theorem midpoint {x y z : Transfer} (hx : A.Can x) (hy : A.Can y)
    (sum : x + y = (2 : ℤ) • z) : A.Can z := by
  obtain ⟨u, hu, tx⟩ := hx
  obtain ⟨v, hv, ty⟩ := hy
  rw [← tx, ← ty] at sum
  obtain ⟨w, _, lift, _, _, trace, _⟩ :=
    armRounding.midpoint A.σ A.tu A.full hu hv sum
  exact ⟨w, lift, trace⟩

theorem diagonal {t s : Transfer} (ht : A.High (2*r) t) (hs : A.High (2*r) s) :
    A.High r (t+s) := by
  constructor
  · apply midpoint ht.1 hs.1
    rw [Nat.cast_mul, Nat.cast_ofNat, ← smul_add, mul_smul]
  apply midpoint ht.2 hs.2
  rw [Nat.cast_mul, Nat.cast_ofNat, ← smul_add, neg_smul, mul_smul, neg_smul, smul_neg]

namespace Frame

variable (D : Frame A m) (a b : G) (v w : ℤ)

def price : Transfer →+ Tag G where
  toFun x := (x D.a • a + x D.b • b, x D.a * v + x D.b * w)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Pi.add_apply, add_smul, add_mul, Prod.fst_add, Prod.snd_add] <;> abel

theorem linear
    (att : ∀ i j : ℤ, |i| ≤ ((2*J+2 : ℕ) : ℤ) → |j| ≤ ((2*J+2 : ℕ) : ℤ) →
      A.Attains (i • D.t + j • D.s) (i • a + j • b) (i*v + j*w))
    (x : Transfer) (hx : x ∈ D.space) (box : Box (2*J+2) x) :
    A.Attains x (D.price a b v w x).1 (D.price a b v w x).2 := by
  have h := att _ _ (box D.a) (box D.b)
  rw [D.expand hx] at h
  exact h

end Frame

end GroupOptimization.GeneralDeltaIP.Packing.Motions
