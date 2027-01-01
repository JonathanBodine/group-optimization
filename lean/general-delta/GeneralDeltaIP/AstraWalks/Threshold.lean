import GeneralDeltaChallenges.AstraWalksContacts
import GroupOptimization.Elementary.Traversal
import GroupOptimization.Elementary.Ramsey

/-! # The reservation and comparison counts fit the history budget

The homogeneous comparison extraction of Paper II uses far fewer
horizontal rows than the history argument. Its Ramsey bound is absorbed
by the same sample, using the factorial in the definition of z.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open Elementary

theorem adequate (r b : ℕ) (hr : 2 ≤ r) (hb : 2 ≤ b) : ∃ k w, Adequate r b k w := by
  obtain ⟨k,w,ek,_,hk,hw,hf⟩ := FenceTraversals.explicit.{0} _ (show 2 ≤ size r b from le_max_left ..)
  refine ⟨k,w,hr,hb,hk,hw,?_,hf⟩
  refine le_trans ?_ (le_trans (le_max_left k (w+2*size r b)) (le_max_right _ _))
  have big : 2 ≤ size r b := le_max_left ..
  rw [ek,traverseRows]
  apply Nat.le_add_right_of_le
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  nlinarith

def reserve (r b w : ℕ) := size r b + w + size r b

def horizontals (r b k w : ℕ) := 2*(k*reserve r b w)

def length (r b k w : ℕ) := 3*reserve r b w + k + 3

def need (r b k w : ℕ) :=
  let t := horizontals r b k w
  comparisons t (length r b k w) 1 * (2*t+1)

private theorem factorial (h : ℕ) (big : 8 ≤ h) : 10*h^3 ≤ h.factorial := by
  induction h, big using Nat.le_induction with
  | base => decide
  | succ h big ih =>
    rw [Nat.factorial_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    calc
      _ ≤ 10*(2*h)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8*(10*h^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem exponent {h t a k : ℕ} (bh : 8 ≤ h) (bk : 1 ≤ k) (kh : k ≤ h)
    (lt : t ≤ 2*(k*h)) (la : a ≤ 5*h) :
    (2*(t*t)+1) + (2*(t*t)+(a+1)) ≤ 2*k*h.factorial := by
  have p : 4*(t*t) ≤ 16*k*h^3 := calc
    _ ≤ 4*((2*(k*h))*(2*(k*h))) := by gcongr
    _ = 16*k*(k*h^2) := by ring
    _ ≤ 16*k*(h*h^2) := by gcongr
    _ = _ := by ring
  have q : 5*h+2 ≤ 4*k*h^3 := calc
    5*h+2 ≤ 4*(h*h^2) := by
      have g := Nat.mul_le_mul_left h (by nlinarith : 2 ≤ h^2)
      nlinarith
    _ ≤ 4*k*h^3 := by rw [show h*h^2 = h^3 by ring]; gcongr; omega
  have := Nat.mul_le_mul_left (2*k) (factorial h bh)
  nlinarith

private theorem ramsey_le {a t z h : ℕ} (bh : 2 ≤ h)
    (room : (2*(t*t)+1) + (2*(t*t)+(a+1)) ≤ z) :
    comparisons t a 1 ≤ h^(2^z) := by
  let c := (3^t)^t
  let p := 2*(t*t)
  have small (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have u : c ≤ 2^p := by
    unfold c p
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
  have s : c+1 ≤ 2^(p+1) := by
    have a' : 0 < 2^p := by positivity
    rw [pow_succ]
    omega
  have l : c*a + 1 ≤ 2^(p+(a+1)) := by
    rw [pow_add]
    exact (show c*a + 1 ≤ 2^p*(a+1) by
      have := Nat.mul_le_mul_right a u
      rw [mul_add,mul_one]
      have : 0 < 2^p := by positivity
      omega).trans (Nat.mul_le_mul_left _ (small _))
  have e : (p+1)*(c*a+1) ≤ 2^z := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) room)
    change _ ≤ 2^((p+1)+(p+(a+1)))
    rw [pow_add]
    exact Nat.mul_le_mul (small _) l
  apply max_le
  · exact Nat.one_le_pow _ _ (by omega)
  calc
    (c+1)^(c*a+1) ≤ (2^(p+1))^(c*a+1) := Nat.pow_le_pow_left s _
    _ = 2^((p+1)*(c*a+1)) := (pow_mul ..).symm
    _ ≤ 2^(2^z) := Nat.pow_le_pow_right (by decide) e
    _ ≤ _ := Nat.pow_le_pow_left bh _

theorem counts (u : Adequate r b k w) (n : ℕ) :
    0 < horizontals r b k w ∧ horizontals r b k w ≤ rows r b k w ∧
    need r b k w * n ≤ budget r b k w n := by
  let h := height r b k w
  let z := rows r b k w
  let t := horizontals r b k w
  have hk := u.hk
  have hw := u.hw
  have bh : 8 ≤ h := u.large
  have kh : k ≤ h := (le_max_left ..).trans (le_max_right ..)
  have rh : reserve r b w ≤ h := by
    unfold reserve h height
    omega
  have lt : t ≤ 2*(k*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rh)
  have room : (2*(t*t)+1) + (2*(t*t)+(length r b k w+1)) ≤ z :=
    (exponent bh hk kh lt (by unfold length; omega)).trans (Nat.le_add_right ..)
  have nt : 0 < t := by unfold t horizontals reserve; positivity
  have tz : t ≤ z := by nlinarith
  refine ⟨nt,tz,?_⟩
  have m : comparisons t (length r b k w) 1 ≤ sample r b k w := ramsey_le (by omega : 2 ≤ h) room
  have big : 0 < sample r b k w := by unfold sample; have := u.large; positivity
  have g : sample r b k w*(z+1) ≤ histories r b k w :=
    Nat.le_mul_of_pos_right _ (by change 0 < (sample r b k w*z*3^z)^z; have : 0 < z := (by omega); positivity)
  calc
    _ ≤ sample r b k w * (2*(z+1)) * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul m (by omega))
    _ = 2*n*(sample r b k w*(z+1)) := by ring
    _ ≤ 2*n*histories r b k w := Nat.mul_le_mul_left _ g
    _ ≤ _ := by unfold budget; omega

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
