module

public import GroupOptimization.Wall.Reduction

/-!
# Quasipolynomial wall parameters

Wall parameters for Theorem 1.3. The parameters are primitive
recursive, with an explicit estimate for the degree as a function of m.
-/

@[expose] public section

namespace GroupOptimization.Wall.Sizes

open WallAccess Elementary
open scoped Classical

def P (m : ℕ) := 1000 * m^2
def N (m : ℕ) := 4 * m^2 * P m
def J (m : ℕ) := 2 * m * P m
def U (m : ℕ) := 100 * m^2 * (J m + 1)
def L (m : ℕ) := Nat.log 2 m + 1
def q (m : ℕ) := U m ^ L m + 2
def bound (a m : ℕ) := m^4 * N m * tower a (q m)

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_log : Primrec (Nat.log 2) := by
  have hp : PrimrecRel (fun n k : ℕ ↦ 2^k ≤ n) :=
    Primrec.nat_le.comp (primrec_pow.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  refine (Primrec.nat_findGreatest Primrec.id hp).of_eq fun n ↦ ?_
  by_cases hn : n = 0
  · subst n
    simp
  refine le_antisymm ?_ (Nat.le_findGreatest (Nat.log_le_self ..) (Nat.pow_log_le_self _ hn))
  by_contra! hx
  have h := Nat.findGreatest_spec (P := fun k ↦ 2^k ≤ n)
    (Nat.log_le_self 2 n) (Nat.pow_log_le_self 2 hn)
  exact ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn).mp hx).not_ge h

theorem primrec_N : Primrec N :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 4) (primrec_pow.comp Primrec.id (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 1000) (primrec_pow.comp Primrec.id (Primrec.const 2)))

theorem primrec_U : Primrec U := by
  have hp : Primrec P :=
    Primrec.nat_mul.comp (Primrec.const 1000) (primrec_pow.comp Primrec.id (Primrec.const 2))
  have hj : Primrec J :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) hp
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 100) (primrec_pow.comp Primrec.id (Primrec.const 2)))
    (Primrec.succ.comp hj)

theorem primrec_q : Primrec q :=
  Primrec.nat_add.comp (primrec_pow.comp primrec_U (Primrec.succ.comp primrec_log))
    (Primrec.const 2)

theorem primrec_bound (a : ℕ) : Primrec (bound a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec_pow.comp Primrec.id (Primrec.const 4)) primrec_N)
    ((tower_primrec a).comp primrec_q)

theorem elementary (a : ℕ) : Small id (bound a) := by
  have x := Small.base (s := id (α := ℕ))
  have x₂ := x.pow (Small.const 2)
  have hp : Small id P := (Small.const 1000).mul x₂
  have hn : Small id N := ((Small.const 4).mul x₂).mul hp
  have hj : Small id J := ((Small.const 2).mul x).mul hp
  have hu : Small id U := ((Small.const 100).mul x₂).mul (hj.add (Small.const 1))
  have hl : Small id L := (x.mono fun n ↦ Nat.log_le_self 2 n).add (Small.const 1)
  have hq : Small id q := (hu.pow hl).add (Small.const 2)
  have ht : Small id (tower a) := ⟨a,fun _ ↦ le_rfl⟩
  exact ((x.pow (Small.const 4)).mul hn).mul (ht.comp q hq)

variable {m j : ℕ}

theorem walks (hm : 2 ≤ m) : 1 ≤ N m := by
  unfold N P
  have : 0 < m := by omega
  exact Nat.succ_le_of_lt (by positivity)

theorem extra (hm : 2 ≤ m) : 2*m + 5 ≤ N m := by
  have hx : m ≤ m^2 := Nat.le_self_pow (by decide) m
  have hp : 1 ≤ P m := by unfold P; omega
  exact le_trans (show 2*m+5 ≤ 4*m^2 by nlinarith) (Nat.le_mul_of_pos_right _ hp)

theorem margin (hm : 2 ≤ m) : N m < U m := by
  have h₁ : 0 < m := by omega
  have h₂ : P m ≤ J m := Nat.le_mul_of_pos_left _ (by positivity)
  have hp : 0 < m^2 := by positivity
  unfold U N
  nlinarith

theorem scale (m : ℕ) : U m ≤ U m ^ L m :=
  Nat.le_self_pow (by simp [L]) _

theorem parameters (hm : 2 ≤ m) : 1 ≤ N m ∧ N m < q m :=
  ⟨walks hm,((margin hm).trans_le (scale m)).trans_le (Nat.le_add_right ..)⟩

theorem slots (hm : 2 ≤ m) (hj : j ≤ m) :
    (2*j+1) * pieceCount j < N m := by
  have hs : pieceCount j ≤ P m := by unfold P pieceCount; gcongr; decide
  have hp : 0 < P m := by
    unfold P
    have : 0 < m := by omega
    positivity
  have hi : 2*j+1 < 4*m^2 := by nlinarith
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hs) (Nat.mul_lt_mul_of_pos_right hi hp)

end GroupOptimization.Wall.Sizes
