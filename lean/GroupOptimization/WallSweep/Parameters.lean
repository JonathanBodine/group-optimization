module

public import GroupOptimization.WallContacts.Model

/-!
# Elementary thresholds for the sweep

The number of columns is K times the order r of the original return
linkage. In particular K itself is independent of r. This is important
for applying the same estimate in the anchored-linkage argument.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Sweep

open Elementary

/-- u rows per interval needed in the sparse case, h = v+s intervals. -/
def z (a : Contacts.Args) := a.1 * (a.2.1 + a.2.2)

/-- Allow all subsets of the rows as possible colors. -/
def rounds (a : Contacts.Args) := 2 ^ z a * (a.2.1 + a.2.2)

/-- The first term covers all discarded columns, including ties.
The second gives u columns of identical color. -/
def K (a : Contacts.Args) := (z a + 3) * rounds a + a.1 * (rounds a)^(z a)

theorem positive {u v s : ℕ} (hu : 0 < u) (hv : 0 < v) :
    0 < z (u,v,s) ∧ 0 < K (u,v,s) := by
  have hh := lt_of_lt_of_le hv (Nat.le_add_right v s)
  have hd : 0 < rounds (u,v,s) := Nat.mul_pos (Nat.pow_pos (by decide)) hh
  exact ⟨Nat.mul_pos hu hh,lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ _) hd)
    (Nat.le_add_right _ _)⟩

theorem enough (a : Contacts.Args) {r : ℕ} (hr : 0 < r) :
    rounds a * (3*r + z a) + (rounds a)^(z a) * a.1 ≤ K a * r := by
  unfold K
  rw [Nat.add_mul, Nat.mul_comm _ (rounds a), Nat.mul_assoc, Nat.add_mul (z a),
    Nat.mul_comm a.1]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by
    have := Nat.le_mul_of_pos_right (z a) hr
    omega)) (Nat.le_mul_of_pos_right _ hr)

/-- Primitive recursion and elementary growth in u+v+s. -/
theorem growth : Primrec z ∧ Primrec K ∧ Small Contacts.size z ∧ Small Contacts.size K := by
  have p : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have x : Primrec (fun a : Contacts.Args ↦ a.2.1+a.2.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have y : Primrec z := Primrec.nat_mul.comp Primrec.fst x
  have c : Primrec rounds := Primrec.nat_mul.comp (p.comp (Primrec.const 2) y) x
  have k : Primrec K := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp y (Primrec.const 3)) c)
    (Primrec.nat_mul.comp Primrec.fst (p.comp c y))
  have a : Small Contacts.size (fun i ↦ i.1) :=
    Small.base.mono fun _ ↦ by unfold Contacts.size; omega
  have b : Small Contacts.size (fun i ↦ i.2.1+i.2.2) :=
    Small.base.mono fun _ ↦ by unfold Contacts.size; omega
  have f : Small Contacts.size z := a.mul b
  have g : Small Contacts.size rounds := ((Small.const 2).pow f).mul b
  exact ⟨y,k,f,((f.add (Small.const 3)).mul g).add (a.mul (g.pow f))⟩

end GroupOptimization.WallBridge.Sweep
