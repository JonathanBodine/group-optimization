import TrimodularIP.RecoveryCode.Window

/-! # Forward bisection with possibly unsound affirmative answers -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {m n : ℕ} {X Y : UnitBox (Fin m) n} {x y w c : Vec ℤ n} {t : ℤ} {f : ℕ}

def mid (a b : ℤ) := (a+b)/2

def advance (q : ℤ → Bool) (a b : ℤ) : ℤ × ℤ :=
  if b ≤ a+1 then (a,b) else if q (mid a b) then (mid a b,b) else (a,mid a b)

def interval (q : ℤ → Bool) (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a,b)
  | j+1 => let v := interval q a b j; advance q v.1 v.2

variable {q : ℤ → Bool} {a b : ℤ} {k : ℕ}

theorem nested (hab : a < b) (j : ℕ) :
    let v := interval q a b j
    a ≤ v.1 ∧ v.1 < v.2 ∧ v.2 ≤ b := by
  induction j with
  | zero => exact ⟨le_rfl,hab,le_rfl⟩
  | succ j ih =>
    simp only [interval,advance]
    split_ifs <;> dsimp only at * <;> unfold mid at * <;> omega

theorem bracket {P : ℤ → Prop} (hq : ∀ z, P z → q z = true)
    (ha : q a = true) (hb : ¬ P b) (hw : b-a ≤ 2^k)
    {j : ℕ} (hj : j ≤ k) : let v := interval q a b j
      q v.1 = true ∧ ¬ P v.2 ∧ v.2 - v.1 ≤ 2^(k-j) := by
  induction j with
  | zero => exact ⟨ha,hb,hw⟩
  | succ j ih =>
    obtain ⟨hl,hu,he⟩ := ih (by omega)
    rw [show k-j=k-(j+1)+1 by omega, pow_succ] at he
    have hp : 0 < (2:ℤ)^(k-(j+1)) := by positivity
    simp only [interval,advance]
    split
    · exact ⟨hl,hu,by omega⟩
    split
    · rename_i ht
      exact ⟨ht,hu,by unfold mid; omega⟩
    rename_i ht
    exact ⟨hl,fun h ↦ ht (hq _ h),by unfold mid; omega⟩

theorem reaches (hw : Window X w a b k)
    (hq : ∀ z, (∃ x, X.Qualifies w z x) → q z = true) (ha : q a = true) :
    let t := (interval q a b k).1
    q t = true ∧ ∀ x : Vec ℤ n, X.Feasible (realVec x) → w ⬝ᵥ x ≤ t := by
  have hb : ¬∃ x, X.Qualifies w b x := by
    rintro ⟨x,hx,hc⟩
    exact (hw.covers x hx).2.not_ge hc
  obtain ⟨hl,hu,he⟩ := bracket hq ha hb hw.length (le_refl k)
  rw [Nat.sub_self,pow_zero] at he
  exact ⟨hl,fun x hx ↦ by
    have hh := not_le.mp (show ¬(interval q a b k).2 ≤ w ⬝ᵥ x from fun h ↦ hu ⟨x,hx,h⟩)
    omega⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
