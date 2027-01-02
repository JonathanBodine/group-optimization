import TrimodularIP.RecoveryCode.Transition

/-! # Correctness and storage on reachable adaptive states -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

namespace Driver

variable (D : Driver) (J : Search)

/-- A failed test both doubles the next trial and witnesses that the
previous value was below each sufficient threshold. -/
theorem trace_spec {R : ℕ} (hr : WeightBoundAt R) (hR : 2 ≤ R) (i : ℕ) :
    let s := D.history J i
    (s.halted = true → J.X.reply J.w s.data) ∧
    (s.halted = false → i + 2 ≤ s.trial.val ∧ s.trial.val ≤ R+R ∧
      (i ≠ 0 → i ≤ J.m)) := by
  induction i with
  | zero =>
    exact ⟨fun e ↦ by contradiction,fun _ ↦ ⟨le_rfl,hR.trans (Nat.le_add_right ..),
      fun h ↦ (h rfl).elim⟩⟩
  | succ i ih =>
    let s := D.history J i
    have h := D.correct (J,s.trial)
    change (s.halted = true → _) ∧ (s.halted = false → _) at ih
    rw [history]
    change ( (D.step J s).halted = true → _) ∧ ((D.step J s).halted = false → _)
    by_cases hs : s.halted = true
    · rw [step,ite_eq_left hs]
      exact ⟨ih.1,fun h' ↦ by simp [hs] at h'⟩
    rw [step,ite_eq_right hs,active]
    split
    · rename_i ht
      exact ⟨fun _ ↦ h.sound ht,fun e ↦ by contradiction⟩
    rename_i ht
    have h₁ : ¬ R ≤ s.trial.val := fun ge ↦ ht (h.final R hr (.inl ge))
    have h₂ : ¬ J.m ≤ s.trial.val := fun ge ↦ ht (h.final R hr (.inr (by simpa using ge)))
    have hi : i + 2 ≤ s.trial.val := (ih.2 (Bool.eq_false_iff.mpr hs)).1
    exact ⟨fun e ↦ by contradiction,fun _ ↦ by dsimp only; omega⟩

/-- Every active iteration of the machine has the manuscript's exact
trial parameter and lies in the claimed range for every valid bound. -/
theorem live_bound {R : ℕ} (hr : WeightBoundAt R) (hR : 2 ≤ R) {i : ℕ}
    (hs : (D.history J i).halted = false) :
    (D.history J i).trial.val = 2^(i+1) ∧ i+1 ≤ Nat.clog 2 R ∧ 2^(i+1) < 2*R := by
  induction i with
  | zero =>
    exact ⟨rfl,Nat.clog_pos (by decide) hR,by change 2 < 2*R; omega⟩
  | succ i ih =>
    rw [history,step] at hs ⊢
    split at hs
    · rename_i h
      simp [h] at hs
    rename_i h
    rw [ite_eq_right h, active]
    rw [active] at hs
    split at hs
    · contradiction
    rename_i bad
    rw [ite_eq_right bad]
    have he := (ih (Bool.eq_false_iff.mpr h)).1
    have ht : 2^(i+1) < R := by
      apply lt_of_not_ge
      intro ge
      exact bad ((D.correct _).final R hr (.inl (ge.trans he.ge)))
    have hb : i+1 < Nat.clog 2 R := by
      by_contra! ge
      exact ht.not_ge ((Nat.le_pow_clog (show 1 < 2 by decide) R).trans
        (Nat.pow_le_pow_right (by decide) ge))
    dsimp only
    rw [pow_succ _ (i+1),he]
    omega

def rounds (J : Search) := J.m + 1

theorem terminal (mass : WeightOfChargedCircuits) :
    let s := D.history J (rounds J)
    s.halted = true ∧ J.X.reply J.w s.data := by
  obtain ⟨R,hR,hr⟩ := mass
  have h := D.trace_spec J hr hR (rounds J)
  have yes : (D.history J (rounds J)).halted = true := by
    by_contra hn
    have hc := (h.2 (Bool.eq_false_iff.mpr hn)).2.2 (Nat.succ_ne_zero _)
    unfold rounds at hc
    omega
  exact ⟨yes,h.1 yes⟩

def allowance (R : ℕ) (J : Search) := R+R + (J.m+1)^(2340*(R+R)) + 5

theorem live_size {s : Phase} {R : ℕ} (hs : s.halted = false) (ht : s.trial.val ≤ R+R) :
    size (s.pack J.m) ≤ allowance R J := by
  have h := Nat.pow_le_pow_right (show 0 < J.m+1 by omega) (Nat.mul_le_mul_left 2340 ht)
  simp only [Phase.pack,hs,Bool.false_eq_true,ite_false,size,token,quota,
    Value.words,Value.width,max_self,allowance]
  omega

theorem store (mass : WeightOfChargedCircuits) :
    Time (fun i : Steps rounds ↦ size i.1.input)
      (fun i ↦ size ((D.history i.1 i.2.val).pack i.1.m)) := by
  obtain ⟨R,hR,hr⟩ := mass
  have arg : Binary Search.input Search.input := Act.arg _ rfl
  have hm : Time (fun K : Search ↦ size K.input) Search.m := indexBound arg.snd.fst.fst.len
  have hA : Time (fun K : Search ↦ size K.input) (allowance R) :=
    ((Small.const (R+R)).add ((hm.add (.const 1)).pow (2340*(R+R)))).add (.const 5)
  obtain ⟨d,hd⟩ := D.transition.sized
  have h (K : Search) (i : ℕ) : size ((D.history K i).pack K.m) ≤
      allowance R K + (size K.input + allowance R K + 1 + 2)^d := by
    induction i with
    | zero =>
      exact (live_size K (s := initial) rfl (show 2 ≤ R+R by omega)).trans (Nat.le_add_right ..)
    | succ i ih =>
      let s := D.history K i
      rw [history]
      by_cases hs : s.halted = true
      · rw [show D.step K (D.history K i) = s from ite_eq_left hs]
        exact ih
      have h₀ := Bool.eq_false_iff.mpr hs
      have hu := live_size K h₀ ((D.trace_spec K hr hR i).2 h₀).2.1
      have ha : size (args (K,s)) ≤ size K.input + allowance R K + 1 :=
        (size_pair K.input (s.pack K.m)).trans
          (Nat.add_le_add_right (Nat.add_le_add_left hu _) _)
      refine (hd (K,s) 0 trivial).trans (le_trans ?_ (Nat.le_add_left ..))
      exact Nat.pow_le_pow_left (Nat.add_le_add_right (by simpa only [Nat.add_zero] using ha) 2) _
  exact ((hA.add ((((Small.base.add hA).add (.const 1)).add (.const 2)).pow d)).pull
    Sigma.fst).mono fun i ↦ h i.1 i.2.val

end Driver

end GroupOptimization.TrimodularIP.UnitBox.Recovery
