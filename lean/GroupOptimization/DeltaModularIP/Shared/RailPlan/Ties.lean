import GroupOptimization.DeltaModularIP.Shared.RailPlan.Two

/-! # Tying a sequence of marks by consecutive differences -/

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Relations Records

private theorem consecutive (D L : Bits Arm) (a b : Arm) (p q : Fin 4)
    (pq : p.val+1 = q.val) (same : L a = L b) (da : D a = 1) (db : D b = 1 + L a)
    (x : Bits (Spot Unit)) :
    signal (fun _ ↦ D) (fun _ ↦ L) x (p,a) = signal (fun _ ↦ D) (fun _ ↦ L) x (q,b) ↔
    x (p,()) = x (q,()) := by
  have cancel : ∀ t : ZMod 2, t+t = 0 := by decide
  have step (i : Spot Unit) :
      entry (fun _ ↦ D) (fun _ ↦ L) i (p,a) + entry (fun _ ↦ D) (fun _ ↦ L) i (q,b) =
      (if i = (p,()) then 1 else 0) + (if i = (q,()) then 1 else 0) := by
    rcases i with ⟨i,⟨⟩⟩
    have lt : p < q := by omega
    rcases lt_trichotomy i p with left | rfl | right
    · simp [entry,left,left.trans lt,left.ne,(left.trans lt).ne]
    · simp [entry,lt,lt.ne,da]
    rcases eq_or_ne i q with rfl | ne
    · simp [entry,right.not_gt,right.ne',db,show ∀ t : ZMod 2, t+(1+t) = 1 by decide]
    have after : q < i := by omega
    simp [entry,right.not_gt,right.ne',after.not_gt,ne,same,cancel]
  have eqZero : ∀ a b : ZMod 2, a = b ↔ a+b = 0 := by decide
  rw [eqZero,eqZero (x (p,())),signal,signal,← sum_add_distrib]
  simp_rw [← mul_add,step,mul_add]
  rw [sum_add_distrib]
  simp

theorem ties :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair CyclicTest SquareTest Rails in
    ∀ {k : ℕ} (bound : k ≤ 2) (D L : Bits Arm), (∀ a, derivativeAt L a = 0) →
      ∀ (f : Fin k → Fin 3) (u v : Fin k → Bool) (target : Fin 3 → Spot Arm),
      selects D L k f u v → (∀ i, word D L k (target i) = bits i) →
        Solves (fun _ ↦ D) (fun _ ↦ L) (chain k bound f u v target) stripe := by
  intro k bound D L diff f u v target sel out
  let c := chain k bound f u v target
  have stable (i : Fin k) : L (f i,u i) = L (f i,v i) := by
    have eq : L (f i,false) = L (f i,true) :=
      (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ (diff (f i))
    cases u i <;> cases v i <;> first | rfl | exact eq | exact eq.symm
  have rule (x : Bits (Spot Unit)) (i : Fin k) :
      signal (fun _ ↦ D) (fun _ ↦ L) x (c.start i) =
        signal (fun _ ↦ D) (fun _ ↦ L) x (c.stop i) ↔
      x (⟨i.val,by omega⟩,()) = x (⟨i.val+1,by omega⟩,()) :=
    consecutive D L _ _ _ _ rfl (stable i) (sel i).1 (sel i).2 x
  change Solves _ _ c _
  constructor
  · exact fun i _ ↦ stable i
  · funext i
    simp [c,chain]
  · intro z
    constructor
    · exact fun i h ↦ ite_eq_right h
    intro i
    apply (rule _ i).mpr
    simp [c,chain,i.isLt.le,i.isLt]
  · intro z
    funext ⟨⟩
    simp [c,chain]
  · intro x fit
    have const (i : Fin 4) (hi : i.val ≤ k) : x (0,()) = x (i,()) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have lt : i.val < k := hi
        exact (ih lt.le).trans ((rule _ ⟨i.val,lt⟩).mp (fit.2 _))
    funext ⟨i,⟨⟩⟩
    by_cases hi : i.val ≤ k
    · exact (ite_eq_left hi).trans (const i hi)
    · exact (ite_eq_right hi).trans (fit.1 (i,()) hi).symm
  · intro z a
    have eq : signal (fun _ ↦ D) (fun _ ↦ L) (c.encode z) (c.target a) =
        z () * word D L k (target a) := by
      unfold word signal
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i _
      simp only [c,chain,← mul_assoc]
      split <;> simp
    rw [eq,out]
    fin_cases a <;> simp [stripe,bits]

end GroupOptimization.DeltaModularIP.Shared.RailPlan

/-! # Both local constructions on a group of four -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem top :
    open Relations Block PairRepair CyclicTest SquareTest Records Rails in
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)), Equivalence T →
      ∃ k, upperPlan T L k := topOf one two three

theorem target :
    open Relations Block PairRepair CyclicTest SquareTest Records Rails in
    ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3} (_q : Setting T a k) (D L : Bits Arm)
      (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
      (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) →
      ∃ t : Fin 3 → Spot Arm, StrictMono (see g ∘ t) ∧ (∀ i, axis T (t i).2.1 a) ∧
        ∀ i, word D L k (t i) = bits i := targetOf alternate

theorem equal :
    open Relations Block PairRepair CyclicTest SquareTest Records Rails in
    ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3}, Equivalence T →
      (∀ b x, T (b,x) (b,false)) → Setting T a k →
      ∀ (D L : Bits Arm) (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
      (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) → lowerPlan T a D L g k := equalOf target ties

theorem bottom :
    open Relations Block PairRepair CyclicTest SquareTest Records Rails in
    ∀ (T : Arm → Arm → Prop) (D H L : Bits Arm), Equivalence T →
      (∀ b x, T (b,x) (b,false)) → (∀ b, derivativeAt D b ≠ derivativeAt H b) →
      ∃ a k, ∀ (rev : Bool) {n : ℕ} (g : Fin 4 → Fin 3 → Gap n),
        let d := D - (if rev then L else H)
        Positions g d (L - H) → lowerPlan T a d (L - H) g k := bottomOf settingExists equal unequal

end GroupOptimization.DeltaModularIP.Shared.RailPlan

end
