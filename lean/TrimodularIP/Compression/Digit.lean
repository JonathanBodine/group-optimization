import TrimodularIP.Compression.Words

/-!
# Writing a small index in little-endian binary
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

theorem halfCode (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx ((n i).div2)) := by
  let R := fun i (j : Fin (n i+1)) ↦
    j.val + j.val ≤ n i ∧ n i < j.val + j.val + 2
  have hex (i) : ∃ j, R i j := ⟨⟨n i / 2,by omega⟩,by simp only [R]; omega⟩
  have h := (hn.add (.one E)).selectIndex (R := R) hex fun D l hi ↦
    ((hi.add hi).le (hn.pull l)).conj ((hn.pull l).lt ((hi.add hi).add (.const D 2)))
  refine h.congr fun i ↦ congrArg Value.idx ?_
  have a := pick_spec (hex i)
  simp only [R] at a
  rw [Nat.div2_val]
  omega

theorem lowCode (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .bit ((n i).bodd)) := by
  have h := halfCode hn
  refine ((h.add h).lt hn).congr fun i ↦ congrArg Value.bit ?_
  have hh := Nat.bodd_add_div2 (n i)
  cases h : (n i).bodd <;> simp [h] at hh ⊢ <;> omega

theorem next_digit {m : ℕ} (hm : m ≠ 0) :
    m.bits = m.bodd :: m.div2.bits := by
  have h := Nat.bodd_add_div2 m
  have k : m.div2 = 0 → m.bodd = true := by
    intro hz
    cases hc : m.bodd
    · simp [hc,hz] at h; omega
    rfl
  refine Eq.trans ?_ (Nat.bits_append_bit _ _ k)
  congr 1
  cases hc : m.bodd <;> simp [hc,Nat.bit] at h ⊢ <;> omega

def digitStep (s : ℕ × Word) : ℕ × Word :=
  if s.1 = 0 then s else (s.1.div2,s.2 ++ [s.1.bodd])

def digitState (m : ℕ) : ℕ → ℕ × Word
  | 0 => (m,[])
  | t+1 => digitStep (digitState m t)

theorem digits (m t : ℕ) :
    (digitState m t).2 ++ (digitState m t).1.bits = m.bits ∧
      (digitState m t).1 ≤ m-t := by
  induction t with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ t ih =>
    rw [digitState,digitStep]
    split
    next h => exact ⟨ih.1,by omega⟩
    next h =>
      simp only [List.append_assoc,List.singleton_append]
      rw [← next_digit h]
      exact ⟨ih.1,by rw [Nat.div2_val]; omega⟩

theorem digit_done (m : ℕ) : (digitState m m).2 = m.bits := by
  have h := digits m m
  have hz : (digitState m m).1 = 0 := by omega
  simpa only [hz,show Nat.bits 0 = [] from rfl,List.append_nil] using h.1

end GroupOptimization.TrimodularIP.PriceReduction
