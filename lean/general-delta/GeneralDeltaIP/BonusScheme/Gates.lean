import GeneralDeltaChallenges.BonusScheme
import GeneralDeltaIP.TestedClauses.Results

/-! # One auxiliary variable per bonus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine

variable {n m g d r : ℕ} (G : Scheme n m)

def conflict (x y : Literal (Fin (n+m))) :=
  ∃ i : Fin n, ∃ j : Fin m, x.1 = i.castAdd m ∧ y.1 = j.natAdd n ∧
    y.2 = true ∧ G.forbid j (i,x.2)

private theorem conflict_ne {x y : Literal (Fin (n+m))} (h : conflict G x y) :
    x.1 ≠ y.1 := by
  obtain ⟨i,j,hx,hy,_⟩ := h
  rw [hx,hy]
  intro h
  have h' := congrArg Fin.val h
  simp at h'
  omega

def clauses : System (Fin (n+m)) where
  allowed _ := True
  ban x y := conflict G x y ∨ conflict G y x
  symm := Or.symm
  diff := fun h => h.elim (conflict_ne G) fun h => (conflict_ne G h).symm

def project (S : Finset (Fin (n+m))) := univ.filter fun i : Fin n => i.castAdd m ∈ S

def head (b : Fin (n+m) → Bool) (i : Fin n) := b (i.castAdd m)

def make (b : Fin n → Bool) : Fin (n+m) → Bool :=
  Fin.addCases b (fun j => decide (paid G j b))

def gains : Fin (n+m) → ℤ := Fin.addCases (fun _ : Fin n => 0) G.reward

@[simp] theorem head_make (b : Fin n → Bool) : head (make G b) = b := by
  funext i
  simp [head,make]

theorem project_bits (b : Fin (n+m) → Bool) :
    project (Tested.bits b) = Tested.bits (head b) := by
  ext i
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp h).2).2⟩,
    fun h => mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩⟩

theorem fits (b : Fin (n+m) → Bool) :
    Fits (clauses G) b ↔ ∀ j : Fin m, b (j.natAdd n) = true → paid G j (head b) := by
  constructor
  · intro h j hj i hi
    exact h.2 (i.castAdd m) (j.natAdd n) (Or.inl ⟨i,j,rfl,rfl,hj,hi⟩)
  intro h
  have no (a b' : Fin (n+m)) : ¬ conflict G (a,b a) (b',b b') := by
    rintro ⟨i,j,e,v,hj,hi⟩
    change a = i.castAdd m at e
    change b' = j.natAdd n at v
    subst a b'
    exact h j hj i hi
  exact ⟨fun _ => trivial, fun a b' => not_or.mpr ⟨no a b',no b' a⟩⟩

theorem canonical (b : Fin n → Bool) :
    Fits (clauses G) (make G b) ∧ value (gains G) (make G b) = score G b := by
  constructor
  · rw [fits, head_make]
    simp [make]
  rw [value, Fin.sum_univ_add]
  simp [make,gains,score]

theorem upper (h : ∀ j, 0 ≤ G.reward j) {b : Fin (n+m) → Bool}
    (hf : Fits (clauses G) b) : value (gains G) b ≤ score G (head b) := by
  rw [value, Fin.sum_univ_add]
  simp [gains, score]
  apply sum_le_sum
  intro j _
  by_cases hj : b (j.natAdd n) = true
  · simp [hj, (fits G b).mp hf j hj]
  have hn := Bool.eq_false_iff.mpr hj
  by_cases h' : paid G j (head b) <;> simp [hn,h', h j]

end GroupOptimization.GeneralDeltaIP.Stable.Bonus
