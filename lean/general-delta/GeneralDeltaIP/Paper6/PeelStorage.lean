import GeneralDeltaIP.Paper6.Heights

/-! # Machine storage bounds from the integer height estimates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP RationalTape

variable {m n b : ℕ} {A : Mat ℤ m n} {u : Vec ℤ n}

theorem fit_entry (z : ℤ) : z.natAbs ≤ 2^ratSize (z : ℚ) := by
  apply (Nat.lt_size_self _).le.trans
  apply Nat.pow_le_pow_right (by decide)
  simp only [ratSize,Rat.num_intCast]
  omega

theorem entry_width {z : ℤ} (h : z.natAbs ≤ 2^b) : ratSize (z : ℚ) ≤ b+3 := by
  have p : z.natAbs.size ≤ b+1 := Nat.size_le.mpr (h.trans_lt (by
    rw [pow_succ]; have : 0 < 2^b := by positivity
    omega))
  simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 from rfl]
  omega

theorem size_self (A : Mat ℤ m n) : Size (Value.integerMatrix A).width A := by
  intro i j
  apply (fit_entry _).trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Value.rats_entry (overQ A i) j).trans
    (Finset.le_sup (f := fun i ↦ (Value.rats (overQ A i)).width) (Finset.mem_univ i))

theorem fits_of_width (h : (Value.integerVector u).width ≤ b) : Fits b u := by
  intro i
  exact (fit_entry _).trans (Nat.pow_le_pow_right (by decide)
    ((Value.rats_entry (intVec ℚ u) i).trans h))

theorem width_of_fits (h : Fits b u) : (Value.integerVector u).width ≤ b+3 :=
  Value.rats_width (fun i ↦ entry_width (h i))

def State.view (x : State n) : Value := .pair (.integerVector x.u) (.rat x.d)

theorem State.self (x : State n) : x.fits x.view.width :=
  ⟨fits_of_width (le_max_left ..), (fit_entry _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))⟩

theorem State.width {x : State n} (h : x.fits b) : x.view.width ≤ b+3 :=
  max_le (width_of_fits h.1) (entry_width h.2)

open GroupSFM.Machine

theorem stores {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ} {b p : Ω → ℕ}
    {s : Ω → ℕ → Value} (N : Time E.N n) (K : Time E.N k)
    (hb : GroupSFM.Machine.Small E.N E.pre b)
    (hp : GroupSFM.Machine.Small E.N E.pre p)
    (w : Time E.N fun i ↦ (s i 0).words)
    (words : ∀ i j, (s i j).words = (s i 0).words)
    (fit : ∀ i j, (s i j).width ≤ b i + j * stepBits (n i) (p i) + 3) :
    Storage E k s (fun _ _ _ ↦ True) := by
  refine ⟨(w.pull Sigma.fst).mono fun i ↦ (words _ _).le,?_⟩
  have n' : GroupSFM.Machine.Small E.N E.pre n := N.restrict fun _ _ _ ↦ trivial
  have k' : GroupSFM.Machine.Small E.N E.pre k := K.restrict fun _ _ _ ↦ trivial
  have t : GroupSFM.Machine.Small E.N E.pre (fun i ↦ stepBits (n i) (p i)) :=
    ((n'.add hp).add (((n'.add (.const 1)).add hp).mul n')).add (.const 1)
  have d := (hb.add (k'.mul t)).add (.const 3)
  refine ((d.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦ ?_
  exact (fit _ _).trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.2.isLt.le) _) _)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
