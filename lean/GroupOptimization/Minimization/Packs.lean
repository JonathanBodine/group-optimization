import GroupOptimization.Minimization.BasisBounds

/-!
# Padded mixtures of greedy vectors

The SchrijverSFM mathematical invariant is a finitely supported function on all orders. The
implemented state stores only n+1 slots. Candidate lists can be longer and may contain
duplicates. Their coincident orders are automatically combined in the abstract mixture.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open GroupOptimization.SchrijverSFM
open scoped Classical
open private mass_eval point_eval init_convex from GroupOptimization.Algorithms.SubmodularMin

/-- A finite array of orders paired with coefficients, including padding zeros. -/
structure Pack (n k : ℕ) where
  ord : Fin k → Order n
  wt : Fin k → ℚ

abbrev State (n : ℕ) := Pack n (n+1)

namespace Pack

variable {n k : ℕ}

noncomputable section

def mix (P : Pack n k) : Mixture n :=
  ∑ i, Finsupp.single (P.ord i) (P.wt i)

structure Valid (P : Pack n k) : Prop where
  nonneg : ∀ i, 0 ≤ P.wt i
  convex : ConvexWeights P.mix
  unique : ∀ i j, P.wt i ≠ 0 → P.wt j ≠ 0 → P.ord i = P.ord j → i = j

def start (n : ℕ) : State n :=
  ⟨fun _ ↦ Equiv.refl _, fun i ↦ if i = 0 then 1 else 0⟩

theorem start_mix (n : ℕ) : (start n).mix = Finsupp.single (Equiv.refl _) 1 := by
  unfold mix start
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp
  · intro i _ hi; simp [hi]

theorem start_valid (n : ℕ) : (start n).Valid := by
  constructor
  · intro i; simp [start]; split <;> simp
  · rw [start_mix]; exact init_convex _
  · intro i j hi hj _
    simp [start] at hi hj
    exact hi.trans hj.symm

theorem mix_apply (P : Pack n k) (o : Order n) :
    P.mix o = ∑ i, if P.ord i = o then P.wt i else 0 := by
  simp [mix, Finsupp.single_apply]

theorem mass (P : Pack n k) :
    ∑ o ∈ P.mix.support, P.mix o = ∑ i, P.wt i := by
  rw [← mass_eval]
  simp [mix]

theorem point_eq (P : Pack n k) (f : ValueFunction n) (u : Fin n) :
    point f P.mix u = ∑ i, P.wt i * greedy f (P.ord i) u := by
  rw [← point_eval]
  simp [mix]

theorem support {P : Pack n k} (hn : ∀ i, 0 ≤ P.wt i) (o : Order n) :
    o ∈ P.mix.support ↔ ∃ i, P.wt i ≠ 0 ∧ P.ord i = o := by
  rw [Finsupp.mem_support_iff, mix_apply]
  constructor
  · contrapose!
    intro h
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i he; exact by_contra fun hz ↦ h i hz he
    · rfl
  · rintro ⟨i, hi, he⟩
    apply ne_of_gt
    apply Finset.sum_pos' (fun j _ ↦ by split <;> simp [hn])
    exact ⟨i, Finset.mem_univ _, by simp [he, (hn i).lt_of_ne hi.symm]⟩

theorem Valid.at_index {P : Pack n k} (h : P.Valid) {i : Fin k} (hi : P.wt i ≠ 0) :
    P.mix (P.ord i) = P.wt i := by
  rw [mix_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  split
  · rename_i e
    exact by_contra fun hz ↦ hj (h.unique j i hz hi e)
  · rfl

theorem Valid.one_ge {P : Pack n k} (h : P.Valid) (i : Fin k) : P.wt i ≤ 1 := by
  have hs := Finset.single_le_sum (f := P.wt) (fun j _ ↦ h.nonneg j) (Finset.mem_univ i)
  rwa [← mass, h.convex.2] at hs

theorem Valid.arc {P : Pack n k} (h : P.Valid) (u v : Fin n) :
    Arc P.mix u v ↔ ∃ i, P.wt i ≠ 0 ∧ P.ord i u < P.ord i v := by
  constructor
  · rintro ⟨o, ho, hlt⟩
    obtain ⟨i, hi, rfl⟩ := (support h.nonneg _).mp ho
    exact ⟨i, hi, hlt⟩
  · rintro ⟨i, hi, hlt⟩
    exact ⟨P.ord i, (support h.nonneg _).mpr ⟨i, hi, rfl⟩, hlt⟩

/-- Construct a new state from a frame by keeping its r slots. Every dummy column
has weight zero, so its order can be the identity. -/
def extract (P : Pack n k) (b : Frame (n+1) k) : State n :=
  ⟨fun i ↦ (b.slot i).elim (Equiv.refl _) P.ord, b.coef⟩

def augmented (f : ValueFunction n) (o : Order n) : Fin (n+1) → ℚ :=
  Fin.cons 1 (greedy f o)

def columns (P : Pack n k) (f : ValueFunction n) : Matrix (Fin k) (Fin (n+1)) ℚ :=
  fun j ↦ augmented f (P.ord j)

def compress (P : Pack n k) (f : ValueFunction n) : State n :=
  P.extract (Frame.scan (P.columns f) P.wt k)

end

end Pack

end GroupOptimization.GroupSFM.Schrijver
