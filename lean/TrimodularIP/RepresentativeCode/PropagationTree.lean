import TrimodularIP.RepresentativeCode.PropagationSolve

/-! # A spanning forest of the sign equations in Lemma 4.6

The algorithm starts all sources in parallel. We recover a single tree in
each component by keeping the column of its greatest source and tracing
the first nonzero entries back through actual input equations.
-/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.RepresentativeCode.Propagation

open Matrix Finset Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {M : Mat ℤ m n}

theorem arrives (M : Mat ℤ m n) (i : Fin n) :
    ∃ k, table M k i (origin M i) ≠ 0 :=
  ⟨n,Machine.pick_spec (found M i)⟩

def arrival (M : Mat ℤ m n) (i : Fin n) : ℕ := Nat.find (arrives M i)

theorem arrival_spec (M : Mat ℤ m n) (i : Fin n) :
    table M (arrival M i) i (origin M i) ≠ 0 ∧
      ∀ k < arrival M i, table M k i (origin M i) = 0 :=
  ⟨Nat.find_spec (arrives M i),fun _ hk ↦ not_ne_iff.mp (Nat.find_min (arrives M i) hk)⟩

/-- A new nonzero entry needs a nonzero term in each of the nested sums. -/
theorem incoming {i j : Fin n} {k : ℕ} (hz : table M k i j = 0)
    (hn : table M (k+1) i j ≠ 0) :
    ∃ b : Fin n, b ≠ i ∧ table M k b j ≠ 0 ∧
      ∃ r, M r i ≠ 0 ∧ M r b ≠ 0 := by
  have ht : (Mᵀ * (M * table M k)) i j ≠ 0 := by
    intro he
    exact hn (by simp [table,step,hz,he,clip])
  rw [Matrix.mul_apply] at ht
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨hi,hs⟩ := mul_ne_zero_iff.mp hr
  rw [Matrix.mul_apply] at hs
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨he,hb'⟩ := mul_ne_zero_iff.mp hb
  exact ⟨b,fun e ↦ hb' (e.symm ▸ hz),hb',r,hi,he⟩

/-- A parent edge transmits the signed value from the preceding round. -/
def Parent (M : Mat ℤ m n) (i b : Fin n) : Prop :=
  b ≠ i ∧ origin M b = origin M i ∧ arrival M b + 1 = arrival M i ∧
    ∃ r, M r i ≠ 0 ∧ M r b ≠ 0 ∧
      solution M i = -(M r i * M r b) * solution M b

theorem parent_exists (hex : ∃ σ, SignedSolution M σ) (ht : TwoTerms M)
    (i : Fin n) (hne : i ≠ origin M i) : ∃ b, Parent M i b := by
  have h := solve hex ht
  obtain ⟨hi,hz⟩ := arrival_spec M i
  cases e : arrival M i with
  | zero =>
    rw [e] at hi
    simp [table,hne] at hi
  | succ k =>
    rw [e] at hi
    obtain ⟨b,hbi,hb,r,hr,hs⟩ := incoming (hz k (by omega)) hi
    have ho := le_antisymm (origin_le h ht hr hs) (origin_le h ht hs hr)
    have hle : arrival M b ≤ k := Nat.find_min' (arrives M b) (ho.symm ▸ hb)
    have hb' := (arrival_spec M b).1
    rw [ho] at hb'
    have he : arrival M i ≤ arrival M b + 1 :=
      Nat.find_min' (arrives M i) (transmit h ht hr hs _ hb')
    refine ⟨b,hbi,ho,by omega,r,hr,hs,?_⟩
    obtain ⟨u,v,_,hu,hv,off⟩ := (ht r).resolve_left (fun z ↦ hr (z i))
    have ei : i = u ∨ i = v := or_iff_not_imp_left.mpr fun a ↦
      by_contra fun c ↦ hr (off i a c)
    have eb : b = u ∨ b = v := or_iff_not_imp_left.mpr fun a ↦
      by_contra fun c ↦ hs (off b a c)
    have him : IsSign (M r i) := ei.elim (fun a ↦ a.symm ▸ hu) (fun a ↦ a.symm ▸ hv)
    have eq := congrFun h.2 r
    rw [two_sum hbi.symm (fun l hl hl' ↦ off l (by grind) (by grind)),Pi.zero_apply] at eq
    rw [neg_mul, mul_assoc,eq_neg_of_add_eq_zero_right eq, mul_neg,neg_neg,
      ← mul_assoc,him.sq,one_mul]

/-- Every edge stays within a root class. Iteration of the parent map
reaches that root in exactly the first arrival time, and the root has
sign +1. Fixed points of the map represent roots, not input loops. -/
theorem spanningForest (hex : ∃ σ, SignedSolution M σ) (ht : TwoTerms M) :
    ∃ parent : Fin n → Fin n,
      (∀ i, (i = origin M i ∧ parent i = i) ∨ Parent M i (parent i)) ∧
      (∀ i, parent^[arrival M i] i = origin M i ∧ solution M (origin M i) = 1) ∧
      ∀ r i b, M r i ≠ 0 → M r b ≠ 0 → origin M i = origin M b := by
  have ex (i) : ∃ b, (i = origin M i ∧ b = i) ∨ Parent M i b := by
    by_cases he : i = origin M i
    · exact ⟨i,.inl ⟨he,rfl⟩⟩
    obtain ⟨b,hb⟩ := parent_exists hex ht i he
    exact ⟨b,.inr hb⟩
  choose parent hp using ex
  have h := solve hex ht
  refine ⟨parent,hp,?_,fun _ _ _ hi hb ↦
    le_antisymm (origin_le h ht hb hi) (origin_le h ht hi hb)⟩
  intro i
  suffices ∀ k, ∀ a, arrival M a = k →
      parent^[k] a = origin M a ∧ solution M (origin M a) = 1 from this _ i rfl
  intro k
  induction k with
  | zero =>
    intro a he
    have hn := (arrival_spec M a).1
    rw [he] at hn
    have ha : a = origin M a := by
      by_contra hh
      simp [table,hh] at hn
    refine ⟨ha,?_⟩
    rw [← ha,solution,← ha]
    exact diagonal M n a
  | succ k ih =>
    intro a he
    rcases hp a with ⟨ha,_⟩|⟨_,ho,hk,_⟩
    · have hz := (arrival_spec M a).2 0 (by omega)
      rw [← ha,diagonal] at hz
      contradiction
    rw [Function.iterate_succ_apply,← ho]
    exact ih (parent a) (by omega)

end GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
