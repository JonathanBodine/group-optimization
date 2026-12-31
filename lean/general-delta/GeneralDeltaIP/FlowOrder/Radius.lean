import GeneralDeltaIP.FlowOrder.Trace

/-! # Backward cuts which consume prefixes of all short streams -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def tip (u : Finset ℕ) := if h : u.Nonempty then u.min' h else 0

theorem tip_mem {u : Finset ℕ} (h : u.Nonempty) : tip u ∈ u := by
  rw [tip,dite_eq_left h]; exact min'_mem ..

theorem tip_le {u : Finset ℕ} {j : ℕ} (h : j ∈ u) : tip u ≤ j := by
  rw [tip,dite_eq_left (show u.Nonempty from ⟨j,h⟩)]; exact min'_le _ _ h

def active (k : ℕ) (s : ℕ → Finset ℕ) := (range k).filter fun i ↦ (s i).Nonempty

theorem active_size : (active k s).card ≤ k :=
  (card_filter_le ..).trans_eq (card_range _)

structure Short (T : Trace d) (k : ℕ) (a : ℚ) (s : ℕ → Finset ℕ) : Prop where
  pos : 0 < a
  mass : (k:ℚ) * (4*a) < 1/16
  tiny : a ≤ 1/16
  span : ∀ i ∈ active k s, ∀ j ∈ s i, ∀ l ∈ s i, T.t j - T.t l ≤ a

theorem Short.radius (h : T.Short k a s) (u : Fin n) :
    ∃ r : ℚ, 1/8 ≤ r ∧ r ≤ 3/16 ∧
      (∀ i ∈ active k s, T.Initial (s i) (ball d false u r)) ∧
      ∀ i ∈ active k s, d.dist (T.x (tip (s i))) u ≤ r →
        d.dist (T.x (tip (s i))) u + 3*a ≤ r := by
  let I := active k s
  have family (i) (hi : i ∈ I) : ∃ e : Finset (ℕ × ℕ), T.span (s i) e ∧
      (∑ p ∈ e, (T.t p.2 - T.t p.1)) ≤ a := by
    have g := (mem_filter.mp hi).2
    obtain ⟨e,b,z⟩ := T.links _ g
    exact ⟨e,b,z.trans (h.span i hi _ (max'_mem ..) _ (min'_mem ..))⟩
  choose! e good cap using family
  let y := fun j ↦ d.dist (T.x j) u
  let L : ℕ ⊕ (ℕ × ℕ × ℕ) → ℚ := Sum.elim (fun i ↦ y (tip (s i))) (fun p ↦ y p.2.2)
  let H : ℕ ⊕ (ℕ × ℕ × ℕ) → ℚ := Sum.elim (fun i ↦ y (tip (s i)) + 3*a)
    (fun p ↦ y p.2.1)
  let W : ℕ ⊕ (ℕ × ℕ × ℕ) → ℚ := Sum.elim (fun _ ↦ 3*a) (fun p ↦ T.t p.2.2 - T.t p.2.1)
  let E := I.disjSum (I.biUnion fun i ↦ (e i).image (fun p ↦ (i,p)))
  have hw (j) (hj : j ∈ E) : 0 ≤ W j ∧ H j - L j ≤ W j := by
    rcases j with i|⟨i,x,z⟩
    · simp [W,H,L,h.pos.le]
    have g : (x,z) ∈ e i ∧ i ∈ I := by simpa [E,and_comm] using hj
    have le := (good i g.2).1 _ g.1
    exact ⟨sub_nonneg.mpr (T.mono le),by
      simp only [H,L,W,Sum.elim_inr,y]
      linarith [d.tri (T.x x) (T.x z) u,T.cost x z le]⟩
  have bound : ∑ j ∈ E, W j < 1/16 := by
    have sum : ∑ j ∈ E, W j ≤ (I.card : ℚ) * (4*a) := by
      unfold E
      rw [sum_disjSum, sum_biUnion (by
        intro i _ j _ ne
        simp only [Function.onFun,disjoint_left,mem_image]
        rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
        exact ne (congrArg Prod.fst he.symm))]
      rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun i hi ↦ ?_
      rw [sum_image (by exact fun _ _ _ _ eq ↦ congrArg Prod.snd eq)]
      simp only [W,Sum.elim_inl,Sum.elim_inr]
      linarith [cap i hi]
    have mono := mul_le_mul_of_nonneg_right
      (show (I.card:ℚ) ≤ k by exact_mod_cast active_size (s := s) (k := k))
      (show 0 ≤ 4*a by linarith [h.pos])
    linarith [h.mass]
  obtain ⟨r,lo,hi,few⟩ := average E L H W 0 hw (by linarith)
  have skip (j) (hj : j ∈ E) (le : L j ≤ r) : H j ≤ r := by
    by_contra! bad
    exact (Nat.not_lt_of_ge few) (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,le,bad⟩⟩)
  refine ⟨r,lo,hi,?_,fun i hi ↦ skip (.inl i) (by simpa [E] using hi)⟩
  intro i hi
  apply (good i hi).2
  intro p hp
  simpa [ball,H,L,y] using skip (.inr (i,p)) (by simp [E,I,hi,hp])
end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
