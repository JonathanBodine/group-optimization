import GeneralDeltaChallenges.Paper2BareissCost

/-! # Array cost rules, input bounds and the pivot scan -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Finset Matrix

variable {α β : Type} {p q w u t s : ℕ}

def Fits (M : Grid p q) (w : ℕ) : Prop := ∀ i j, (M i j).natAbs ≤ w

theorem fits_height (M : Grid p q) : Fits M (height M) := by
  intro i j
  exact (le_sup (f := fun k ↦ (M i k).natAbs) (mem_univ j)).trans
    (le_sup (f := fun a ↦ univ.sup fun b ↦ (M a b).natAbs) (mem_univ i))

theorem Fits.mono {M : Grid p q} (h : Fits M w) (hw : w ≤ u) : Fits M u :=
  fun i j ↦ (h i j).trans hw

theorem height_transpose (M : Grid p q) : height Mᵀ = height M := by
  exact le_antisymm (Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ fits_height M j i)
    (Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ fits_height Mᵀ j i)

theorem height_size (M : Grid p q) : (height M).size ≤ length M := by
  simp only [Nat.size_le, height, length]
  apply lt_of_le_of_lt (b := 2^(p.size + q.size + ∑ i, ∑ j, (1 + (M i j).natAbs.size)) - 1)
  · refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ Nat.le_sub_one_of_lt (Nat.size_le.mp ?_)
    refine le_trans (b := ∑ k, (1 + (M i k).natAbs.size)) ?_ ?_
    · exact (Nat.le_add_left _ 1).trans (single_le_sum (f := fun k ↦ 1 + (M i k).natAbs.size)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
    · exact (single_le_sum (f := fun a ↦ ∑ k, (1 + (M a k).natAbs.size))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  exact Nat.sub_lt (by positivity) (by decide)

theorem area_le_length (M : Grid p q) : p*q ≤ length M := by
  calc
    _ = ∑ _i : Fin p, ∑ _j : Fin q, 1 := by simp
    _ ≤ ∑ i, ∑ j, (1 + (M i j).natAbs.size) :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ Nat.le_add_right _ _
    _ ≤ _ := Nat.le_add_left _ _

theorem size_mul (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_le (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)

namespace Run

structure Within (a : Run α) (t w : ℕ) : Prop where
  ops : a.ops ≤ t
  words : a.words ≤ t
  peak : a.peak ≤ w
  valid : a.valid

theorem Within.mono {a : Run α} (h : a.Within t w) (ht : t ≤ s) (hw : w ≤ u) :
    a.Within s u := ⟨h.ops.trans ht,h.words.trans ht,h.peak.trans hw,h.valid⟩

theorem Within.time {a : Run α} (h : a.Within t w) (ht : t ≤ s) : a.Within s w :=
  h.mono ht le_rfl

theorem Within.space {a : Run α} (h : a.Within t w) (hw : w ≤ u) : a.Within t u :=
  h.mono le_rfl hw

theorem Within.seq {a : Run α} {b : Run β} (ha : a.Within t w) (hb : b.Within s w) :
    (a.seq b).Within (t+s) w :=
  ⟨Nat.add_le_add ha.ops hb.ops,Nat.add_le_add ha.words hb.words,max_le ha.peak hb.peak,
    ha.valid,hb.valid⟩

theorem control_cost (t : ℕ) (x : α) : (control t x).Within t w :=
  ⟨Nat.zero_le _,le_rfl,Nat.zero_le _,trivial⟩

theorem load_cost {x : ℤ} (hx : x.natAbs ≤ w) : (load x).Within 3 w :=
  ⟨show 0 ≤ 3 by decide,le_rfl,hx,trivial⟩

theorem sub_cost {x y : ℤ} (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w)
    (hz : (x-y).natAbs ≤ w) : (sub x y).Within 8 w :=
  ⟨show 1 ≤ 8 by decide,le_rfl,max_le (max_le hx hy) hz,trivial⟩

theorem mul_cost {x y : ℤ} (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w)
    (hz : (x*y).natAbs ≤ w) : (mul x y).Within 8 w :=
  ⟨show 1 ≤ 8 by decide,le_rfl,max_le (max_le hx hy) hz,trivial⟩

theorem exact_cost {x y : ℤ} (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w)
    (hne : y ≠ 0) (hd : y ∣ x) : (exactQuo x y).Within 8 w :=
  ⟨show 1 ≤ 8 by decide,le_rfl,max_le (max_le hx hy) ((Int.natAbs_ediv_le_natAbs x y).trans hx),hne,hd⟩

theorem lt_cost {x y : ℤ} (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w) :
    (lt x y).Within 8 w := ⟨show 1 ≤ 8 by decide,le_rfl,max_le hx hy,trivial⟩

theorem ne_cost {x y : ℤ} (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w) :
    (ne x y).Within 16 w := ⟨show 2 ≤ 16 by decide,le_rfl,max_le hx hy,trivial⟩

theorem tab_cost {f : Fin p → Run α} (hf : ∀ i, (f i).Within t w) :
    (tab f).Within (2 + p*(t+4)) w := by
  refine ⟨?_,?_,Finset.sup_le (s := univ) (fun i _ ↦ (hf i).peak), fun i ↦ (hf i).valid⟩
  · apply le_trans (b := ∑ _ : Fin p, (t+4))
    · exact sum_le_sum (s := univ) fun i _ ↦ (hf i).ops.trans (Nat.le_add_right _ 4)
    simp
  · apply Nat.add_le_add_left
    simpa using sum_le_sum (s := univ) (f := fun i ↦ (f i).words+4) (g := fun _ ↦ t+4)
      (fun i _ ↦ Nat.add_le_add_right (hf i).words 4)

theorem dense_cost {f : Fin p → Fin q → Run ℤ} (hq : 1 ≤ q)
    (hf : ∀ i j, (f i j).Within t w) :
    (dense f).Within (2 + p*q*(t+10)) w := by
  have h := tab_cost (f := fun i ↦ tab (f i)) (fun i ↦ tab_cost (hf i))
  have le : 2 + p*(2+q*(t+4)+4) ≤ 2 + p*q*(t+10) := by
    rw [Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p (by nlinarith)) _
  exact ⟨h.ops.trans le,h.words.trans le,h.peak,h.valid⟩

@[simp] theorem dense_val (f : Fin p → Fin q → Run ℤ) (i j) :
    (dense f).val i j = (f i j).val := rfl

end Run

@[simp] theorem zero_val (M : Grid p q) (hp hq) : (zeroOf M hp hq).val = 0 :=
  sub_self _

theorem zero_cost {M : Grid p q} (hp hq) (h : Fits M w) :
    (zeroOf M hp hq).Within 8 w :=
  Run.sub_cost (h _ _) (h _ _) (by simp)

theorem unit_val {x : ℤ} (hx : x ≠ 0) : (unitOf x).val = 1 := Int.ediv_self hx

theorem unit_cost {x : ℤ} (h : x.natAbs ≤ w) (hx : x ≠ 0) :
    (unitOf x).Within 8 w := Run.exact_cost h h hx (dvd_refl _)

theorem identity_val (n : ℕ) : (identity n 0 1).val = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem identity_cost (hp : 1 ≤ p) (hw : 1 ≤ w) :
    (identity p 0 1).Within (2+p*p*15) w := by
  apply Run.dense_cost hp
  intro i j
  exact (Run.control_cost 2 ()).seq (Run.load_cost (by split <;> simp [hw]))

def Found (M : Grid p q) (R : Finset (Fin p)) (a : Fin p × Fin q) :=
  a.1 ∉ R ∧ M a.1 a.2 ≠ 0

private theorem scan_spec (M : Grid p q) (R : Finset (Fin p)) (l : List (Fin p × Fin q)) :
    match (scan M 0 R l).val with
    | some a => Found M R a
    | none => ∀ a ∈ l, ¬ Found M R a := by
  induction l with
  | nil => simp [scan,Run.control]
  | cons a l ih =>
    rcases a with ⟨i,j⟩
    simp only [scan,Run.seq,Run.ne,decide_eq_true_eq]
    by_cases hn : i ∉ R ∧ M i j ≠ 0
    · rw [ite_eq_left hn]; exact hn
    · rw [ite_eq_right hn]
      cases h : (scan M 0 R l).val with
      | some a => rw [h] at ih; exact ih
      | none =>
        rw [h] at ih
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hn
        · exact ih a ha

theorem search_some {M : Grid p q} {R : Finset (Fin p)} {a}
    (h : (search M 0 R).val = some a) : Found M R a := by
  have e := scan_spec M R ((List.finRange p).product (List.finRange q))
  unfold search at h
  rw [h] at e
  exact e

theorem search_none {M : Grid p q} {R : Finset (Fin p)} (h : (search M 0 R).val = none) :
    ∀ i j, i ∉ R → M i j = 0 := by
  have e := scan_spec M R ((List.finRange p).product (List.finRange q))
  unfold search at h
  rw [h] at e
  intro i j hi
  by_contra hn
  exact e (i,j) (by simp) ⟨hi,hn⟩

private theorem scan_cost {M : Grid p q} (h : Fits M w) (R : Finset (Fin p))
    (l : List (Fin p × Fin q)) : (scan M 0 R l).Within (32*l.length+4) w := by
  induction l with
  | nil => exact Run.control_cost 4 none
  | cons a l ih =>
    rcases a with ⟨i,j⟩
    rw [scan]
    have b := (Run.control_cost 16 () (w := w))
    have c := Run.ne_cost (h i j) (y := 0) (by simp)
    split
    · exact (b.seq (c.seq (Run.control_cost _ _))).time (by simp)
    · exact (b.seq (c.seq ih)).time (by simp; omega)

theorem search_cost {M : Grid p q} (h : Fits M w) (R : Finset (Fin p)) :
    (search M 0 R).Within (32*(p*q)+4) w := by
  have eq : ((List.finRange p).product (List.finRange q)).length = p*q :=
    (List.length_product _ _).trans (by simp)
  simpa [search,eq] using scan_cost h R ((List.finRange p).product (List.finRange q))

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
