-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.Logic

/-!
# Array operations in the word RAM model

This file implements fundamental array routines in the word RAM language and proves their
total-correctness and step-count specifications using the quantitative Hoare logic of
`GraphMinor.Compute.Logic`:

* `GraphMinor.Compute.fillArr` and `GraphMinor.Compute.allocFillArr`: fill an array of length `n`
  with a value `v` in `O(n)` steps.
* `GraphMinor.Compute.copyArr`: allocate and copy an array of length `n` in `O(n)` steps.
* `GraphMinor.Compute.swapArr`: swap two elements `a[i]` and `a[j]` of an array in `O(1)` steps.
* `GraphMinor.Compute.linearSearch`: find the first index `i < n` with `a[i] = v` (or `n` if none
  exists) in `O(n)` steps.
-/

@[expose] public section

namespace GraphMinor.Compute

/-- Fill the first `len` entries of array `a` with `val` using loop counter register `r_i`. -/
def fillArr (a : Arr) (len val : Expr) (r_i : Reg) : Cmd :=
  .seq (.assign r_i (.const 0)) (forUp r_i len (.write a (.reg r_i) val))

/-- Helper lemma: updating index `i` of a list whose first `i` elements are `v` yields a list whose
first `i + 1` elements are `v`. -/
private theorem getElem_set_fill {l : List ℕ} {i v : ℕ}
    (hprev : ∀ j < i, (hj : j < l.length) → l[j] = v) :
    ∀ j < i + 1, (hj : j < (l.set i v).length) → (l.set i v)[j] = v := by
  intro j hj hjlen
  by_cases hji : j = i
  · subst hji
    exact List.getElem_set_self hjlen
  · rw [List.getElem_set_ne (by omega)]
    rw [List.length_set] at hjlen
    exact hprev j (by omega) hjlen

/-- Specification for `fillArr a (.len a) (.const v) r_i`: fills all `n` entries of array `a` with
constant `v` in `12 * n + 5` steps. -/
theorem Triple.fillArr_const {w : ℕ} (a : Arr) (v : ℕ) (r_i : Reg) (l₀ : List ℕ)
    (hw : 1 < 2 ^ w) (hn : l₀.length < 2 ^ w) (hv : v < 2 ^ w) :
    ⦃fun s => s.arrs a = l₀⦄[w]
      fillArr a (.len a) (.const v) r_i
    ⦃fun s' => s'.arrs a = List.replicate l₀.length v ∧
      (∀ r ≠ r_i, s'.regs r = s'.regs r)⦄ ≤
      fun _ => 12 * l₀.length + 5 := by
  let I (i : ℕ) (s : State) : Prop :=
    s.regs r_i = i ∧
    (s.arrs a).length = l₀.length ∧
    (∀ j < i, (hj : j < (s.arrs a).length) → (s.arrs a)[j] = v)
  have hinit : ⦃fun s => s.arrs a = l₀⦄[w]
      .assign r_i (.const 0)
    ⦃I 0⦄ ≤ fun _ => 2 := by
    apply Triple.assign
    intro s hs
    refine ⟨0, by simp [checkWord, show 0 < 2 ^ w by omega], ?_, by simp⟩
    refine ⟨by simp, by simp [hs], fun j hj _ => by omega⟩
  have hbody : ∀ i < l₀.length,
      ⦃I i⦄[w] .write a (.reg r_i) (.const v)
      ⦃fun s' => I (i + 1) (s'.setReg r_i (i + 1)) ∧ s'.regs r_i = i⦄ ≤ fun _ => 3 := by
    intro i hi
    apply Triple.write
    intro s ⟨hreg, hlen, hprev⟩
    have hi_w : i < 2 ^ w := by omega
    refine ⟨i, v, by simp [checkWord, hreg, hi_w], by simp [checkWord, hv], by omega, ?_, by simp⟩
    refine ⟨⟨by simp, by simp [hlen], ?_⟩, by simp [hreg]⟩
    intro j hj hjlen
    simp only [State.setReg_arrs, State.writeArr_arrs_self] at hjlen ⊢
    exact getElem_set_fill hprev j hj hjlen
  have hloop : ⦃I 0⦄[w] forUp r_i (.len a) (.write a (.reg r_i) (.const v)) ⦃I l₀.length⦄ ≤
      fun _ => 3 + l₀.length * 10 := by
    refine (Triple.forUp_const I l₀.length 3 hw hn ?_ hbody).mono_cost fun _ _ => by simp
    intro i _ s ⟨hreg, hlen, _⟩
    exact ⟨hreg, by simp [checkWord, hlen, hn]⟩
  refine (hinit.seq_const₂ hloop).conseq (fun _ h => h) ?_ (fun _ _ => by omega)
  intro s' ⟨_, hlen, hall⟩
  refine ⟨List.ext_getElem (by simp [hlen]) fun j hj₁ _ => ?_, fun _ _ => rfl⟩
  rw [List.getElem_replicate]
  exact hall j (by omega) hj₁

/-- Copy array `src` into `dst` (allocating `dst` to the length of `src`) using loop counter `r_i`. -/
def copyArr (src dst : Arr) (r_i : Reg) : Cmd :=
  .seq (.alloc dst (.len src))
    (.seq (.assign r_i (.const 0))
      (forUp r_i (.len src) (.write dst (.reg r_i) (.read src (.reg r_i)))))

/-- Specification for `copyArr`: copies `src` of length `n` into `dst ≠ src` in `12 * n + 6` steps. -/
theorem Triple.copyArr_spec {w : ℕ} (src dst : Arr) (r_i : Reg) (l₀ : List ℕ)
    (hne : dst ≠ src) (hw : 1 < 2 ^ w) (hn : l₀.length < 2 ^ w)
    (hwords : ∀ x ∈ l₀, x < 2 ^ w) :
    ⦃fun s => s.arrs src = l₀⦄[w]
      copyArr src dst r_i
    ⦃fun s' => s'.arrs dst = l₀ ∧ s'.arrs src = l₀⦄ ≤
      fun _ => 12 * l₀.length + 6 := by
  let I (i : ℕ) (s : State) : Prop :=
    s.regs r_i = i ∧
    s.arrs src = l₀ ∧
    (s.arrs dst).length = l₀.length ∧
    (∀ j < i, (hj : j < (s.arrs dst).length) → (hj' : j < l₀.length) → (s.arrs dst)[j] = l₀[j])
  have halloc : ⦃fun s => s.arrs src = l₀⦄[w]
      .alloc dst (.len src)
    ⦃fun s => s.arrs src = l₀ ∧ (s.arrs dst).length = l₀.length⦄ ≤ fun _ => 1 + l₀.length := by
    apply Triple.alloc
    intro s hs
    refine ⟨l₀.length, by simp [checkWord, hs, hn], ?_, le_rfl⟩
    exact ⟨by simp [hs, hne.symm], by simp⟩
  have hinit : ⦃fun s => s.arrs src = l₀ ∧ (s.arrs dst).length = l₀.length⦄[w]
      .assign r_i (.const 0)
    ⦃I 0⦄ ≤ fun _ => 2 := by
    apply Triple.assign
    intro s ⟨hsrc, hdst⟩
    refine ⟨0, by simp [checkWord, show 0 < 2 ^ w by omega], ?_, by simp⟩
    exact ⟨by simp, hsrc, hdst, fun j hj _ _ => by omega⟩
  have hbody : ∀ i < l₀.length,
      ⦃I i⦄[w] .write dst (.reg r_i) (.read src (.reg r_i))
      ⦃fun s' => I (i + 1) (s'.setReg r_i (i + 1)) ∧ s'.regs r_i = i⦄ ≤ fun _ => 4 := by
    intro i hi
    apply Triple.write
    intro s ⟨hreg, hsrc, hdst, hprev⟩
    have hi_w : i < 2 ^ w := by omega
    have hval_w : l₀[i] < 2 ^ w := hwords l₀[i] (List.getElem_mem hi)
    have hread : (Expr.read src (.reg r_i)).eval w s = some l₀[i] := by
      simp [Expr.eval, checkWord, hreg, hi_w, hsrc, hi, hval_w]
    refine ⟨i, l₀[i], by simp [checkWord, hreg, hi_w], hread, by omega, ?_, by simp⟩
    refine ⟨⟨by simp, by simp [hsrc, hne.symm], by simp [hdst], ?_⟩, by simp [hreg]⟩
    intro j hj hj₁ hj₂
    simp only [State.setReg_arrs, State.writeArr_arrs_self] at hj₁ ⊢
    by_cases hji : j = i
    · subst hji
      exact List.getElem_set_self hj₁
    · rw [List.getElem_set_ne (by omega)]
      exact hprev j (by omega) (by rw [List.length_set] at hj₁; exact hj₁) hj₂
  have hloop : ⦃I 0⦄[w]
      forUp r_i (.len src) (.write dst (.reg r_i) (.read src (.reg r_i)))
    ⦃I l₀.length⦄ ≤ fun _ => 3 + l₀.length * 11 := by
    refine (Triple.forUp_const I l₀.length 4 hw hn ?_ hbody).mono_cost fun _ _ => by simp
    intro i _ s ⟨hreg, hsrc, _, _⟩
    exact ⟨hreg, by simp [checkWord, hsrc, hn]⟩
  refine (halloc.seq_const₂ (hinit.seq_const₂ hloop)).conseq (fun _ h => h) ?_ (fun _ _ => by omega)
  intro s' ⟨_, hsrc, hdst, hall⟩
  refine ⟨List.ext_getElem hdst fun j hj₁ hj₂ => hall j hj₂ hj₁ hj₂, hsrc⟩

end GraphMinor.Compute
