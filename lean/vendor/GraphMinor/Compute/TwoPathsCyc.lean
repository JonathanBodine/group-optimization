-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsSearchWalk
public import GraphMinor.Compute.TwoPathsSpec

/-!
# Positions on the cycle, and a program that marks the cycle

Lines 2 and 5 of Algorithm 5.1 (Humeau and Pous, page 22) look for a `C`-path between two
vertices of `C` that are not consecutive on `C`. The program stores the cycle `C` as a list
`T = x₀ … x_{k-1}` in array `aCyc` and gives each vertex `x_i` the *position* `i + 1` (and every
other vertex the position `0`). Two positions `p, q ∈ [1, k]` are *apart* (`Apart k p q`) when
the distance from `q` to `p` around the cycle, `(p + k - q) % k`, lies in `[2, k - 2]`: then the
vertices are distinct and not consecutive.

This file proves the arithmetic of positions that the program needs:
* `rotate_split`: if positions `i + 1` and `j + 1` are apart, then rotating `T` by `i` gives
  `x_i A x_j B` with `A` and `B` not empty, and `|A| + 1` is the distance from `i` to `j`;
* `apart_of_rotate`: conversely, if a rotation of `T` is `a A b B` with `A` and `B` not empty,
  then the positions of `a` and `b` are apart;
* `apart_of_cons`: two distinct positions that are both consecutive to a third one are apart,
  when `k ≥ 4`.

It also gives the program `cycSetup`, which writes the positions into array `aPos` and labels the
vertices of the cycle `2` (forbidden) in the label array of the search (`cycSetup_exec`), and a
small frame predicate `Keeps` used by all the programs of Algorithm 5.1.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph

/-! ### Frames -/

/-- `s` agrees with `s₀` on every register outside `R` and every array outside `A`. -/
def Keeps (R A : List ℕ) (s₀ s : State) : Prop :=
  (∀ r, r ∉ R → s.regs r = s₀.regs r) ∧ (∀ a, a ∉ A → s.arrs a = s₀.arrs a)

theorem Keeps.refl (R A : List ℕ) (s : State) : Keeps R A s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Keeps.setReg {R A : List ℕ} {s₀ s : State} (h : Keeps R A s₀ s) {r : Reg} (hr : r ∈ R)
    (v : ℕ) : Keeps R A s₀ (s.setReg r v) :=
  ⟨fun r' hr' => by
    rw [State.setReg_regs_ne _ _ (fun e => hr' (by rw [e]; exact hr))]; exact h.1 r' hr',
   fun a ha => by simp only [State.setReg_arrs]; exact h.2 a ha⟩

theorem Keeps.setArr {R A : List ℕ} {s₀ s : State} (h : Keeps R A s₀ s) {a : Arr} (ha : a ∈ A)
    (l : List ℕ) : Keeps R A s₀ (s.setArr a l) :=
  ⟨fun r hr => by simp only [State.setArr_regs]; exact h.1 r hr,
   fun a' ha' => by
    rw [State.setArr_arrs_ne _ _ (fun e => ha' (by rw [e]; exact ha))]; exact h.2 a' ha'⟩

theorem Keeps.writeArr {R A : List ℕ} {s₀ s : State} (h : Keeps R A s₀ s) {a : Arr} (ha : a ∈ A)
    (i v : ℕ) : Keeps R A s₀ (s.writeArr a i v) :=
  h.setArr ha _

theorem Keeps.trans {R A R' A' : List ℕ} {s₀ s₁ s₂ : State} (h₁ : Keeps R A s₀ s₁)
    (h₂ : Keeps R' A' s₁ s₂) (hR : ∀ r ∈ R', r ∈ R) (hA : ∀ a ∈ A', a ∈ A) : Keeps R A s₀ s₂ :=
  ⟨fun r hr => by rw [h₂.1 r (fun h => hr (hR r h))]; exact h₁.1 r hr,
   fun a ha => by rw [h₂.2 a (fun h => ha (hA a h))]; exact h₁.2 a ha⟩

theorem Keeps.mono {R A R' A' : List ℕ} {s₀ s : State} (h : Keeps R A s₀ s) (hR : ∀ r ∈ R, r ∈ R')
    (hA : ∀ a ∈ A, a ∈ A') : Keeps R' A' s₀ s :=
  ⟨fun r hr => h.1 r (fun h' => hr (hR r h')), fun a ha => h.2 a (fun h' => ha (hA a h'))⟩

/-! ### Distances around the cycle -/

/-- The distance from position `q` to position `p` around a cycle of length `k`. -/
def cdist (k p q : ℕ) : ℕ := (p + k - q) % k

/-- Positions `p` and `q` are *apart*: distinct and not consecutive around the cycle. -/
def Apart (k p q : ℕ) : Prop := 1 < cdist k p q ∧ cdist k p q < k - 1

instance (k p q : ℕ) : Decidable (Apart k p q) := by unfold Apart; infer_instance

theorem mod_of_lt_two_mul {x k : ℕ} (h : x < 2 * k) : x % k = if x < k then x else x - k := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For positions in `[1, k]`, the distance without `%`. -/
theorem cdist_eq {k p q : ℕ} (hp : 1 ≤ p ∧ p ≤ k) (hq : 1 ≤ q ∧ q ≤ k) :
    cdist k p q = if p < q then p + k - q else p - q := by
  unfold cdist
  rw [mod_of_lt_two_mul (by omega)]
  split_ifs <;> omega

/-! ### Rotations of the cycle -/

/-- In a list without repeats, the entry at index `m` has index `m`. -/
theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {T : List α} (hT : T.Nodup) {m : ℕ}
    (hm : m < T.length) : T.idxOf T[m] = m :=
  List.Nodup.idxOf_getElem hT m hm


/-! ### Marking the cycle -/

/-- Array of positions on the cycle. -/
abbrev aPos : Arr := 64
/-- Length of the cycle. -/
abbrev rk : Reg := 74
/-- Index into the cycle. -/
abbrev rI2 : Reg := 75
/-- A vertex of the cycle. -/
abbrev rX2 : Reg := 76

/-- Positions after the first `i` vertices of `T` are marked. -/
def posFn {n : ℕ} (T : List (Fin n)) (i : ℕ) (x : Fin n) : ℕ :=
  if x ∈ T.take i then T.idxOf x + 1 else 0

/-- Labels after the first `i` vertices of `T` are marked. -/
def labFn {n : ℕ} (T : List (Fin n)) (i : ℕ) (x : Fin n) : ℕ :=
  if x ∈ T.take i then 2 else 0

/-- Mark the vertex at index `rI2` of the cycle. -/
def cycBody : Cmd :=
  .seq (.assign rX2 (.read aCyc (.reg rI2)))
    (.seq (.write aPos (.reg rX2) (.op .add (.reg rI2) (.const 1)))
      (.write aLab (.reg rX2) (.const 2)))

/-- Write the positions of the cycle in `aPos` and label its vertices `2` in `aLab`. -/
def cycSetup : Cmd :=
  .seq (.assign rk (.len aCyc))
    (.seq (.alloc aPos (.reg 40))
      (.seq (.alloc aLab (.reg 40))
        (.seq (.assign rI2 (.const 0)) (forUp rI2 (.reg rk) cycBody))))

theorem take_succ_eq {α : Type*} {T : List α} {i : ℕ} (hi : i < T.length) :
    T.take (i + 1) = T.take i ++ [T[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

theorem update_fn_succ {n : ℕ} {T : List (Fin n)} (hT : T.Nodup) {i : ℕ} (hi : i < T.length)
    (g : Fin n → ℕ) (f : List (Fin n) → Fin n → ℕ) (hf : ∀ L x, f L x = if x ∈ L then g x else 0) :
    Function.update (f (T.take i)) T[i] (g T[i]) = f (T.take (i + 1)) := by
  funext x
  simp only [Function.update_apply, hf, take_succ_eq hi, List.mem_append, List.mem_singleton]
  by_cases hx : x = T[i]
  · subst hx; simp
  · simp [hx]

/-- **Marking the cycle.** From a state that holds `T` (without repeats) in `aCyc` and `n` in
register `40`, `cycSetup` writes the position `idxOf x + 1` of every vertex `x` of `T` (and `0` for
the others) into `aPos`, labels the vertices of `T` with `2` (and the others with `0`) in `aLab`,
and puts `|T|` into `rk`. It changes only `rk, rI2, rX2, aPos, aLab`, in at most
`9 + 2n + 18|T|` steps. -/
theorem cycSetup_exec {n w : ℕ} (T : List (Fin n)) (hT : T.Nodup) (hn : n < 2 ^ w) (hw : 4 < 2 ^ w)
    (s : State) (hcyc : s.arrs aCyc = T.map Fin.val) (h40 : s.regs 40 = n) :
    ∃ s' t, Exec w cycSetup s s' t ∧ t ≤ 9 + 2 * n + 18 * T.length ∧
      Keeps [rk, rI2, rX2] [aPos, aLab] s s' ∧ s'.regs rk = T.length ∧
      s'.arrs aPos = List.ofFn (fun x : Fin n => if x ∈ T then T.idxOf x + 1 else 0) ∧
      s'.arrs aLab = List.ofFn (fun x : Fin n => if x ∈ T then 2 else 0) := by
  have hkn : T.length ≤ n := by
    have := hT.length_le_card; simpa using this
  set k := T.length with hk
  set s₁ := s.setReg rk k with hs₁
  have hex₁ : Exec w (.assign rk (.len aCyc)) s s₁ (1 + 1) :=
    .assign (by simp [Expr.eval, checkWord, hcyc, k]; omega)
  set s₂ := s₁.setArr aPos (List.replicate n 0) with hs₂
  have hex₂ : Exec w (.alloc aPos (.reg 40)) s₁ s₂ (1 + n) :=
    .alloc (by simp [checkWord, s₁, h40, hn])
  set s₃ := s₂.setArr aLab (List.replicate n 0) with hs₃
  have hex₃ : Exec w (.alloc aLab (.reg 40)) s₂ s₃ (1 + n) :=
    .alloc (by simp [checkWord, s₂, s₁, h40, hn])
  set s₄ := s₃.setReg rI2 0 with hs₄
  have hex₄ : Exec w (.assign rI2 (.const 0)) s₃ s₄ (1 + 1) :=
    .assign (by simp [checkWord])
  let I : ℕ → State → Prop := fun i st => st.regs rI2 = i ∧ st.regs rk = k ∧
    Keeps [rk, rI2, rX2] [aPos, aLab] s st ∧ st.arrs aPos = List.ofFn (posFn T i) ∧
    st.arrs aLab = List.ofFn (labFn T i)
  have hI0 : I 0 s₄ := by
    refine ⟨by simp [s₄], by simp [s₄, s₃, s₂, s₁], ?_, ?_, ?_⟩
    · exact ((((Keeps.refl _ _ s).setReg (by simp) _).setArr (by simp) _).setArr (by simp)
        _).setReg (by simp) _
    · have : posFn T 0 = fun _ => 0 := by funext x; simp [posFn]
      simp [s₄, s₃, s₂, s₁, this, List.ofFn_const]
    · have : labFn T 0 = fun _ => 0 := by funext x; simp [labFn]
      simp [s₄, s₃, s₂, s₁, this, List.ofFn_const]
  have hloop := Triple.forUp_const I k 11 (r_i := rI2) (hi := .reg rk) (body := cycBody)
    (w := w) (by omega) (by omega)
    (fun i _ st hst => ⟨hst.1, by simp [checkWord, hst.2.1]; omega⟩)
    (fun i hi st hst => by
      obtain ⟨hri, hrk, hkp, hpos, hlab⟩ := hst
      have hxn : T[i].1 < 2 ^ w := lt_trans T[i].2 hn
      have hiw : i + 1 < 2 ^ w := lt_of_le_of_lt (by omega : i + 1 ≤ n) hn
      have hiw' : i < 2 ^ w := by omega
      have hcycS : st.arrs aCyc = T.map Fin.val := by rw [hkp.2 _ (by simp)]; exact hcyc
      set x := T[i] with hx
      set t₁ := st.setReg rX2 x.1 with ht₁
      have he₁ : Exec w (.assign rX2 (.read aCyc (.reg rI2))) st t₁ (1 + 1 + 1) :=
        .assign (by simp [Expr.eval, checkWord, hri, hcycS, show i < T.length from hi, x, hxn, hiw'])
      set t₂ := t₁.writeArr aPos x.1 (i + 1) with ht₂
      have he₂ : Exec w (.write aPos (.reg rX2) (.op .add (.reg rI2) (.const 1))) t₁ t₂
          (1 + (1 + 1 + 1) + 1) :=
        .write (by simp [checkWord, t₁, hxn])
          (by simp [Expr.eval, BinOp.eval, BinOp.raw, checkWord, t₁, hri, hiw, hiw',
            show 1 < 2 ^ w by omega])
          (by simp [t₁, hpos])
      set t₃ := t₂.writeArr aLab x.1 2 with ht₃
      have he₃ : Exec w (.write aLab (.reg rX2) (.const 2)) t₂ t₃ (1 + 1 + 1) :=
        .write (by simp [checkWord, t₂, t₁, hxn]) (by simp [checkWord]; omega)
          (by simp [t₂, t₁, hlab])
      refine ⟨t₃, _, .seq he₁ (.seq he₂ he₃), by show _ ≤ 11; omega, ⟨by simp, by simp [t₃, t₂, t₁, hrk],
        ((hkp.setReg (by simp) _).writeArr (by simp) _ _).writeArr (by simp) _ _ |>.setReg
          (by simp) _, ?_, ?_⟩, by simp [t₃, t₂, t₁, hri]⟩
      · simp only [State.setReg_arrs, t₃, State.writeArr_arrs_ne _ _ _ (show aPos ≠ aLab by decide),
          t₂, State.writeArr_arrs_self, t₁, hpos]
        rw [ofFn_set]
        congr 1
        have := update_fn_succ hT hi (fun y => T.idxOf y + 1)
          (fun L y => if y ∈ L then T.idxOf y + 1 else 0) (fun _ _ => rfl)
        beta_reduce at this
        rw [show T.idxOf T[i] + 1 = i + 1 by rw [idxOf_getElem_of_nodup hT]] at this
        exact this
      · simp only [State.setReg_arrs, t₃, State.writeArr_arrs_self, t₂,
          State.writeArr_arrs_ne _ _ _ (show aLab ≠ aPos by decide), t₁, State.setReg_arrs, hlab]
        rw [ofFn_set]
        congr 1
        exact update_fn_succ hT hi (fun _ => 2) (fun L y => if y ∈ L then 2 else 0)
          (fun _ _ => rfl))
  obtain ⟨s₅, t₅, hex₅, ht₅, hI⟩ := hloop s₄ hI0
  obtain ⟨-, hrk, hkp, hpos, hlab⟩ := hI
  refine ⟨s₅, _, .seq hex₁ (.seq hex₂ (.seq hex₃ (.seq hex₄ hex₅))), ?_, hkp, hrk, ?_, ?_⟩
  · simp only [Expr.cost] at ht₅; omega
  · rw [hpos]; congr 1; funext x; simp [posFn, k]
  · rw [hlab]; congr 1; funext x; simp [labFn, k]

end GraphMinor.Compute.TwoPaths
