-- Trimmed from upstream commit 6b9cb9dd for this release.
module

import Mathlib.Data.List.GetD
public import GraphMinor.Compute.Bridge13
public import GraphMinor.Compute.Menger

/-!
# Supporting Combinators, Pure Folio/Model Decoders, and Bridges for GM XIII Algorithm (10.1)

This file provides the foundational definitions and bridge lemmas used by the Word RAM
formalizations of **Graph Minors XIII, Algorithms (10.1) and (10.4)** (Robertson and Seymour,
*Graph Minors. XIII. The Disjoint Paths Problem*, pages 106–108):

1. **Memory-Shifting Combinators (`Expr.shiftMem`, `Cmd.shiftMem`, `State.shiftDown`,
   `State.shiftUp`, `Exec.shiftMem`):**
   Shifts every register index by `R_off` and every array index by `A_off` in an arbitrary Word RAM
   command `c : Cmd`, proving that any execution on `s.shiftDown R_off A_off` lifts to an execution
   of `c.shiftMem R_off A_off` on `s` that automatically preserves all registers `< R_off` and all
   arrays `< A_off`.
2. **Pure Reading Decoders for `FolioSetRep`, `RootedDigraphModel`, and Algorithm (4.1) Output
   (`parseFolioSetRep`, `parseModelFull`, `parseFolioAndModels`, `Alg41Spec101`):**
   Decodes `encFolioSetRep F` followed by the serialized `RootedDigraphModel`s purely by reading
   words and checking decidable validity conditions, with round-trip theorems and explicit word and
   length bounds.
3. **Canonical Folio Class Codes and Constant-Time Word RAM Decision Tree (`folioRepCode`,
   `prefixTrieProg`):**
   Maps any `F : FolioSetRep k δ` (with `k ≤ q + 3`) to a canonical integer code `folioRepCode q F`
   such that two folios have equal `folioRepCode` if and only if they contain the same rooted
   digraphs of detail `≤ δ` up to isomorphism, and constructs a constant-time Word RAM decision tree
   `prefixTrieProg` that reads the self-delimiting `encFolioSetRep F` prefix of an array and outputs
   `folioRepCode q F`.
4. **Explicit Rooted Digraph Bridge for $\tilde{A}$ (`tildeAMultiDigraph`,
   `isoTildeAMultiDigraph`, `isDeltaFolioModelling_of_parsedFolioAndModels`):**
   Constructs the `MultiDigraph` representation `G_A` of $\tilde{A}$ on vertex ordering
   `vList = π(A) ++ remVerts`, proves an explicit `GM13.RootedDigraph.Iso` between
   `G_A.toGMRootedDigraph Z_A` and `GM13.rootedDigraphOfList D (π(A)) hroots`, and connects
   `ParsedFolioAndModels G_A Z_A δ` and `folioRepCode` to `GM13.IsDeltaFolioModelling` and
   `GM13.Vision.HasSameMemberDeltaFolio`.
-/

@[expose] public section

namespace GraphMinor.Compute

open SimpleGraph Graph GraphMinor.Surface GraphMinor.GM09

/-! ### Section 1: Memory-Shifting Combinators for Word RAM Programs -/

/-- Shift every register reference in `e : Expr` by `R_off` and every array reference by `A_off`. -/
def Expr.shiftMem (R_off A_off : ℕ) : Expr → Expr
  | .const n => .const n
  | .reg r => .reg (R_off + r)
  | .read a idx => .read (A_off + a) (idx.shiftMem R_off A_off)
  | .readMin a idx cap =>
    .readMin (A_off + a) (idx.shiftMem R_off A_off) (cap.shiftMem R_off A_off)
  | .len a => .len (A_off + a)
  | .op bop e₁ e₂ => .op bop (e₁.shiftMem R_off A_off) (e₂.shiftMem R_off A_off)

/-- Shift every register reference in `c : Cmd` by `R_off` and every array reference by `A_off`. -/
def Cmd.shiftMem (R_off A_off : ℕ) : Cmd → Cmd
  | .skip => .skip
  | .assign r e => .assign (R_off + r) (e.shiftMem R_off A_off)
  | .write a idx val =>
    .write (A_off + a) (idx.shiftMem R_off A_off) (val.shiftMem R_off A_off)
  | .alloc a len => .alloc (A_off + a) (len.shiftMem R_off A_off)
  | .seq c₁ c₂ => .seq (c₁.shiftMem R_off A_off) (c₂.shiftMem R_off A_off)
  | .ite cond c₁ c₂ =>
    .ite (cond.shiftMem R_off A_off) (c₁.shiftMem R_off A_off) (c₂.shiftMem R_off A_off)
  | .while cond body =>
    .while (cond.shiftMem R_off A_off) (body.shiftMem R_off A_off)

/-- View of state `s` shifted down by register offset `R_off` and array offset `A_off`. -/
def State.shiftDown (R_off A_off : ℕ) (s : State) : State where
  regs r := s.regs (R_off + r)
  arrs a := s.arrs (A_off + a)

/-- Merge a local post-state `s₀'` at offset `(R_off, A_off)` back into base state `s`,
preserving all registers `< R_off` and all arrays `< A_off` from `s`. -/
def State.shiftUp (R_off A_off : ℕ) (s s₀' : State) : State where
  regs r := if r < R_off then s.regs r else s₀'.regs (r - R_off)
  arrs a := if a < A_off then s.arrs a else s₀'.arrs (a - A_off)

@[simp]
theorem State.regs_shiftDown (R_off A_off : ℕ) (s : State) (r : Reg) :
    (s.shiftDown R_off A_off).regs r = s.regs (R_off + r) := rfl

@[simp]
theorem State.arrs_shiftDown (R_off A_off : ℕ) (s : State) (a : Arr) :
    (s.shiftDown R_off A_off).arrs a = s.arrs (A_off + a) := rfl

@[simp]
theorem State.regs_shiftUp_lt (R_off A_off : ℕ) (s s₀' : State) {r : Reg} (hr : r < R_off) :
    (s.shiftUp R_off A_off s₀').regs r = s.regs r := by
  simp [State.shiftUp, hr]

@[simp]
theorem State.arrs_shiftUp_lt (R_off A_off : ℕ) (s s₀' : State) {a : Arr} (ha : a < A_off) :
    (s.shiftUp R_off A_off s₀').arrs a = s.arrs a := by
  simp [State.shiftUp, ha]

@[simp]
theorem State.regs_shiftUp_add (R_off A_off : ℕ) (s s₀' : State) (r : Reg) :
    (s.shiftUp R_off A_off s₀').regs (R_off + r) = s₀'.regs r := by
  have hnot : ¬ (R_off + r < R_off) := by omega
  simp [State.shiftUp, hnot]

@[simp]
theorem State.arrs_shiftUp_add (R_off A_off : ℕ) (s s₀' : State) (a : Arr) :
    (s.shiftUp R_off A_off s₀').arrs (A_off + a) = s₀'.arrs a := by
  have hnot : ¬ (A_off + a < A_off) := by omega
  simp [State.shiftUp, hnot]

@[simp]
theorem State.shiftDown_shiftUp (R_off A_off : ℕ) (s s₀' : State) :
    (s.shiftUp R_off A_off s₀').shiftDown R_off A_off = s₀' := by
  ext r a <;> simp

@[simp]
theorem State.shiftUp_shiftDown (R_off A_off : ℕ) (s : State) :
    s.shiftUp R_off A_off (s.shiftDown R_off A_off) = s := by
  refine State.ext (funext fun r => ?_) (funext fun a => ?_)
  · dsimp [State.shiftUp, State.shiftDown]
    split_ifs with hr
    · rfl
    · rw [Nat.add_sub_of_le (Nat.not_lt.mp hr)]
  · dsimp [State.shiftUp, State.shiftDown]
    split_ifs with ha
    · rfl
    · rw [Nat.add_sub_of_le (Nat.not_lt.mp ha)]

@[simp]
theorem State.shiftUp_shiftUp (R_off A_off : ℕ) (s s₁ s₂ : State) :
    (s.shiftUp R_off A_off s₁).shiftUp R_off A_off s₂ = s.shiftUp R_off A_off s₂ := by
  refine State.ext (funext fun r => ?_) (funext fun a => ?_)
  · dsimp [State.shiftUp]
    split_ifs <;> rfl
  · dsimp [State.shiftUp]
    split_ifs <;> rfl

theorem State.setReg_shiftUp (R_off A_off : ℕ) (s : State) (r : ℕ) (v : ℕ) :
    s.setReg (R_off + r) v =
      s.shiftUp R_off A_off ((s.shiftDown R_off A_off).setReg r v) := by
  refine State.ext (funext fun r' => ?_) (funext fun a' => ?_)
  · by_cases h1 : r' = R_off + r
    · subst h1
      have hnot : ¬ (R_off + r < R_off) := by omega
      simp [State.setReg, State.shiftUp, State.shiftDown, Function.update_apply, hnot]
    · by_cases h2 : r' < R_off
      · simp [State.setReg, State.shiftUp, State.shiftDown, Function.update_apply, h1, h2]
      · have hadd : R_off + (r' - R_off) = r' := Nat.add_sub_of_le (Nat.not_lt.mp h2)
        have h3 : r' - R_off ≠ r := fun h => h1 (by rw [← hadd, h])
        simp [State.setReg, State.shiftUp, State.shiftDown, Function.update_apply, h1, h2, h3, hadd]
  · dsimp [State.setReg, State.shiftUp, State.shiftDown]
    split_ifs with ha
    · rfl
    · rw [Nat.add_sub_of_le (Nat.not_lt.mp ha)]

theorem State.setArr_shiftUp (R_off A_off : ℕ) (s : State) (a : ℕ) (l : List ℕ) :
    s.setArr (A_off + a) l =
      s.shiftUp R_off A_off ((s.shiftDown R_off A_off).setArr a l) := by
  refine State.ext (funext fun r' => ?_) (funext fun a' => ?_)
  · dsimp [State.setArr, State.shiftUp, State.shiftDown]
    split_ifs with hr
    · rfl
    · rw [Nat.add_sub_of_le (Nat.not_lt.mp hr)]
  · by_cases h1 : a' = A_off + a
    · subst h1
      have hnot : ¬ (A_off + a < A_off) := by omega
      simp [State.setArr, State.shiftUp, State.shiftDown, Function.update_apply, hnot]
    · by_cases h2 : a' < A_off
      · simp [State.setArr, State.shiftUp, State.shiftDown, Function.update_apply, h1, h2]
      · have hadd : A_off + (a' - A_off) = a' := Nat.add_sub_of_le (Nat.not_lt.mp h2)
        have h3 : a' - A_off ≠ a := fun h => h1 (by rw [← hadd, h])
        simp [State.setArr, State.shiftUp, State.shiftDown, Function.update_apply, h1, h2, h3, hadd]

theorem State.writeArr_shiftUp (R_off A_off : ℕ) (s : State) (a : Arr) (i v : ℕ) :
    s.writeArr (A_off + a) i v =
      s.shiftUp R_off A_off ((s.shiftDown R_off A_off).writeArr a i v) := by
  unfold State.writeArr
  rw [State.setArr_shiftUp]
  rfl

@[simp]
theorem Expr.cost_shiftMem (R_off A_off : ℕ) (e : Expr) :
    (e.shiftMem R_off A_off).cost = e.cost := by
  induction e <;> simp [Expr.shiftMem, Expr.cost, *]

@[simp]
theorem Expr.eval_shiftMem (w R_off A_off : ℕ) (s : State) (e : Expr) :
    (e.shiftMem R_off A_off).eval w s = e.eval w (s.shiftDown R_off A_off) := by
  induction e with
  | const n => rfl
  | reg r => rfl
  | read a idx ih =>
    unfold Expr.shiftMem Expr.eval
    rw [ih]
    rfl
  | readMin a idx cap ih₁ ih₂ =>
    unfold Expr.shiftMem Expr.eval
    rw [ih₁, ih₂]
    rfl
  | len a => rfl
  | op bop e₁ e₂ ih₁ ih₂ =>
    unfold Expr.shiftMem Expr.eval
    rw [ih₁, ih₂]

/-- Auxiliary lifting theorem for `Cmd.shiftMem` along `State.shiftDown` and `State.shiftUp`. -/
theorem Exec.shiftMem_aux {w R_off A_off : ℕ} {c : Cmd} {s₀ s₀' : State} {t : ℕ}
    (h : Exec w c s₀ s₀' t) :
    ∀ {s : State}, s.shiftDown R_off A_off = s₀ →
      Exec w (c.shiftMem R_off A_off) s (s.shiftUp R_off A_off s₀') t := by
  induction h with
  | skip s₀ =>
    intro s hs
    subst hs
    rw [State.shiftUp_shiftDown]
    exact .skip s
  | @assign r e s₀ v he =>
    intro s hs
    subst hs
    rw [← State.setReg_shiftUp, ← Expr.cost_shiftMem R_off A_off e]
    exact .assign (by rw [Expr.eval_shiftMem]; exact he)
  | @write a idx val s₀ i v hi hv hbound =>
    intro s hs
    subst hs
    rw [← State.writeArr_shiftUp, ← Expr.cost_shiftMem R_off A_off idx,
      ← Expr.cost_shiftMem R_off A_off val]
    exact .write (by rw [Expr.eval_shiftMem]; exact hi)
      (by rw [Expr.eval_shiftMem]; exact hv) hbound
  | @alloc a len s₀ m hm =>
    intro s hs
    subst hs
    rw [← State.setArr_shiftUp, ← Expr.cost_shiftMem R_off A_off len]
    exact .alloc (by rw [Expr.eval_shiftMem]; exact hm)
  | seq h₁ h₂ ih₁ ih₂ =>
    intro s hs
    have hex₁ := ih₁ hs
    have hex₂ := ih₂ (State.shiftDown_shiftUp R_off A_off s _)
    rw [State.shiftUp_shiftUp] at hex₂
    exact .seq hex₁ hex₂
  | ite_true hcond hv h₁ ih =>
    intro s hs
    subst hs
    rw [← Expr.cost_shiftMem R_off A_off _]
    refine .ite_true ?_ hv (ih rfl)
    rw [Expr.eval_shiftMem]
    exact hcond
  | ite_false hcond h₂ ih =>
    intro s hs
    subst hs
    rw [← Expr.cost_shiftMem R_off A_off _]
    refine .ite_false ?_ (ih rfl)
    rw [Expr.eval_shiftMem]
    exact hcond
  | while_false hcond =>
    intro s hs
    subst hs
    rw [State.shiftUp_shiftDown, ← Expr.cost_shiftMem R_off A_off _]
    refine .while_false ?_
    rw [Expr.eval_shiftMem]
    exact hcond
  | while_true hcond hv hbody hrest ih_body ih_rest =>
    intro s hs
    have hex_body := ih_body hs
    have hex_rest := ih_rest (State.shiftDown_shiftUp R_off A_off s _)
    rw [State.shiftUp_shiftUp] at hex_rest
    rw [← Expr.cost_shiftMem R_off A_off _]
    refine .while_true ?_ hv hex_body hex_rest
    rw [Expr.eval_shiftMem, hs]
    exact hcond

/-- Any execution `Exec w c (s.shiftDown R_off A_off) s₀' t` lifts to an execution of
`c.shiftMem R_off A_off` from `s` to `s.shiftUp R_off A_off s₀'` in the same number of steps `t`,
preserving all registers `< R_off` and all arrays `< A_off`. -/
theorem Exec.shiftMem {w R_off A_off : ℕ} {c : Cmd} {s s₀' : State} {t : ℕ}
    (h : Exec w c (s.shiftDown R_off A_off) s₀' t) :
    Exec w (c.shiftMem R_off A_off) s (s.shiftUp R_off A_off s₀') t :=
  h.shiftMem_aux rfl

/-! ### Section 2: Pure Reading Decoders for `FolioSetRep`, `RootedDigraphModel`, and (4.1) Output -/

/-! ### Section 3: Canonical Folio Class Codes and Constant-Time Word RAM Decision Tree -/

/-! ### Section 4: Explicit Rooted Digraph Bridge for $\tilde{A}$ (`tildeAMultiDigraph`) -/

end GraphMinor.Compute
