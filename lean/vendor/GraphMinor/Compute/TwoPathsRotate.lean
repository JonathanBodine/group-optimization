-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsPath

/-!
# Rotating the cycle

Once a `C`-path from `x` to `y` is known (`TwoPathsPath.lean`), the instance of line 9 of
Algorithm 5.1 asks for the cycle in the form `x A y B`. `rotProg` rotates the cycle in array
`aCyc` so that it starts at `x`, and writes `|A|` in register `rLenA`.

The rotation copies the cycle into a scratch array with shifted indices and copies it back. Both
copies are the loop `mapProg`, which fills an array with entries read from another array.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

variable {n : ℕ}

/-! ### Filling an array from another one -/

/-- Fill `dst` (of length `hiE`) by `dst[i] := src[E]`, where `E` may read the counter `rI`. -/
def mapProg (rI : Reg) (hiE : Expr) (dst src : Arr) (E : Expr) : Cmd :=
  .seq (.alloc dst hiE) (.seq (.assign rI (.const 0)) (forUp rI hiE (.write dst (.reg rI) (.read src E))))

theorem read_eval {w : ℕ} {s : State} {a : Arr} {E : Expr} {i : ℕ} (hE : E.eval w s = some i)
    (hi : i < (s.arrs a).length) (hv : (s.arrs a)[i] < 2 ^ w) :
    (Expr.read a E).eval w s = some (s.arrs a)[i] := by
  simp [Expr.eval, hE, hi, checkWord, hv]

theorem op_eval {w : ℕ} {s : State} {A B : Expr} {a b c : ℕ} {bop : BinOp}
    (hA : A.eval w s = some a) (hB : B.eval w s = some b) (hc : bop.eval w a b = some c) :
    (Expr.op bop A B).eval w s = some c := by
  simp [Expr.eval, hA, hB, hc]

theorem set_range_map (f : ℕ → ℕ) {i k : ℕ} (hi : i < k) :
    ((List.range i).map f ++ List.replicate (k - i) 0).set i (f i) =
      (List.range (i + 1)).map f ++ List.replicate (k - (i + 1)) 0 := by
  rw [List.set_append_right _ _ (by simp), show k - i = (k - (i + 1)) + 1 by omega,
    List.replicate_succ, List.length_map, List.length_range, Nat.sub_self, List.set_cons_zero,
    List.range_succ, List.map_append, List.append_assoc]
  rfl

/-- **Filling an array.** `mapProg` writes `L[g i]` at every index `i < k` of `dst`, where `L` is
the content of `src` and `g i` the value of `E` when the counter is `i`. -/
theorem mapProg_exec {w : ℕ} (rI : Reg) (hiE : Expr) (dst src : Arr) (E : Expr) (hds : dst ≠ src)
    (k : ℕ) (g : ℕ → ℕ) (L : List ℕ) (s : State) (hw : 1 < 2 ^ w) (hk : k < 2 ^ w)
    (hhi : ∀ st, Keeps [rI] [dst] s st → hiE.eval w st = some k)
    (hE : ∀ st i, Keeps [rI] [dst] s st → st.regs rI = i → i < k → E.eval w st = some (g i))
    (hg : ∀ i < k, g i < L.length) (hL : ∀ x ∈ L, x < 2 ^ w) (hsrc : s.arrs src = L) :
    ∃ s' t, Exec w (mapProg rI hiE dst src E) s s' t ∧
      t ≤ 2 * hiE.cost + 4 + k * (hiE.cost + E.cost + 10) ∧ Keeps [rI] [dst] s s' ∧
      s'.arrs dst = (List.range k).map (fun i => L.getD (g i) 0) := by
  set f : ℕ → ℕ := fun i => L.getD (g i) 0 with hf
  set s₁ := s.setArr dst (List.replicate k 0) with hs₁
  have hex₁ : Exec w (.alloc dst hiE) s s₁ (hiE.cost + k) := .alloc (hhi s (Keeps.refl _ _ s))
  set s₂ := s₁.setReg rI 0 with hs₂
  have hex₂ : Exec w (.assign rI (.const 0)) s₁ s₂ (1 + 1) := .assign (by simp [checkWord])
  let I : ℕ → State → Prop := fun i st => Keeps [rI] [dst] s st ∧ st.regs rI = i ∧
    st.arrs dst = (List.range i).map f ++ List.replicate (k - i) 0
  have hI0 : I 0 s₂ := ⟨((Keeps.refl _ _ s).setArr (by simp) _).setReg (by simp) _, by simp [s₂],
    by simp [s₂, s₁]⟩
  have hloop := forUp_pot I (fun _ => 0) k (E.cost + 3) (r_i := rI) (hi := hiE)
    (body := .write dst (.reg rI) (.read src E)) hw hk
    (fun i _ st hst => ⟨hst.2.1, hhi st hst.1⟩)
    (fun i hi st hst => by
      obtain ⟨hks, hri, hd⟩ := hst
      have hsrc' : st.arrs src = L := by rw [hks.2 src (by simp [Ne.symm hds]), hsrc]
      have hgi := hg i hi
      have hv : f i = L[g i] := by simp [f, hgi]
      refine ⟨st.writeArr dst i (f i), _, .write (reg_eval hri (by omega))
        (by rw [read_eval (hE st i hks hri hi) (by rw [hsrc']; exact hgi)
          (by simp only [hsrc']; exact hL _ (List.getElem_mem _)), hv]; simp only [hsrc'])
        (by rw [hd]; simp; omega), ?_, ⟨?_, by simp, ?_⟩, by simp [hri]⟩
      · simp only [Expr.cost]; omega
      · exact (hks.writeArr (by simp) _ _).setReg (by simp) _
      · simp only [State.setReg_arrs, State.writeArr, State.setArr_arrs, ite_true, hd]
        exact set_range_map f hi)
    0 (Nat.zero_le _) s₂ hI0
  obtain ⟨s₃, t₃, hex₃, ht₃, hk₃, -, hd₃⟩ := hloop
  refine ⟨s₃, _, .seq hex₁ (.seq hex₂ hex₃), ?_, hk₃, by simpa using hd₃⟩
  have : k * (hiE.cost + 6 + (E.cost + 3)) + k = k * (hiE.cost + E.cost + 10) := by
    rw [show hiE.cost + E.cost + 10 = (hiE.cost + 6 + (E.cost + 3)) + 1 by omega, Nat.mul_succ]
  rw [Nat.sub_zero] at ht₃
  omega

/-! ### The rotation -/

/-- The counter of the copy loops. -/
abbrev rI3 : Reg := 98
theorem map_getD_self (L : List ℕ) : (List.range L.length).map (fun i => L.getD i 0) = L := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp at h₁
  simp [h₁]

end GraphMinor.Compute.TwoPaths
