-- Trimmed from upstream commit 6b9cb9dd for this release.
module

import GraphMinor.HP25.Lemma33
import Mathlib.Data.List.GetD
public import GraphMinor.Compute.TwoPathsRotate

/-!
# Line 6 of Algorithm 5.1: does `P` separate `A` from `B`

The instance is the cycle `C = a A b B` in `aCyc` and a `C`-path `P` from `a` to `b` in `aPath`.
`sepProg` runs one search in `H - P` from all the vertices of `A`, with the vertices of `B` as
targets.

* If no target is seen, `P` separates `A` from `B` (`separates_of_noHit`): a walk from `A` to `B`
  that misses `P` would, up to its first vertex in `B`, run through free vertices only, so the
  search would see that vertex.
* If a target is seen, the parents give a path `R` from a vertex of `A` to a vertex of `B`. Its
  inner vertices are not sources, so they are off `C`, and they are off `P`. So `(P, R)` is a
  crossing of `C` (`isCrossing_of_split`), and `sepProg` writes it in arrays `aQ` and `aR`.

The labels are written by `markProg`, a loop that writes one value at the entries of an array
listed in another array.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

variable {n : ℕ}

/-! ### Marking a list of vertices -/

/-- Write `c` at the entries `L[i]` of `dst`, for `lo ≤ i < hi`, where `L` is the list in `src`. -/
def markProg (rI : Reg) (lo hi : Expr) (dst src : Arr) (c : ℕ) : Cmd :=
  .seq (.assign rI lo) (forUp rI hi (.write dst (.read src (.reg rI)) (.const c)))

theorem drop_take_succ {α : Type*} {L : List α} {lo i : ℕ} (hlo : lo ≤ i) (hi : i < L.length) :
    (L.take (i + 1)).drop lo = (L.take i).drop lo ++ [L[i]] := by
  rw [take_succ_eq hi, List.drop_append_of_le_length (by simp; omega)]

/-- **Marking.** `markProg` writes `c` at the vertices `L[lo], …, L[hi - 1]`. -/
theorem markProg_exec {w : ℕ} (rI : Reg) (lo hi : Expr) (dst src : Arr) (c : ℕ) (hds : dst ≠ src)
    (L : List (Fin n)) (f : Fin n → ℕ) (vlo vhi : ℕ) (s : State) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (hc : c < 2 ^ w) (hle : vlo ≤ vhi) (hhiL : vhi ≤ L.length)
    (hlo : lo.eval w s = some vlo)
    (hhi : ∀ st, Keeps [rI] [dst] s st → hi.eval w st = some vhi)
    (hsrc : s.arrs src = L.map Fin.val) (hdst : s.arrs dst = List.ofFn f) :
    ∃ s' t, Exec w (markProg rI lo hi dst src c) s s' t ∧
      t ≤ lo.cost + hi.cost + 3 + (vhi - vlo) * (hi.cost + 10) ∧ Keeps [rI] [dst] s s' ∧
      s'.arrs dst = List.ofFn (fun v => if v ∈ (L.take vhi).drop vlo then c else f v) := by
  have hvhi : vhi < 2 ^ w := Expr.eval_lt (hhi s (Keeps.refl _ _ s))
  set g : ℕ → Fin n → ℕ := fun i v => if v ∈ (L.take i).drop vlo then c else f v with hg
  set s₁ := s.setReg rI vlo with hs₁
  have hex₁ : Exec w (.assign rI lo) s s₁ (lo.cost + 1) := .assign hlo
  let I : ℕ → State → Prop := fun i st => Keeps [rI] [dst] s st ∧ st.regs rI = i ∧
    st.arrs dst = List.ofFn (g i) ∧ vlo ≤ i
  have hI0 : I vlo s₁ := ⟨(Keeps.refl _ _ s).setReg (by simp) _, by simp [s₁], ?_, le_rfl⟩
  swap
  · 
    simp only [s₁, State.setReg_arrs, hdst, g]
    congr 1; funext v; simp
  have hloop := forUp_pot I (fun _ => 0) vhi 4 (r_i := rI) (hi := hi)
    (body := .write dst (.read src (.reg rI)) (.const c)) hw hvhi
    (fun i _ st hst => ⟨hst.2.1, hhi st hst.1⟩)
    (fun i hi' st hst => by
      obtain ⟨hks, hri, hd, hlo'⟩ := hst
      have hsrc' : st.arrs src = L.map Fin.val := by rw [hks.2 src (by simp [Ne.symm hds]), hsrc]
      have hiL : i < L.length := by omega
      have hx : (Expr.read src (.reg rI)).eval w st = some L[i].1 := by
        rw [read_eval (reg_eval hri (by omega)) (by rw [hsrc']; simpa using hiL)
          (by simp only [hsrc', List.getElem_map]; have := L[i].2; omega)]
        simp [hsrc']
      refine ⟨st.writeArr dst L[i].1 c, _, .write hx (by simp [checkWord, hc])
        (by rw [hd]; simp), ?_, ⟨?_, by simp, ?_, by omega⟩, by simp [hri]⟩
      · simp only [Expr.cost]; omega
      · exact (hks.writeArr (by simp) _ _).setReg (by simp) _
      · simp only [State.setReg_arrs, State.writeArr, State.setArr_arrs, ite_true, hd]
        rw [ofFn_set]
        congr 1; funext v
        simp only [g, Function.update_apply, drop_take_succ hlo' hiL, List.mem_append,
          List.mem_singleton]
        by_cases hv : v = L[i] <;> simp [hv])
    vlo hle s₁ hI0
  obtain ⟨s₂, t₂, hex₂, ht₂, hk₂, -, hd₂⟩ := hloop
  refine ⟨s₂, _, .seq hex₁ hex₂, ?_, hk₂, hd₂.1⟩
  rw [show hi.cost + 6 + 4 = hi.cost + 10 by omega] at ht₂
  omega

/-! ### The two outcomes -/

/-! ### The program -/

end GraphMinor.Compute.TwoPaths
