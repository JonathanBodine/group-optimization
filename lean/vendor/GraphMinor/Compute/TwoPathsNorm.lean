-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsChild
import GraphMinor.HP25.CrossTools

/-!
# A crossing of a rotation of `T` as a crossing of `T`

A call of the recursion gets a cycle `T`, and `findProg` rotates it to the form `a A b B`. The
crossing that the call finds, or that `ext` returns, is a crossing of this rotation. The caller
needs a crossing of `T` itself, because that is the cycle it handed over.

The two paths `Q` and `R` of a crossing of a rotation of `T` have alternating ends around the cycle.
Read along `T` itself, the four ends are in the order `Q R Q R` read from one of the four ends. So
one of `(Q, R)`, `(R, Q⁻¹)`, `(Q⁻¹, R⁻¹)` and `(R⁻¹, Q)` is a crossing of `T`, and which one is
decided by the end that comes first on `T` (`crossing_of_rotate`). `normProg` computes the positions
of the four ends on `T`, picks the form and rewrites arrays `aQ` and `aR`.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

variable {n : ℕ}

/-! ### The four forms -/

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-! ### Copying and reversing an array -/

/-- Copy `src` into `dst`. -/
def copyProg (dst src : Arr) : Cmd := mapProg rI3 (.len src) dst src (.reg rI3)

theorem map_getD_rev (L : List ℕ) :
    (List.range L.length).map (fun i => L.getD (L.length - 1 - i) 0) = L.reverse := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp at h₁
  simp [List.getElem_reverse, show L.length - 1 - i < L.length by omega]

theorem copyProg_exec {w : ℕ} {dst src : Arr} (hds : dst ≠ src) (L : List ℕ) (s : State)
    (hw : 1 < 2 ^ w) (hL : L.length < 2 ^ w) (hLw : ∀ x ∈ L, x < 2 ^ w) (hsrc : s.arrs src = L) :
    ∃ s' t, Exec w (copyProg dst src) s s' t ∧ t ≤ 6 + 12 * L.length ∧ Keeps [rI3] [dst] s s' ∧
      s'.arrs dst = L := by
  obtain ⟨s', t, hex, ht, hk, hd⟩ := mapProg_exec rI3 (.len src) dst src (.reg rI3) hds L.length
    id L s hw hL (fun st hst => len_eval (by rw [hst.2 src (by simp [Ne.symm hds])]; exact hsrc) hL)
    (fun st i hst hri hi => reg_eval hri (show i < 2 ^ w by omega)) (fun i hi => hi) hLw hsrc
  refine ⟨s', t, hex, ?_, hk, ?_⟩
  · simp only [Expr.cost] at ht; omega
  · rw [hd]; exact map_getD_self L

/-! ### The program -/

end GraphMinor.Compute.TwoPaths
