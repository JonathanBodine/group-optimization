import GroupOptimization.Minimization.Batch
import GroupOptimization.Minimization.ExchangeBounds

/-!
# Additive bit growth for one full Schrijver iteration

A single denominator clears all the convex weights. Forming the next batch
multiplies this denominator by the denominators of fresh greedy coordinates,
the reciprocal displacement and the shares. Compression adds a further factor
from the column matrix and the selected inverse. The bit cost of these factors
is polynomial in n and the widths of the actual greedy coordinates at this step.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open Machine RationalTape SchrijverSFM

/-- The width increment at a pivot with greedy coordinates of size at most g. -/
def increase (n g : ℕ) :=
  ((n+1)*g + 1) + exchangeSize n g + (n*exchangeSize n g + 1) +
    scanExtra (n+1) (n+1+n) (g+3)

theorem growth_increase {Ω : Type*} {E : Env Ω} {a b : Ω → ℕ → ℕ}
    (ha : Growth E a) (hb : Growth E b) :
    Growth E (fun u B ↦ increase (a u B) (b u B)) := by
  have he := growth_exchange ha hb
  have h := ha.add (.const 1)
  exact ((((h.mul hb).add (.const 1)).add he).add ((ha.mul he).add (.const 1))).add
    (growth_extra h (h.add ha) (hb.add (.const 3)))

namespace Pack

variable {n k L M g : ℕ} {P : Pack n k} {f : ValueFunction n}

def Fits (P : Pack n k) (L : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D.size ≤ L ∧ ∀ j, Clears D (P.wt j)

theorem Fits.mono (h : P.Fits L) (hlt : L ≤ M) : P.Fits M := by
  obtain ⟨D, hd, hs, hc⟩ := h
  exact ⟨D, hd, hs.trans hlt, hc⟩

theorem start_fits (n) : (start n).Fits 1 := by
  refine ⟨1, Nat.one_pos, by simp, fun j ↦ ?_⟩
  simp only [start]
  split
  · exact Clears.one 1
  · exact Clears.zero 1

theorem Fits.size (h : P.Fits L) (hv : P.Valid) (j) :
    ratSize (P.wt j) ≤ 2*L + 1 := by
  obtain ⟨D, hd, hs, hc⟩ := h
  exact ((hc j).unit_size hd (hv.nonneg j) (hv.one_ge j)).trans (by omega)

theorem Fits.compress (h : P.Fits L) (hn : ∀ j, 0 ≤ P.wt j)
    (ht : ∀ j u, ratSize (greedy f (P.ord j) u) ≤ g) :
    (P.compress f).Fits (L + scanExtra (n+1) k (g+3)) := by
  obtain ⟨D, hd, hs, hc⟩ := h
  have ha : ∀ j i, ratSize (P.columns f j i) ≤ g+3 := by
    intro j i
    cases i using Fin.cases with
    | zero => simp [columns, augmented]
    | succ i =>
      simp only [columns, augmented, Fin.cons_succ]
      exact (ht j i).trans (Nat.le_add_right ..)
  obtain ⟨d, hd', hs', hc'⟩ := Frame.denominator ha hn hd hc
  exact ⟨d, hd', hs'.trans (Nat.add_le_add_right hs _), hc'⟩

variable {Q : State n} {p : Triple n} {e : Exchange n}

/-- Clearing the denominator of the selected displacement once suffices for
every slot of the batch, including the coordinate at the old order. -/
theorem Fits.batch (h : Q.Fits L)
    (ht : ∀ j, ratSize (greedy f (Q.ord j) p.t) ≤ g)
    (hi : ratSize e.delta⁻¹ ≤ M) (hs : ∀ v, ratSize (e.share v) ≤ M) :
    (Q.batch p e (Q.amount f p e)).Fits (L + ((n+1)*g + 1) + M + (n*M + 1)) := by
  obtain ⟨D, hd, hb, hc⟩ := h
  let y := fun j ↦ greedy f (Q.ord j) p.t
  let U := D * denominators y
  let W := U * (e.delta⁻¹).den
  let T := W * denominators e.share
  have hu : Clears U (point f Q.mix p.t) := by
    rw [point_eq]
    exact Clears.sum fun j _ ↦ (hc j).mul (denominator_clears y j)
  have hw (j) : Clears W (Q.wt j) :=
    (hc j).mono (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have ha : Clears W (Q.amount f p e) := by
    unfold amount
    split
    · exact hw _
    · rw [min_def]
      split
      · exact hw _
      · rw [div_eq_mul_inv]
        exact hu.neg.mul (show Clears (e.delta⁻¹).den e.delta⁻¹ from dvd_refl _)
  refine ⟨T, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd (denominator_pos y)) (e.delta⁻¹).pos)
    (denominator_pos e.share), ?_, ?_⟩
  · have hy : (denominators y).size ≤ (n+1)*g + 1 := denominator_size (by simp) ht
    have hz : (denominators e.share).size ≤ n*M + 1 := denominator_size (by simp) hs
    have hi' : (e.delta⁻¹).den.size ≤ M := by unfold ratSize at hi; omega
    have hul : U.size ≤ L + ((n+1)*g + 1) :=
      (Nat.size_mul_le ..).trans (Nat.add_le_add hb hy)
    have hwl : W.size ≤ L + ((n+1)*g + 1) + M :=
      (Nat.size_mul_le ..).trans (Nat.add_le_add hul hi')
    exact (Nat.size_mul_le ..).trans (Nat.add_le_add hwl hz)
  · intro j
    cases j using Fin.addCases with
    | left j =>
      simp only [Pack.batch, Fin.append_left]
      refine (Clears.sub (hw j) ?_).mono (dvd_mul_right ..)
      split
      · exact ha
      · exact Clears.zero _
    | right v =>
      simp only [Pack.batch, Fin.append_right]
      split
      · exact ha.mul (denominator_clears _ _)
      · exact Clears.zero _

/-- All the bounds needed here follow from the single greedy table used by
support reduction. It contains both the current and the moved orders. -/
theorem Fits.iterate (h : Q.Fits L)
    (hf : Submodular f) (hv : Q.Valid) (hp : Test Q f p.s p.t p.i)
    (ht : ∀ j u, ratSize (greedy f ((Q.raw hf p).ord j) u) ≤ g) :
    ((Q.raw hf p).compress f).Fits (L + increase n g) := by
  have ho : ∀ j u, ratSize (greedy f (Q.ord j) u) ≤ g := by
    intro j u
    simpa only [raw, Pack.batch, Fin.append_left] using ht (j.castAdd n) u
  have hm : ∀ v u, ratSize (greedy f (move (Q.ord p.i) p.s v) u) ≤ g := by
    intro v u
    simpa only [raw, Pack.batch, Fin.append_right, exchange_moved] using
      ht (v.natAdd (n+1)) u
  have he := exchange_size hf hp.2.2.2.1 (ho p.i) hm
  have hb := h.batch (p := p) (fun j ↦ ho j p.t) he.1 he.2
  have hc := hb.compress (raw_nonneg hf hv hp) ht
  exact hc.mono (by unfold increase; omega)

end Pack

end GroupOptimization.GroupSFM.Schrijver
