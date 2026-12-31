import GeneralDeltaIP.Atoms.Results
import GeneralDeltaIP.OppositeSupply.Extract
import GeneralDeltaIP.OppositeSupply.Round

/-! # Producing opposite atoms of value zero

Round the perturbation in the full kernel before splitting into
conformal atoms. Count opposite traces avoiding the boundary and keep
the atoms of value zero, preserving the unit load on original positions.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain OppositeSupply

theorem oppositeSupply : OppositeSupply := by
  intro N n e d C k D R B hd center sealed cap σ t balanced root I _ f w work trace nn load
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp, ?_⟩
    rw [sum_eq_zero (f := w) (fun i _ ↦ (empty.false i).elim)]
    positivity
  | inr nonempty =>
    obtain ⟨i⟩ := nonempty
    obtain ⟨p, _, hp, _⟩ := root.positions
    have inside : σ p ∈ R := by
      by_contra off
      have eq : f i (σ p) = t p := congrFun (trace i) p
      exact zero_ne_one (((work i).on _ off).symm.trans (eq.trans hp))
    obtain ⟨u, ker, bits, close, boundary⟩ :=
      round_center hd center sealed.1 f w work trace nn load
    obtain ⟨m, a, atoms, total, mass, fit⟩ := atomization D.E D.tu u ker
    have pos (j b) : 0 ≤ a j (D.π b) := by
      simpa [min_eq_left (bits b).1] using (fit j (D.π b)).1
    have unit (b) : ∑ j, a j (D.π b) ≤ 1 := (total _).trans_le (bits b).2
    obtain ⟨l, g, good, bound, size⟩ := extract (t := t) sealed cap
      ⟨p, inside, by simp [hp]⟩ a atoms pos unit
    refine ⟨l, g, good, bound, ?_⟩
    have count := rootCount a σ B t ((C : ℝ) + 1) ((∑ i, w i) / d) root
      (by positivity) (fun j r ↦ (atoms j).unit (σ r))
      (fun j ↦ balanced _ (atoms j).ker)
      (fun b ↦ by rw [mass, total])
      (fun j ↦ by rw [total]; exact close j)
      (fun b hb ↦ by rw [mass, Int.cast_abs]; exact boundary b hb)
    have le : ((opposite a σ B t).card : ℝ) ≤ (k : ℝ) + l := by exact_mod_cast size
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (d : ℝ))]
    linarith

end GroupOptimization.GeneralDeltaIP.Packing
