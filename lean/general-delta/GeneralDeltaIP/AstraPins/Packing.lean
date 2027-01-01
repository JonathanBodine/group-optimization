import GeneralDeltaIP.AstraPins.Word
import GeneralDeltaIP.PortLinks.Results

/-! # Lemma 18.3. The total packing bound follows from the cap and the number of words. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three.Region

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Gain.Reading Paper.S6

variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t m n u : ℕ}
    {P : Parts E p t} {B : (I × Fin 3) → Fin t → ℤ}

open Paper.S6.Signed Stable.Clause Pins

variable {c : ℕ} {g : Fin m ≃ ((I × Fin 3) ⊕ Empty)}
    {C : Fin c → Finset (Fin t)}

variable {r k D : ℕ} {T : Mat ℤ r n}
  {d : Fin n ≃ Labels E Empty}

theorem count (b : Formula P B) (h : Components (links B g) C)
    (cap : Cap.rho (rows P) ≤ D) :
    Packing (physical (links B g)) (D+c) := by
  choose q max using fun i ↦ maxPack (links B g) (C i)
  let x (i : Fin c) := Signed.eta (links B g) (C i) (q i)
  let e := ∑ i, (q i - x i)
  have pow : 2^e ∈ Cap.spectrum (rows P) := by
    rw [b g C q h max]
    exact ⟨e,le_rfl,rfl⟩
  have exp : e ≤ D := (Nat.lt_two_pow_self).le.trans
    (Cap.atMost_iff_spectrum.mp (Cap.rho_le_iff.mp cap) _ pow)
  have upper : (∑ i, q i) ≤ D + c := by
    calc
      _ ≤ ∑ i, (q i - x i + 1) := by
        apply sum_le_sum
        intro i _
        have : x i ≤ 1 := by unfold x Signed.eta; split <;> omega
        omega
      _ = e + c := by simp [sum_add_distrib,e]
      _ ≤ D + c := Nat.add_le_add_right exp _
  intro r U dis bad
  exact (Signed.packing (pack_sum h max) U dis bad).trans upper

theorem wing (a : Describes P B) (pr : Display.space (output P d) = Cap.rowSpace T)
    (one : T *ᵥ (1 : Fin n → ℤ) = 0) (lim : Gain.PackLimit T univ k)
    (cap : Cap.rho (Cap.rowSpace T) ≤ D) :
    Flow.WingFamily (D+k) n (Cap.rowSpace T) := by
  let e := (Fintype.equivFin ((I × Fin 3) ⊕ Empty)).symm
  obtain ⟨c,C,h⟩ := components (links B e)
  have bound := charge a h pr one lim
  have cp : Cap.rho (rows P) ≤ D := by
    have e : Display.space (output P d) = Replication.copies (rows P) d :=
      Paper.S6.Arity.Local.Splice.relabel _ d.symm
    rw [← pr,e,Replication.rho_copies d.surjective] at cap
    exact cap
  have pack : Packing (physical (links B e)) (D+k) := by
    intro l U dis bad
    exact (count (formula a) h cp U dis bad).trans (Nat.add_le_add_left bound _)
  rw [← pr]
  refine PortLinks.represent P 0 (links B e) e.symm d ?_ a.good (simple a e) pack
  intro i j
  have u := congrArg (fun M ↦ M i (e.symm j)) (chart a e)
  simpa [overQ] using u

end GroupOptimization.GeneralDeltaIP.Astra.Three.Region
