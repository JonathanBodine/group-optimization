import GeneralDeltaIP.AstraPins.Zone
import GeneralDeltaIP.AstraSystems.Atoms

/-! # Lemma 18.3. Disjoint binary kernel words from the link components. -/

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

variable {r k : ℕ} {T : Mat ℤ r n}
  {d : Fin n ≃ Labels E Empty}

theorem integer {x : Fin n → ℤ} :
    T *ᵥ x = 0 ↔ intVec ℚ x ∈ dual (Cap.rowSpace T) := by
  rw [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
  change _ ↔ overQ T *ᵥ _ = 0
  rw [Systems.cast_image]
  exact ⟨fun h ↦ by rw [h];ext;simp [intVec],fun h ↦
    funext fun j ↦ Int.cast_eq_zero (α := ℚ) |>.mp (congrFun h j)⟩

def token (V : Set (Fin n)) := V.indicator (1 : Fin n → ℤ)

theorem word (a : Describes P B) (h : Components (links B g) C)
    (pr : Display.space (output P d) = Cap.rowSpace T)
    (one : T *ᵥ (1 : Fin n → ℤ) = 0) (l : Fin c) :
    Gain.PositiveWord T univ (token (zone P C d l)) := by
  let V := zone P C d l
  refine ⟨fun _ bad ↦ (bad (mem_univ _)).elim,?_,?_,?_⟩
  · intro i
    by_cases y : i ∈ V
    · exact .inr (Set.indicator_of_mem y _)
    exact .inl (Set.indicator_of_notMem y _)
  · rw [integer,← pr,mem_dual,← Paper.S6.Arity.Local.Splice.annihilator]
    have he := integer.mp one
    rw [← pr,mem_dual,← Paper.S6.Arity.Local.Splice.annihilator] at he
    ext i
    have eq : output P d i ⬝ᵥ intVec ℚ (token V) =
        V.indicator (output P d i) ⬝ᵥ intVec ℚ (1 : Fin n → ℤ) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases y : j ∈ V <;> simp [token,intVec,y]
    refine eq.trans ?_
    rcases one_zone d a h l i with e|e
    · exact (congrArg (fun v ↦ dotProduct v (intVec ℚ (1 : Fin n → ℤ))) e).trans (congrFun he i)
    exact (congrArg (fun v ↦ dotProduct v (intVec ℚ (1 : Fin n → ℤ))) e).trans (zero_dotProduct _)
  intro z
  obtain ⟨j,hj⟩ := live d a h l
  simpa [token,hj] using congrFun z j

theorem charge (a : Describes P B) (h : Components (links B g) C)
    (pr : Display.space (output P d) = Cap.rowSpace T)
    (one : T *ᵥ (1 : Fin n → ℤ) = 0) (lim : Gain.PackLimit T univ k) :
    c ≤ k := by
  refine lim c _ (word a h pr one) ?_
  intro j
  by_cases t : ∃ i, j ∈ zone P C d i
  · obtain ⟨l,hl⟩ := t
    rw [sum_eq_single l]
    · simp [token,hl]
    · intro i _ ne
      exact Set.indicator_of_notMem (fun u ↦ ne (unique_zone d a h u hl)) _
    simp
  push Not at t
  simp [token,t]

end GroupOptimization.GeneralDeltaIP.Astra.Three.Region
