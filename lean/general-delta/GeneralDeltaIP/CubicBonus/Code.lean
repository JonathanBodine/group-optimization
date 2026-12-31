import GeneralDeltaChallenges.CubicBonus
import GroupOptimization.Tape.Tables
import GroupOptimization.Minimization.AppendArrays
import GeneralDeltaIP.OddLookup.Results

/-! # Computing the extension and the eleven coefficients on the arithmetic machine -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {D : Ω → Bits → Prop} {w : Ω → Bits → ℤ} {H : Ω → ℤ}

private theorem domain_code (bits : ∀ b, SP E (fun i ↦ .bit (decide (D i b))))
    (U : Finset Bits) : SP E (fun i ↦ .bit (decide (univ.filter (D i) = U))) := by
  have tests (S : Finset Bits) : SP E (fun i ↦ .bit (decide (∀ b ∈ S, D i b ↔ b ∈ U))) := by
    induction S using Finset.induction_on with
    | empty => exact ((Run.zeroQ E).eqQ (Run.zeroQ E)).iff fun _ ↦ by simp
    | @insert b S _ ih =>
      have single : SP E (fun i ↦ .bit (decide (D i b ↔ b ∈ U))) := by
        by_cases h : b ∈ U
        · exact (bits b).iff fun _ ↦ by simp [h]
        exact (bits b).neg.iff fun _ ↦ by simp [h]
      exact (single.conj ih).iff fun _ ↦ by simp
  exact (tests univ).iff fun i ↦ by simp [Finset.ext_iff]

private theorem max_code {g : Ω → Bits → ℤ} (entry : ∀ b, SP E (fun i ↦ .rat (g i b)))
    (S : Finset Bits) (ne : S.Nonempty) : SP E (fun i ↦ .rat (S.sup' ne (g i) : ℤ)) := by
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert b S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact (entry b).congr fun _ ↦ by simp
    exact ((entry b).maxQ (ih hs)).congr fun _ ↦ by simp [sup'_insert hs]

theorem extend_code (bits : ∀ b, SP E (fun i ↦ .bit (decide (D i b))))
    (data : ∀ b, SP E (fun i ↦ .rat (w i b))) (penalty : SP E (fun i ↦ .rat (H i)))
    (t : Bits) : SP E (fun i ↦ .rat (extend (D i) (w i) (H i) t)) := by
  let g := fun i b ↦ w i b - H i * hamming t b
  have entry (b) : SP E (fun i ↦ .rat (g i b)) :=
    ((data b).subQ (penalty.mulQ (OddPivot.constant E (hamming t b)))).congr
      fun _ ↦ by simp [g]
  let body := fun (S : Finset Bits) i ↦ Value.rat
    ((if h : S.Nonempty then S.sup' h (g i) else 0) : ℤ)
  refine Run.finiteBranch (key := fun i ↦ univ.filter (D i)) (body := body)
    (domain_code bits) ?_
  intro S
  by_cases h : S.Nonempty
  · exact (max_code entry S h).congr fun _ ↦ by simp [body, h]
  exact (Run.zeroQ E).congr fun _ ↦ by simp [body, h]

private def Known (E : Env Ω) (a : Ω → ℤ) := SP E (fun i ↦ .rat (a i))

variable {a b : Ω → ℤ}

private theorem Known.plus (ha : Known E a) (hb : Known E b) : Known E (fun i ↦ a i + b i) :=
  (Run.addQ ha hb).congr fun _ ↦ by simp

private theorem Known.minus (ha : Known E a) (hb : Known E b) : Known E (fun i ↦ a i - b i) :=
  (Run.subQ ha hb).congr fun _ ↦ by simp

private theorem Known.pos (ha : Known E a) : Known E (fun i ↦ max (a i) 0) :=
  (Run.maxQ ha (Run.zeroQ E)).congr fun _ ↦ by simp

private theorem Known.neg (ha : Known E a) : Known E (fun i ↦ max (-a i) 0) :=
  ((Run.negQ ha).maxQ (Run.zeroQ E)).congr fun _ ↦ by simp

theorem coeff_code {q : Ω → Bits → ℤ} (data : ∀ b, SP E (fun i ↦ .rat (q i b))) :
    SP E (fun i ↦ .rat (offset (q i))) ∧ ∀ j, SP E (fun i ↦ .rat (weights (q i) j)) := by
  have k (b) : Known E (fun i ↦ q i b) := data b
  have top : Known E (fun i ↦ triple (q i)) := by
    unfold triple
    repeat' first | apply Known.minus | apply Known.plus | apply k
  have low : Known E (fun i ↦ down (q i)) := top.neg
  have one (j : Fin 3) : Known E (fun i ↦ linear (q i) j) :=
    ((k _).minus (k _)).plus low
  have two (j l : Fin 3) : Known E (fun i ↦ pair (q i) j l) :=
    ((((k _).plus (k _)).minus (k _)).minus (k _)).minus low
  constructor
  · exact ((((k _).minus low).minus (one 0).neg).minus (one 1).neg).minus (one 2).neg
  intro j
  fin_cases j
  · exact (one 0).pos
  · exact (one 0).neg
  · exact (one 1).pos
  · exact (one 1).neg
  · exact (one 2).pos
  · exact (one 2).neg
  · exact two 0 1
  · exact two 0 2
  · exact two 1 2
  · exact top.pos
  · exact low

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic
