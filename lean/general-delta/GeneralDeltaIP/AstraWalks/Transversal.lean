import GeneralDeltaChallenges.AstraWalksTransversal
import GeneralDeltaIP.Paper5.Reward
import GeneralDeltaIP.Paper5.Cube

/-! # Section 14. Apply the absence polynomial argument and the group transversal. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical
open GroupOptimization.Positive.Local

variable {V K : Type} [Fintype V] [DecidableEq V] {L : Finset (Finset V)}
  {F : Finset V → ℝ} {d : ℕ}

theorem lowOn [CommRing K] [Nontrivial K] {f : Finset V → K} (h : On L d f) :
    Low L d f := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨P,bd,eq⟩ := cubeLow hg
  exact ⟨P,bd,fun X hx ↦ (eq X (mem_univ _)).trans (e X hx)⟩

theorem onePolynomial : OnePolynomial := by
  intro V _ _ L F h d
  constructor
  · intro K _ P deg first hit
    exact (lowOn (L := L) ⟨P,deg,fun _ _ ↦ rfl⟩).transversal ⟨h.union,h.inter⟩ h.empty
      h.sup first hit
  intro p _ f deg zero hit
  let P (X) := if f X = 0 then (1 : ZMod p) else 0
  exact (lowOn (L := L) (f := P) ⟨P,cubeMatch deg 0,fun _ _ ↦ rfl⟩).transversal
    ⟨h.union,h.inter⟩ h.empty h.sup (by simp [P,zero])
    (fun X hx pos ↦ ite_eq_right fun e ↦ not_le.mpr pos (hit X hx e))

theorem polynomialTransversal : PolynomialTransversal := by
  intro r q d prime inj
  by_cases pos : 1 ≤ r
  · exact primeTransversal r q d pos prime inj
  refine ⟨0,?_⟩
  intro V _ _ L F f _ _ hit
  refine ⟨∅,le_rfl,?_⟩
  intro X hx px
  obtain ⟨i,_⟩ := hit X hx px
  exact (pos (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))).elim

theorem primaryTest : PrimaryTest := by
  intro p D r q d hp prime
  let : Fact p.Prime := ⟨hp⟩
  let : ∀ i, NeZero (q i) := fun i ↦ ⟨(prime i).ne_zero⟩
  let H := ZMod p × ((i : Fin r) → ZMod (q i))
  obtain ⟨t,law⟩ := realHit (g := Fintype.card H) (d := max D (univ.sup d))
  refine ⟨t,?_⟩
  intro V _ _ L F a f h deg zero low rule
  have test : Degree (max D (univ.sup d)) (fun X ↦ (a X,fun i ↦ f i X)) :=
    (deg.weaken (le_max_left ..)).pair
      (multiDegree (f := f) fun i ↦ (low i).1.weaken ((le_sup (mem_univ i)).trans (le_max_right ..)))
  apply law (H := H) le_rfl h test
  intro X hx pos eq
  have same : ∀ i, f i X ≠ 0 := fun i ↦
    (congrFun (congrArg Prod.snd eq) i).trans_ne (low i).2
  exact one_ne_zero ((rule X hx pos same).symm.trans ((congrArg Prod.fst eq).trans zero))

end GroupOptimization.GeneralDeltaIP.AstraWalks
