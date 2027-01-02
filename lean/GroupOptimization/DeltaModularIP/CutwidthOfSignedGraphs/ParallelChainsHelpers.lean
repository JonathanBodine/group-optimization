import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.AlternatingEulerToursHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

variable {H' : SignedGraph V E} {a q b : ℕ}

open Shared.Flow GainGraphs
open private Shared.Flow.Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

variable {C : (underlying H').ConnectedComponent}

variable {C : (underlying H').ConnectedComponent}

open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

section

omit [Fintype V] [Fintype E]

variable {j m n : ℕ}

def parallelChains_aux_val (τ : EulerTour H' C) (v : V) (x : Fin τ.n) :=
  if v = τ.v x then (τ.d x : ℤ) else 0

def parallelChains_aux_seg {n} (x y : Fin n) := Ioc (min x y) (max x y)

theorem parallelChains_aux_flow (τ : EulerTour H' C) (v : V)
    {o : ℤˣ} {x y : Fin τ.n} (h : Before o x y) :
    ∑ i ∈ parallelChains_aux_seg x y, H'.incidence v (τ.e i) =
      (o : ℤ) * parallelChains_aux_val τ v x - (o : ℤ) * parallelChains_aux_val τ v y := by
  have seq (i j) (le : i ≤ j) := alternatingEulerTours_aux_sum τ v i j le
  simp only [sum_map] at seq
  rcases Int.units_eq_one_or o with ho|ho
  · simp [Before,ho] at h
    simpa [parallelChains_aux_seg,min_eq_left h.le,max_eq_right h.le,ho,parallelChains_aux_val]
      using seq x y h.le
  simp [Before,ho] at h
  simp [parallelChains_aux_seg,min_eq_right h.le,max_eq_left h.le,ho,parallelChains_aux_val,seq y x h.le]
  split_ifs <;> abel

theorem parallelChains_aux_sign (τ : EulerTour H' C) {S T o o' x y}
    (h : Compatible τ S T o o') (c : Contact τ S T x y) (v : V) :
    (o : ℤ) * parallelChains_aux_val τ v x = (o' : ℤ) * parallelChains_aux_val τ v y := by
  have hh := congrArg Units.val (h.1 x y c)
  simp only [Units.val_mul] at hh
  simp only [parallelChains_aux_val,c.2.2.2]
  split <;> simp [hh]

omit [DecidableEq V] in
theorem parallelChains_aux_orient (τ : EulerTour H' C) {𝓣} (ho : Orderly τ 𝓣)
    {T : Fin (j+1) → Set (Fin τ.n)} (hT : ∀ i, T i ∈ 𝓣) (z : Chain τ T) :
    ∃ o : Fin (j+1) → ℤˣ, o 0 = 1 ∧ ∀ i : Fin j,
      Compatible τ (T i.castSucc) (T i.succ) (o i.castSucc) (o i.succ) := by
  choose f hf using fun i : Fin j ↦ fun a ↦
    (ho _ (hT _) _ (hT _) (z.distinct i)).2 a ⟨_,_,z.link i⟩
  let o : Fin (j+1) → ℤˣ := Fin.induction 1 (fun i s ↦ f i s)
  exact ⟨o,rfl,fun i ↦ by simp only [o,Fin.induction_succ]; apply hf⟩

end
end GroupOptimization.DeltaModularIP
end
