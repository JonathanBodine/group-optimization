import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.GroupEquationsAsPolynomialTests
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.TransversalsForPolynomialTests
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

/-!
# Section 15. Stable sets and two-variable systems with group-valued tables
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

/-! ## Statements in paper order -/

open SignedCycles MvPolynomial in
private theorem blockingPositiveSets_aux_indicator [Fintype E] [DecidableEq E]
    (J : Finset E) (f : Finset E → G)
    (hf : ∀ X Y, (∀ i ∈ J, (i ∈ X) = (i ∈ Y)) → f X = f Y) (a : G) (p : ℕ) [Fact p.Prime] :
    ∃ P : MvPolynomial E (ZMod p), P.totalDegree ≤ J.card ∧
      ∀ S, test P S = if f S = a then 1 else 0 := by
  obtain ⟨w, hw, he⟩ := Shared.PolyHit.localDegree J
    (fun S ↦ if f S = a then (1 : ZMod p) else 0) le_rfl
    (fun S T h ↦ by dsimp; rw [hf S T (fun i hi ↦ propext (h i hi))])
  refine ⟨∑ U : Finset E, C (w U) * ∏ i ∈ U, X i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro U _
    rcases le_or_gt U.card J.card with h | h
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      apply (totalDegree_finsetProd _ _).trans
      simpa [totalDegree_X] using h
    · simp [hw U h]
  · intro S
    have hprod (U : Finset E) :
        (∏ i ∈ U, if i ∈ S then (1 : ZMod p) else 0) = if U ⊆ S then 1 else 0 := by
      split
      next h => exact Finset.prod_eq_one fun i hi ↦ ite_eq_left_iff.mpr (by simp [h hi])
      next h =>
        obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
        exact Finset.prod_eq_zero hi (by simp [hn])
    have eq : Finset.univ.filter (fun U ↦ U ⊆ S) = S.powerset := by ext; simp
    refine Eq.trans ?_ (he S).symm
    simp only [test, map_sum, map_mul, eval_C, map_prod, eval_X, hprod, mul_ite, mul_one,
      mul_zero, ← Finset.sum_filter, eq, Shared.PolyHit.evaluate]

open SignedCycles in
private theorem blockingPositiveSets_aux_bound (m ν : ℕ) (hm : m ≠ 0) :
    ∃ b : ℕ, ∀ {E G : Type} [Fintype E] [DecidableEq E] [AddCommGroup G] [Fintype G],
      Fintype.card G = m → ∀ ψ : Finset E → G, AritySum ν (fun e X ↦ e ∈ X) ψ →
      ∀ L 𝔉, Transversal.Reward L 𝔉 → (∀ X ∈ L, 0 < 𝔉 X → ψ X ≠ ψ ∅) → τ L 𝔉 ≤ b := by
  let A := {p : ℕ // p.Prime ∧ p ∣ m}
  let _ : Fintype A := Fintype.ofInjective
    (fun p : A ↦ (⟨p.val, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
      p.property.2)⟩ : Fin (m+1))) fun _ _ he ↦ Subtype.ext (congrArg Fin.val he)
  let e := (Fintype.equivFin A).symm
  let p := fun i ↦ (e i).val
  let d := fun i ↦ ν * m * (p i ^ m.factorization (p i) - 1)
  obtain ⟨b, hb⟩ := transversalsForPolynomialTests p d (fun i ↦ (e i).property.1)
    (fun _ _ he ↦ e.injective (Subtype.ext he))
  refine ⟨b, ?_⟩
  rintro E G _ _ _ _ hcard ψ ⟨l, f, he, hf⟩ L 𝔉 hL hpos
  have ht : GroupTests L ψ (ψ ∅) ν := by
    have H := (groupEquationsAsPolynomialTests L 𝔉 hL (ψ ∅) l ν f (by
      intro j a q hq _
      let _ : Fact q.Prime := ⟨hq⟩
      obtain ⟨J, hJ, hj⟩ := hf j
      obtain ⟨P, hP, hP'⟩ := blockingPositiveSets_aux_indicator J (f j) hj a q
      exact ⟨P, hP.trans hJ, fun S _ ↦ hP' S⟩)).1
    have heq : ψ = fun X ↦ ∑ i, f i X := funext he
    rw [← heq] at H
    exact H
  unfold GroupTests at ht
  rw [hcard] at ht
  obtain ⟨I, hI, eq⟩ := ht
  apply hb L 𝔉 (fun i ↦ I (e i)) hL
  · intro i
    refine ⟨(hI (e i)).1, ?_⟩
    rw [(eq ∅ hL.empty).mp rfl]
    let _ : Fact (e i).val.Prime := ⟨(e i).property.1⟩
    exact one_ne_zero
  · intro X hX hp
    by_contra! hn
    apply hpos X hX hp
    apply (eq X hX).mpr
    intro q
    obtain ⟨i, rfl⟩ := e.surjective q
    exact ((hI (e i)).2 X hX).resolve_left (hn i)

/-- Lemma 15.1 (Blocking positive sets by few elements). If no positive member of
the ring family has the empty label, a bounded set meets all positive members.
If all nonempty subsets change the label, the same bound applies to |E|. -/
theorem blockingPositiveSets (g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ c : ℕ, ∀ {E G : Type} [Fintype E] [AddCommGroup G] [Fintype G],
      Fintype.card G ≤ g → ∀ ψ : Finset E → G, AritySum ν (fun e X ↦ e ∈ X) ψ →
      BlocksPositiveSets ψ c ∧
      ((∀ X : Finset E, X.Nonempty → ψ X ≠ ψ ∅) → Fintype.card E ≤ c) := by
  choose t ht using fun m : Fin g ↦ blockingPositiveSets_aux_bound (m.val + 1) ν
    (by omega)
  obtain ⟨c, hc⟩ := Finite.exists_le t
  refine ⟨c, ?_⟩
  intro E G _ _ _ hm ψ hψ
  let i : Fin g := ⟨Fintype.card G - 1, by have := Fintype.card_pos (α := G); omega⟩
  have hcard : Fintype.card G = i.val + 1 := by
    have := Fintype.card_pos (α := G)
    dsimp [i]
    omega
  have main : BlocksPositiveSets ψ c := by
    intro L 𝔉 hL hp
    change Transversal.Reward L.toFinset 𝔉 at hL
    have hb := ht i hcard ψ hψ L.toFinset 𝔉 hL fun X hX ↦ hp X (Set.mem_toFinset.mp hX)
    have hu : Positive.Meets L.toFinset 𝔉 Finset.univ := by
      intro X _ hx
      rw [Finset.inter_univ]
      exact Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h, hL.zero] at hx
    obtain ⟨J, hJ, meet⟩ := Nat.sInf_mem
      (s := {k | ∃ T : Finset E, T.card = k ∧ Positive.Meets L.toFinset 𝔉 T}) ⟨_, _, rfl, hu⟩
    exact ⟨J, hJ.trans_le (hb.trans (hc i)), meet⟩
  refine ⟨main, fun h ↦ ?_⟩
  obtain ⟨J, hJ, meet⟩ := main Set.univ (fun X ↦ X.card) (by
    refine ⟨by simp [Positive.RingFamily], by simp, ?_, by simp⟩
    intro X Y _ _
    simp only [Pi.neg_apply, ← neg_add, neg_le_neg_iff]
    exact_mod_cast (Finset.card_inter_add_card_union X Y).symm.le)
    (fun X _ hx ↦ h X (Finset.card_pos.mp (by exact_mod_cast hx)))
  have hu : J = Finset.univ := Finset.eq_univ_of_forall fun e ↦ by
    obtain ⟨u, hu⟩ := meet {e} (by simp) (by simp)
    obtain ⟨he, hj⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_singleton.mp he ▸ hj
  simpa [hu] using hJ

end GroupOptimization.DeltaModularIP.StableBox
end
