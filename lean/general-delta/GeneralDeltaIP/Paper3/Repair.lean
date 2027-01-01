import GeneralDeltaChallenges.Paper3Repair
import GeneralDeltaIP.RepairDisplay.Results
import GeneralDeltaIP.RepairRank.Results
import GeneralDeltaIP.RepairMatrix.Results
import GeneralDeltaIP.GroupLiteral.Basic

/-! # The four simultaneous bounds of Lemma 3.13 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations PairRepair Module
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M]

/-- Extending evenness from V to the whole ambient space costs at most
one more rank and does not change the graph on V. -/
theorem enforce_parity (V : Space E) (f g : Bits E →ₗ[ZMod 2] Bits M)
    (h : ∀ x ∈ V, ∑ i, g x i = 0) :
    ∃ g' : Bits E →ₗ[ZMod 2] Bits M, (∀ x, ∑ i, g' x i = 0) ∧
      (∀ x ∈ V, g' x = g x) ∧
      finrank (ZMod 2) (LinearMap.range (f-g')) ≤
        finrank (ZMod 2) (LinearMap.range (f-g)) + 1 := by
  cases isEmpty_or_nonempty M with
  | inl hM => exact ⟨g, by simp, fun _ _ ↦ rfl, Nat.le_succ _⟩
  | inr hM =>
    obtain ⟨m⟩ := hM
    let a := parity (Set.univ : Set M)
    let w : Bits M := Pi.single m 1
    let u := (a.comp g).smulRight w
    refine ⟨g - u, ?_, ?_, ?_⟩
    · intro x
      have eq : a w = 1 := by simp [a, w, parity_single]
      have hz : a ((g - u) x) = 0 := by
        change a (g x - a (g x) • w) = 0
        rw [map_sub, map_smul, eq, smul_eq_mul, mul_one, sub_self]
      simpa [a, parity] using hz
    · intro x hx
      have hz : a (g x) = 0 := by simpa [a, parity] using h x hx
      change g x - a (g x) • w = g x
      rw [hz, zero_smul, sub_zero]
    · let S := Submodule.span (ZMod 2) {w}
      let T := LinearMap.range (f-g)
      have sub : LinearMap.range (f - (g-u)) ≤ T ⊔ S := by
        rintro _ ⟨x, rfl⟩
        rw [sub_sub_eq_add_sub, add_sub_right_comm, LinearMap.add_apply]
        exact Submodule.mem_sup.mpr ⟨_, ⟨x,rfl⟩, _, S.smul_mem (a (g x))
          (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
      have hs : finrank (ZMod 2) S = 1 := finrank_span_singleton
        (show w ≠ 0 from fun hw ↦ (show (1 : ZMod 2) ≠ 0 from one_ne_zero) (by simpa [w] using congrFun hw m))
      refine (Submodule.finrank_mono sub).trans ?_
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq T S
      change finrank (ZMod 2) ↥(T ⊔ S) ≤ finrank (ZMod 2) T + 1
      omega

theorem simultaneousRepair : SimultaneousRepair := by
  intro k
  let h := repairCost (3*k)
  refine ⟨2*h + 1, ?_⟩
  intro E M _ _ U f even alt
  have marksEven : EvenMarks (display U f) := by
    intro x hx
    obtain ⟨hu, hm⟩ := ((displaySpec U f).2.2.2 x).mp hx
    change ∑ i, marks E M x i = 0
    rw [hm]
    exact even _ hu
  have rep : DisplayRepair U f h := by
    rcases alt with hs | ht
    · refine extract U f h (evenRepair _ (3*k) marksEven ?_)
      intro L hl hthree
      obtain ⟨B, hb, hc, _⟩ := threeCharts L _ hthree
      exact hs L hl B hb.1 (fun i ↦ ⟨(hb.2 i).1, hc i⟩)
    exact displayBound U f k marksEven ((matrixTables _ k).mpr ht)
  obtain ⟨V, g, hm, hd, hu, hk, hr⟩ := rep
  obtain ⟨g', hE, ha, hR⟩ := enforce_parity V f g hm.1
  have eq : display V g' = display V g := by
    ext x
    rw [(displaySpec V g').2.2.2 x, (displaySpec V g).2.2.2 x]
    exact and_congr_right fun hx ↦ by rw [ha _ hx]
  have he : V ⊓ LinearMap.ker g' = V ⊓ LinearMap.ker g := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    exact and_congr_right fun hx ↦ by rw [ha _ hx]
  refine ⟨V, g', hE, by omega, ?_, by omega, ?_, ?_⟩
  · rw [he]
    omega
  · rw [eq]
    omega
  intro x hx
  rw [ha _ hx.1]
  exact hm.2 x hx

end GroupOptimization.GeneralDeltaIP.Paper.S3
