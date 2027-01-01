import GeneralDeltaChallenges.AstraRegularTraces
import GeneralDeltaIP.TerminalWitness.Results
import GeneralDeltaIP.RouteLargest.Results
import GeneralDeltaIP.TerminalResult.Core
import GeneralDeltaIP.TerminalBranch.Weak
import GeneralDeltaIP.TerminalBlock.Results
import GeneralDeltaIP.Paper3.KpChargePartition

/-! # Local arguments for graphic frames in Appendix C -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Relations Block Terminal Routing Function
open scoped Classical

theorem traceLines : TraceLines := by
  intro K _ _ E _ m B F comp f g hf hg
  obtain ⟨_,⟨x,hx,rfl⟩,fx⟩ := hf
  obtain ⟨_,⟨y,hy,rfl⟩,gy⟩ := hg
  obtain ⟨z,hz,fz,gz⟩ := Clique.together _ _ comp (f.comp m) (g.comp m)
    ⟨x,hx,fx⟩ ⟨y,hy,gy⟩
  obtain ⟨hb,hs⟩ := Pair.mem_onSet.mp hz.1
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨support z,hs,m z,hb,?_,one _ fz,one _ gz⟩
  rw [lin_columns]
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨⟨z,mem_only.mpr Set.Subset.rfl,rfl⟩,hb⟩))
  rintro _ ⟨⟨v,hv,rfl⟩,h⟩
  by_cases zero : v = 0
  · rw [zero,map_zero]
    exact Submodule.zero_mem _
  have ss := mem_only.mp hv
  have same := hz.2.2 v (Pair.mem_onSet.mpr ⟨h,ss.trans hs⟩) zero ss
  rw [bits_equal (Set.Subset.antisymm ss same)]
  exact Submodule.mem_span_singleton_self _

theorem enclosures : Enclosures := by
  refine ⟨hitBound, corner, lowUnion, largest, ?_⟩
  intro V I _ _ G C Z A B v independent best greatest out X Y enc
  have fresh : v ∉ Z := fun h ↦ out (best.1.2.1 h)
  by_contra! smaller
  rw [Set.ncard_insert_of_notMem fresh] at smaller
  obtain ⟨inX,sub⟩ := Set.insert_subset_iff.mp enc.2.1
  have other : Least G C Z X Y :=
    ⟨⟨enc.1,sub,enc.2.2⟩,fun P Q h ↦ (Nat.le_of_lt_succ smaller).trans (independent P Q h)⟩
  exact out (greatest X Y other inX)

theorem oddCells : OddCells := by
  intro K _ _ _ M V _ _ S Q t h sketch bound
  have place (z : Bits (M ⊕ V)) (bits : support z ⊆ free S h ∪ roots M V)
      (par : (∑ i, z i) = 0) (high : 3 ≤ wt z) :
      ∃ g, Rooted S h g ∧ 4 ≤ wt (collapse g z) := by
    obtain ⟨J,marks,size⟩ := Set.exists_subset_card_eq (show 3 ≤ (support z).ncard from high)
    obtain ⟨g,p⟩ := parityCells _ _ _ _ _ (makeBoard S Q t h sketch bound z J marks size bits)
    refine ⟨g,toRoots S Q t h sketch z J g p,?_⟩
    have low := size.symm.trans_le p.odd
    have eq := Paper.S3.Kp.Charge.collapse_dot g z (fun _ ↦ 1)
    have sum : (∑ i, collapse g z i) = 0 := by
      simpa [dotProduct, par] using eq
    rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq] at sum
    by_contra! bad
    have three : wt (collapse g z) = 3 := by omega
    unfold wt at three
    rw [three] at sum
    exact (by decide : (↑(3:ℕ) : ZMod 2) ≠ 0) sum
  refine ⟨place, ?_⟩
  intro pub x hx tr
  by_contra! high
  have bits : support (h x) ⊆ free S h ∪ roots M V := by
    intro v hv
    by_cases root : v ∈ roots M V
    · exact .inr root
    exact .inl ⟨(support_whole sketch hx hv).resolve_right root,root⟩
  have par : parity Set.univ (h x) = 0 := LinearMap.mem_ker.mp (sketch.parity pub hx)
  obtain ⟨g,root,many⟩ := place (h x) bits (by simpa [parity] using par) high
  exact obstruct S Q t h sketch pub x hx g ⟨root.restrictTo sketch hx,by omega⟩
    (tr.mono (Set.insert_subset_insert (fun _ hu ↦ hu.1)))

theorem tripleReduction : TripleReduction := by
  intro K _ _ _ M _ S Q t pub tr weak
  apply weakDraw (rk (whole S Q)) _ S Q t le_rfl pub tr weak
  intro K _ _ _ M _ S Q t _
  exact ambient S Q t

end GroupOptimization.GeneralDeltaIP.Astra.Regular
