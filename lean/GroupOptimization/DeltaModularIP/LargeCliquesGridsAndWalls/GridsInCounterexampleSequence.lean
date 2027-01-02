import GroupOptimization.DeltaModularIP.GeelenGerardsWhittle.StructureTheorem
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.SmallSidesForceLargeBranchWidth

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

/-- Projection ranks determine a binary space. A nonzero vector has a nonzero
counterpart supported on a subset of its support. If that subset is proper,
both the counterpart and the difference are handled on smaller supports. -/
private theorem gridsInCounterexampleSequence_aux_binary {E : Type} [Fintype E]
    (U V : Submodule (ZMod 2) (E → ZMod 2))
    (ranks : ∀ S, finrank (ZMod 2) (Binary.project U S) =
      finrank (ZMod 2) (Binary.project V S)) : U = V := by
  classical
  have full (A : Submodule (ZMod 2) (E → ZMod 2)) :
      finrank (ZMod 2) (Binary.project A Set.univ) = finrank (ZMod 2) A :=
    (Submodule.equivMapOfInjective (Binary.restrictCoords (ZMod 2) Set.univ)
      (fun _ _ h ↦ funext fun i ↦ congrFun h ⟨i, trivial⟩) A).finrank_eq.symm
  have dim := ranks Set.univ
  rw [full, full] at dim
  suffices sub : U ≤ V from Submodule.eq_of_le_of_finrank_eq sub dim
  intro x hx
  generalize hn : (support x).ncard = n
  induction n using Nat.strong_induction_on generalizing x U V with
  | ind n ih =>
    by_cases h : x = 0
    · rw [h]; exact V.zero_mem
    let r := Binary.restrictCoords (ZMod 2) (support x)ᶜ
    have positive : 0 < finrank (ZMod 2) ↥(U ⊓ LinearMap.ker r) := by
      apply Nat.pos_of_ne_zero
      intro nogood
      have bot := Submodule.finrank_eq_zero.mp nogood
      have mem : x ∈ U ⊓ LinearMap.ker r :=
        ⟨hx, LinearMap.mem_ker.mpr (funext fun i ↦ not_ne_iff.mp i.property)⟩
      rw [bot] at mem
      exact h mem
    have equal := ranks (support x)ᶜ
    change finrank (ZMod 2) (U.map r) = finrank (ZMod 2) (V.map r) at equal
    have pos : 0 < finrank (ZMod 2) ↥(V ⊓ LinearMap.ker r) := by
      have hu := Binary.finrank_map_add_finrank_inf_ker U r
      have hv := Binary.finrank_map_add_finrank_inf_ker V r
      omega
    have nb : V ⊓ LinearMap.ker r ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at pos
      omega
    obtain ⟨y, hy, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
    have sub : support y ⊆ support x := fun i hi hn ↦
      hi (congrFun (LinearMap.mem_ker.mp hy.2) ⟨i,fun h ↦ h hn⟩)
    have one : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
    have same (i : E) (hi : i ∈ support y) : x i = y i := one _ _ (sub hi) hi
    by_cases eq : support x ⊆ support y
    · have : x = y := by
        funext i
        by_cases hi : i ∈ support y
        · exact same i hi
        exact (not_ne_iff.mp (mt (@eq i) hi)).trans (not_ne_iff.mp hi).symm
      exact this.symm ▸ hy.1
    have small : (support y).ncard < n := hn ▸ Set.ncard_lt_ncard ⟨sub,eq⟩
    have yu : y ∈ U := ih _ small V U (fun S ↦ (ranks S).symm) dim.symm hy.1 rfl
    have smaller : support (x-y) ⊂ support x := by
      constructor
      · intro i hi h
        have hy0 : y i = 0 := Classical.byContradiction fun a ↦ sub (show i ∈ support y from a) h
        exact hi (sub_eq_zero.mpr (h.trans hy0.symm))
      intro all
      apply ne
      exact funext fun i ↦ by
        by_contra hi
        exact all (sub (show i ∈ support y from hi)) (sub_eq_zero.mpr (same i hi))
    have dv : x-y ∈ V := ih _ (hn ▸ Set.ncard_lt_ncard smaller) U V ranks dim (U.sub_mem hx yu) rfl
    simpa only [sub_add_cancel] using V.add_mem dv hy.1

/-- Corollary 7.14 (Grids in a counterexample sequence). With one small-shore
bound and diverging ground set sizes, all sufficiently late terms have the
cut space of each prescribed grid as a minor, up to relabeling. -/
theorem gridsInCounterexampleSequence {E : ℕ → Type} [∀ i, Fintype (E i)]
    (V : ∀ i, BinarySpace (E i)) (hE : Tendsto (fun i ↦ Nat.card (E i)) atTop atTop)
    (s : ℕ → ℕ) (hs : Monotone s) (hS : ∀ i, SmallSides (V i) s)
    (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ i in atTop, CoordinateMinor (V i) (gridCut m) := by
  obtain ⟨w, bound⟩ := geelenGerardsWhittle (ZMod 2) (m + 2) (by omega)
  filter_upwards [hE.eventually (eventually_ge_atTop (3 * s w + 2))] with i hi
  have large : w ≤ branchWidth (V i) := by
    by_contra! low
    have := smallSidesForceLargeBranchWidth (V i) (by omega) s hs (hS i) w low.le
    omega
  obtain ⟨W,minor,ranks⟩ := bound _ (V i) large
  have eq := gridsInCounterexampleSequence_aux_binary W (gridCut (m + 2 + 1)) ranks
  rw [eq] at minor
  have grid : HasMinor (V i) (Grid.gradient (m + 2)) :=
    (coordinateMinor_iff_hasMinor _ _).mp minor
  exact (coordinateMinor_iff_hasMinor _ _).mpr
    (grid.trans (Grid.gradient_minor (m := m - 1) (by omega)))

end GroupOptimization.DeltaModularIP
end
