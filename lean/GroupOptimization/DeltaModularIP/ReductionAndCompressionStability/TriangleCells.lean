import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ClearingDecompositionHelpers
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.TriangleCellsHelpers
import GroupOptimization.DeltaModularIP.Shared.Terminal.Align

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Lemma B.14 (Triangle cells). Here E indexes the columns (I in the paper), C indexes
the parents, and I indexes the refining cells (𝒞 in the paper). If the parent spans are
independent modulo the public space and all their sublists have pair-generated public
traces, a frame with small cells embeds the columns and extends the public identification. -/
theorem triangleCells {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype E] [Fintype C] [Fintype T] (x : E → W) (p : E → C)
    (ι : evenSpace T →ₗ[ZMod 2] W) (inj : Injective ι) (large : 4 ≤ Nat.card T)
    (independent : iSupIndep fun c ↦
      (Submodule.span (ZMod 2) (x '' block p c)).map (LinearMap.range ι).mkQ)
    (pairs : PairGenerated x p ι) :
    ∃ (Θ I : Type) (_ : Fintype Θ) (_ : Fintype I) (includeT : T ↪ Θ)
      (F : GraphicFrame E Θ I), (∀ e f, F.cell e = F.cell f → p e = p f) ∧
      CellEmbedding x ι includeT F ∧ F.SmallCells := by
  let m := Terminal.combination x
  let B := LinearMap.range ι
  let A := B.comap m
  let f := (evenSpace T).subtype.comp (ι.leftInverse.comp m)
  have identify (v) (z : evenSpace T) : v ∈ A ∧ f v = z.val ↔ m v = ι z := by
    have readout (u : evenSpace T) (hu : ι u = m v) : f v = u.val := by
      change (ι.leftInverse (m v)).val = _
      rw [← hu, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
    constructor
    · rintro ⟨⟨u, hu⟩, eq⟩
      rw [← hu, show u = z from Subtype.ext ((readout u hu).symm.trans eq)]
    exact fun eq ↦ ⟨⟨z, eq.symm⟩, readout _ eq.symm⟩
  have span (S : Set E) : Submodule.span (ZMod 2) (x '' S) = (Terminal.only S).map m := by
    simpa only [m, Terminal.combination_single, Terminal.lin] using Terminal.lin_columns m S
  have ind : Clique.Independent A p := by
    intro S v hv
    let y := fun c ↦ (block p c).indicator v
    let q := B.mkQ.comp m
    have each (c) : q (y c) ∈ (Submodule.span (ZMod 2) (x '' block p c)).map B.mkQ := by
      rw [span]
      exact ⟨_, ⟨_, Terminal.mem_only.mpr Set.support_indicator_subset, rfl⟩, rfl⟩
    have sum : ∑ c, q (y c) = 0 := by
      rw [← map_sum, show ∑ c, y c = v by simpa using triangleCells_aux_split p Set.univ v]
      exact (Submodule.Quotient.mk_eq_zero B).mpr hv
    have all := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp independent
      Finset.univ (fun c ↦ q (y c)) (fun c _ ↦ each c) sum
    rw [← triangleCells_aux_split]
    exact A.sum_mem fun c _ ↦ (Submodule.Quotient.mk_eq_zero B).mp (all c (Finset.mem_univ _))
  have mapping : Pair.Mapping A f := by
    constructor
    · intro v _
      have hz := LinearMap.mem_ker.mp (ι.leftInverse (m v)).property
      simp only [LinearMap.sum_apply, LinearMap.proj_apply] at hz
      exact hz
    intro v hv
    rw [Nat.card_coe_set_eq]
    obtain ⟨c, sub⟩ := hv.one_cell ind
    obtain ⟨z, hz⟩ : m v ∈ B := hv.1
    have eq := ((identify v z).mpr hz.symm).2
    by_cases zero : m v = 0
    · have z0 : z = 0 := inj (by rw [hz, zero, map_zero])
      rw [eq, z0]
      simp
    let L := Submodule.span (ZMod 2) (x '' support v) ⊓ B
    have live : m v ∈ L := by
      unfold L
      rw [span]
      exact ⟨⟨_, Terminal.mem_only.mpr Set.Subset.rfl, rfl⟩, hv.1⟩
    have gen := pairs c _ sub
    change L = Submodule.span (ZMod 2) {y | y ∈ L ∧ ∃ u : evenSpace T,
      (support u.val).ncard = 2 ∧ ι u = y} at gen
    by_contra fail
    apply zero
    have trivial : L ≤ ⊥ := by
      rw [gen]
      apply Submodule.span_le.mpr
      rintro w ⟨hw, u, size, hu⟩
      change w = 0
      rw [show L = (Terminal.only (support v)).map m ⊓ B from by unfold L; rw [span]] at hw
      obtain ⟨⟨y, hy, rfl⟩, mem⟩ := hw
      by_cases yz : y = 0
      · rw [yz, map_zero]
      have ss := Terminal.mem_only.mp hy
      have same := Relations.bits_equal (Set.Subset.antisymm ss (hv.2.2 y mem yz ss))
      subst y
      have uz := inj (hu.trans hz.symm)
      exact (fail (by rw [eq, ← uz, size])).elim
    exact trivial live
  obtain ⟨J, R, _, _, t, X, h, refines, extn, cells⟩ :=
    Terminal.extending p A f (by rwa [← Nat.card_eq_fintype_card]) ind mapping
  obtain ⟨G, L, small, tag, col, spec⟩ := triangleCells_aux_frame t X h cells
  let inc : T ↪ T ⊕ R := ⟨Sum.inl, Sum.inl_injective⟩
  let j := ((Terminal.terminal T R).comp (evenSpace T).subtype).prod
    (0 : evenSpace T →ₗ[ZMod 2] (∀ c, Fin (G.dim c) → ZMod 2))
  let a := m.coprod (-ι)
  let b := L.coprod (-j)
  have ker : LinearMap.ker a = LinearMap.ker b := by
    ext ⟨v, z⟩
    simp only [LinearMap.mem_ker, a, b, LinearMap.coprod_apply, LinearMap.neg_apply,
      ← sub_eq_add_neg, sub_eq_zero]
    exact (identify v z).symm.trans ((extn v z.val).symm.trans (spec _ _).symm)
  obtain ⟨Υ, hu⟩ := triangleCells_aux_factor a b ker.le
  have sends (v) : Υ (m v) = L v := by simpa [a, b] using hu (v, 0)
  have acts (z) : Υ (ι z) = j z := by simpa [a, b] using hu (0, z)
  refine ⟨T ⊕ R, Set.range t, inferInstance, inferInstance, inc, G, ?_,
    ⟨Υ, ?_, ?_, fun e ↦ ?_⟩, small⟩
  · intro e e' same
    apply refines
    rw [← tag, ← tag, same]
  · obtain ⟨ρ, hρ⟩ := triangleCells_aux_factor b a ker.ge
    have left (w) (hw : w ∈ publicAndColumns x ι) : ρ (Υ w) = w := by
      obtain ⟨_, ⟨z, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      rw [← Set.image_univ, span] at hy
      obtain ⟨v, _, rfl⟩ := hy
      rw [add_comm, show m v + ι z = a (v, -z) by simp [a], hu, hρ]
    exact fun u hu' v hv eq ↦ (left u hu').symm.trans ((congrArg ρ eq).trans (left v hv))
  · intro z
    rw [acts]
    refine Prod.ext ?_ rfl
    funext i
    cases i with
    | inl i => exact (inc.injective.extend_apply z.val 0 i).symm
    | inr i => exact (Function.extend_apply' (f := ⇑inc) z.val (0 : T ⊕ R → ZMod 2) (.inr i) (by simp [inc])).symm
  rw [← col, ← sends, show m (Pi.single e 1) = x e from Terminal.combination_single x e]

end GroupOptimization.DeltaModularIP.Reduction
end
