import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Terminal

open Shared Shared.Schur Shared.PortMinor Shared.PortSign
open private unit_of_tu from GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport

variable {Y : Type} {r b : ℕ}

private def terminalTest_aux_dir (a : Fin r → ℚ) :=
  a = 0 ∨ ∃ t, a = (overQ (J r)).col t ∨ a = -(overQ (J r)).col t

private def terminalTest_aux_unit {R X : Type} [Fintype R] [DecidableEq R]
    (M : Matrix R X ℚ) := ∀ d ∈ magnitudes M, d = 1

private theorem terminalTest_aux_bound {X : Type} {M : Matrix (Fin r) X ℚ}
    (h : terminalTest_aux_unit M) (f : Fin r → X) :
    (M.submatrix id f).det = 0 ∨ (M.submatrix id f).det = 1 ∨ (M.submatrix id f).det = -1 := by
  by_cases nz : (M.submatrix id f).det = 0
  · exact .inl nz
  exact .inr ((abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (h _ ⟨abs_ne_zero.mpr nz, f, rfl⟩))

private theorem terminalTest_aux_vector (a : Fin 2 → ℚ)
    (h₀ : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = -1)
    (h₁ : a 1 = 0 ∨ a 1 = 1 ∨ a 1 = -1)
    (hd : a 0 - a 1 = 0 ∨ a 0 - a 1 = 1 ∨ a 0 - a 1 = -1) :
    terminalTest_aux_dir a := by
  have matchCol (j : Fin 3) (s : ℚ) (hs : s = 1 ∨ s = -1)
      (hx : a 0 = if j = 1 then 0 else s) (hy : a 1 = if j = 0 then 0 else s) :
      terminalTest_aux_dir a := by
    right
    refine ⟨j, ?_⟩
    rcases hs with rfl | rfl
    · left
      ext i
      fin_cases i <;> fin_cases j <;> norm_num [Approx.J, overQ, portCount] at hx hy ⊢ <;> assumption
    right
    ext i
    fin_cases i <;> fin_cases j <;> norm_num [Approx.J, overQ, portCount] at hx hy ⊢ <;> assumption
  by_cases x : a 0 = 0
  · by_cases y : a 1 = 0
    · left
      ext i
      fin_cases i <;> assumption
    exact matchCol 1 _ (h₁.resolve_left y) (by simpa) (by simp)
  by_cases y : a 1 = 0
  · exact matchCol 0 _ (h₀.resolve_left x) (by simp) (by simpa)
  have e : a 0 = a 1 := by
    rcases h₀.resolve_left x with ex | ex <;> rcases h₁.resolve_left y with ey | ey <;>
      rcases hd with h | h | h <;> linarith
  exact matchCol 2 _ (h₀.resolve_left x) (by simp) (by simpa using e.symm)

private theorem terminalTest_aux_small (R : Matrix (Fin r) Y ℚ) (hr : r ≤ 2) :
    terminalTest_aux_unit (R.fromCols (overQ (J r))) ↔
      ∀ j, terminalTest_aux_dir (R.col j) := by
  constructor
  · intro h j
    interval_cases r
    · exact .inl (Subsingleton.elim _ _)
    · have test := terminalTest_aux_bound h (fun _ ↦ .inl j)
      simp only [det_fin_one, submatrix_apply, id_eq, fromCols_apply_inl] at test
      rcases test with test | test | test
      · left
        ext i
        fin_cases i
        exact test
      · right
        refine ⟨⟨0, by decide⟩, .inl ?_⟩
        ext i
        fin_cases i
        norm_num [Approx.J, overQ, test]
      · right
        refine ⟨⟨0, by decide⟩, .inr ?_⟩
        ext i
        fin_cases i
        norm_num [Approx.J, overQ, test]
    · apply terminalTest_aux_vector
      · have a := terminalTest_aux_bound h ![.inl j, .inr ⟨1, by decide⟩]
        norm_num [det_fin_two, Approx.J, overQ] at a
        exact a
      · have a := terminalTest_aux_bound h ![.inr ⟨0, by decide⟩, .inl j]
        norm_num [det_fin_two, Approx.J, overQ] at a
        exact a
      · have a := terminalTest_aux_bound h ![.inl j, .inr ⟨2, by decide⟩]
        norm_num [det_fin_two, Approx.J, overQ] at a
        exact a
  intro h d hd
  obtain ⟨hn, f, rfl⟩ := hd
  let M := R.fromCols (overQ (J r))
  have dirs (j) : terminalTest_aux_dir (M.col j) := by
    cases j with
    | inl j => exact h j
    | inr j => exact .inr ⟨j, .inl rfl⟩
  interval_cases r
  · simp
  · rw [det_fin_one, submatrix_apply, id_eq] at hn ⊢
    rcases dirs (f 0) with e | ⟨t, e | e⟩
    · change |M.col (f 0) 0| ≠ 0 at hn
      exact (hn (by rw [e]; simp)).elim
    all_goals
      change |M 0 (f 0)| = 1
      change |M.col (f 0) 0| = 1
      rw [e]
      have ht : t.val = 0 := by have := t.isLt; unfold portCount at this; split at this <;> omega
      norm_num [Approx.J, overQ, ht]
  · change |(M.submatrix id f).det| = 1
    change |(M.submatrix id f).det| ≠ 0 at hn
    have sign (j) : ∃ (s : ℚ) (t : Fin 3), (s = 0 ∨ s = 1 ∨ s = -1) ∧
        M.col j = s • (overQ (J 2)).col t := by
      rcases dirs j with e | ⟨t, e | e⟩
      · exact ⟨0, 0, .inl rfl, by rw [zero_smul, e]⟩
      · exact ⟨1, t, .inr (.inl rfl), by rw [one_smul, e]⟩
      · exact ⟨-1, t, .inr (.inr rfl), by rw [neg_one_smul, e]⟩
    obtain ⟨s, a, hs, ha⟩ := sign (f 0)
    obtain ⟨t, b, ht, hb⟩ := sign (f 1)
    let N : Matrix (Fin 2) (Fin 3) ℚ := overQ (J 2)
    have factor : (M.submatrix id f).det = s * t * (N.submatrix id ![a,b]).det := by
      have u (i) : M i (f 0) = s * N i a := congrFun ha i
      have v (i) : M i (f 1) = t * N i b := congrFun hb i
      simp [det_fin_two, u, v]
      ring
    rw [factor, abs_mul, abs_mul] at hn ⊢
    have hj : |(N.submatrix id ![a,b]).det| = 0 ∨ |(N.submatrix id ![a,b]).det| = 1 := by
      have p (i : Fin 2) (j : Fin 3) : N i j = if j.val = i.val ∨ j.val = 2 then 1 else 0 := by
        change (↑(if j.val = i.val ∨ j.val = 2 then (1 : ℤ) else 0) : ℚ) = _
        split <;> norm_num
      simp only [det_fin_two, submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, p]
      fin_cases a <;> fin_cases b <;> norm_num
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      rcases hj with hj | hj <;> simp [hj] at hn ⊢

private theorem terminalTest_aux_complete {R X : Type} [Fintype R] [DecidableEq R]
    (M : Matrix R X ℚ) (I : R → X) (hi : M.submatrix id I = 1) :
    M.IsTotallyUnimodular ↔ terminalTest_aux_unit M := by
  constructor
  · rintro h _ ⟨ne, f, rfl⟩
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp h R id f
    rw [← hs] at ne ⊢
    cases s <;> first | exact (ne rfl).elim | norm_num
  intro h
  let e := (Fintype.equivFin R).symm
  have he : (M.submatrix e id).submatrix id (I ∘ e) = 1 := by
    change (M.submatrix id I).submatrix e e = 1
    rw [hi]
    ext i j
    simp [Matrix.one_apply]
  have ht : (M.submatrix e id).IsTotallyUnimodular := by
    apply Saturation.isTotallyUnimodular_of_identity he
    intro f
    have hw : terminalTest_aux_unit (M.submatrix e id) := by
      change terminalTest_aux_unit (M.submatrix e (Equiv.refl _))
      unfold terminalTest_aux_unit
      rwa [PortMinor.permute]
    rcases terminalTest_aux_bound hw f with ez | ep | en
    · exact ⟨0, ez.symm⟩
    · exact ⟨1, ep.symm⟩
    · exact ⟨-1, by simpa using en.symm⟩
  simpa using ht.submatrix e.symm id

private theorem terminalTest_aux_schur {X : Type}
    (T : Matrix (Fin b) Y ℚ) (A : Matrix (Fin r) Y ℚ) (C : Matrix (Fin r) X ℚ)
    (ht : unitFull T) : terminalTest_aux_unit (fromBlocks T 0 A C) ↔
      ∀ I, basisAt T I → terminalTest_aux_unit ((residual T A I).fromCols C) := by
  let e : (Fin r ⊕ Fin 0) ≃ Fin r := Equiv.sumEmpty _ _
  let d := Equiv.sumCongr (Equiv.refl (Fin b)) e
  let C' := C.submatrix e id
  have left : (fromBlocks T 0 A C).submatrix d (Equiv.refl _) = Schur.block T A C' := by
    ext (i | i | i) (j | j) <;> first | rfl | exact Fin.elim0 i
  have right (I) : ((residual T A I).fromCols C).submatrix e (Equiv.refl _) =
      remaining T A C' I := by
    ext (i | i) (j | j) <;> first | rfl | exact Fin.elim0 i
  unfold terminalTest_aux_unit
  rw [← PortMinor.permute (fromBlocks T 0 A C) d (Equiv.refl _), left]
  constructor
  · intro h I hi x hx
    apply h
    rw [mem_magnitudes_iff ht]
    exact ⟨I, hi, by rwa [← right, PortMinor.permute]⟩
  · intro h x hx
    obtain ⟨I, hi, hr⟩ := (mem_magnitudes_iff ht A C' x).mp hx
    rw [← right, PortMinor.permute] at hr
    exact h I hi x hr

private theorem terminalTest_aux_residual (T : Matrix (Fin b) Y ℤ) (I : Fin b → Y)
    (A : Matrix (Fin r) Y ℚ) (hT : TUChart T I) (hr : r ≤ 2)
    (hA : ∀ i j, A i (I j) = 0) :
    (fromBlocks (overQ T) 0 A (overQ (J r))).IsTotallyUnimodular ↔
      ∀ K, basisAt (overQ T) K → ∀ j, terminalTest_aux_dir (residual (overQ T) A K |>.col j) := by
  let f : Fin r → Fin (portCount r) := fun i ↦ ⟨i.val, by unfold portCount; split <;> omega⟩
  have piv : (fromBlocks (overQ T) 0 A (overQ (J r))).submatrix id (Sum.map I f) = 1 := by
    have ht (i j) : T i (I j) = if i = j then 1 else 0 := by
      simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) hT.2
    ext (i | i) (j | j) <;> simp [overQ, Matrix.one_apply, ht, hA, Approx.J, f]
    split_ifs <;> first | rfl | omega
  rw [terminalTest_aux_complete _ _ piv, terminalTest_aux_schur (overQ T) A (overQ (J r)) (unit_of_tu hT.1)]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ terminalTest_aux_small _ hr

variable [Fintype Y]

private theorem terminalTest_aux_uniform (T : Matrix (Fin b) Y ℤ) (h : TU T) :
    uniform (kernel T) := by
  have h' := uniformTU T h
  rw [Cap.dual_rowSpace] at h'
  exact h'

private theorem terminalTest_aux_atom (T : Matrix (Fin b) Y ℤ) (h : TU T)
    (z : Y → ℤ) (hz : Circuit (kernel T) z) :
    let x := fun i ↦ (z i : ℚ)
    atom (kernel T) x ∧ ∃ j, |x j| = 1 := by
  let x := fun i ↦ (z i : ℚ)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz.1
  have nz : x j ≠ 0 := Int.cast_ne_zero.mpr hj
  have supp : Function.support x = Function.support z := by
    ext i
    simp [Function.mem_support, x]
  have ha : atom (kernel T) x := by
    refine ⟨hz.2.1, fun he ↦ nz (congrFun he j), ?_⟩
    intro y hy hyx
    let a := y j / x j
    refine ⟨a, sub_eq_zero.mp ?_⟩
    by_contra ne
    have sub : Function.support (y - a • x) ⊆ Function.support z := by
      rw [← supp]
      intro i hi
      by_contra h0
      have y0 : y i = 0 := by_contra fun hn ↦ h0 (hyx hn)
      have x0 : x i = 0 := not_not.mp h0
      exact hi (by simp [y0, x0])
    have e := hz.2.2.2 _ ne ((kernel T).sub_mem hy ((kernel T).smul_mem a hz.2.1)) sub
    have non : j ∈ Function.support (y - a • x) := e.symm ▸ (show j ∈ Function.support z from hj)
    exact non (by simp [a, div_mul_cancel₀ _ nz])
  refine ⟨ha, j, ?_⟩
  have dvd : (z j).natAbs ∣ 1 := by
    rw [← hz.2.2.1]
    apply Finset.dvd_gcd
    intro i _
    by_cases hi : z i = 0
    · rw [hi, Int.natAbs_zero]
      exact dvd_zero _
    have eq := terminalTest_aux_uniform T h x ha j i nz (Int.cast_ne_zero.mpr hi)
    dsimp [x] at eq
    have he : |z j| = |z i| := by exact_mod_cast eq
    rw [Int.natAbs_eq_natAbs_iff.mpr (abs_eq_abs.mp he)]
  have one := Nat.eq_one_of_dvd_one dvd
  have he : |z j| = 1 := by rw [← Int.natCast_natAbs, one]; rfl
  change |(z j : ℚ)| = 1
  exact_mod_cast he

private theorem terminalTest_aux_primitive (T : Matrix (Fin b) Y ℤ) (h : TU T)
    (x : Y → ℚ) (ha : atom (kernel T) x) (j : Y) (hj : x j = 1) :
    ∃ z, Circuit (kernel T) z ∧ x = fun e ↦ (z e : ℚ) := by
  have integer (i) : ∃ z : ℤ, (z : ℚ) = x i := by
    by_cases hi : x i = 0
    · exact ⟨0, by simp [hi]⟩
    have e := terminalTest_aux_uniform T h x ha i j hi (by rw [hj]; decide)
    rw [hj, abs_one] at e
    rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp e with e | e
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose z hz using integer
  have eq : (fun i ↦ (z i : ℚ)) = x := funext hz
  have zj : z j = 1 := by exact_mod_cast (hz j).trans hj
  have supp : Function.support z = Function.support x := by
    rw [← eq]
    ext i
    simp [Function.mem_support]
  have mem : (fun i ↦ (z i : ℚ)) ∈ kernel T := by rw [eq]; exact ha.1
  refine ⟨z, ⟨fun e ↦ ?_, mem, ?_, ?_⟩, eq.symm⟩
  · simp [e] at zj
  · apply Nat.eq_one_of_dvd_one
    simpa [zj] using (Finset.gcd_dvd (s := Finset.univ)
      (f := fun i ↦ (z i).natAbs) (Finset.mem_univ j))
  intro y ne hy sub
  rw [supp] at sub ⊢
  obtain ⟨c, rfl⟩ := ha.2.2 y hy sub
  have hc : c ≠ 0 := by rintro rfl; simp at ne
  ext i
  simp [Function.mem_support, hc]

/-- Lemma 10.6 (Terminal test). For a TU chart T the augmented matrix
is TU exactly when each circuit maps to zero or a signed interval column. -/
theorem terminalTest {Y : Type} [Fintype Y] {b r : ℕ} (T : Matrix (Fin b) Y ℤ)
    (I : Fin b → Y) (A : Matrix (Fin r) Y ℚ) (hT : TUChart T I) (hr : r ≤ 2)
    (hA : ∀ i j, A i (I j) = 0) :
    (fromBlocks (overQ T) 0 A (overQ (J r))).IsTotallyUnimodular ↔
      ∀ z, Circuit (kernel T) z →
        let a := A *ᵥ (fun e ↦ (z e : ℚ))
        a = 0 ∨ ∃ t, a = (overQ (J r)).col t ∨ a = -(overQ (J r)).col t := by
  rw [terminalTest_aux_residual T I A hT hr hA]
  constructor
  · intro h z hz
    let x := fun i ↦ (z i : ℚ)
    obtain ⟨ha, j, hj⟩ := terminalTest_aux_atom T hT.1 z hz
    have full : LinearIndependent ℚ (overQ T).row := by
      apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ T)ᵀ).mpr
      have ht : (overQ T).submatrix id I = 1 := by
        change overQ (T.submatrix id I) = 1
        rw [hT.2]
        ext a b
        simp [overQ, Matrix.one_apply]
      exact ⟨I, by rw [← transpose_submatrix, det_transpose, ht, det_one]; exact one_ne_zero⟩
    have witness (y : Y → ℚ) (hy : atom (kernel T) y) (he : y j = 1) :
        terminalTest_aux_dir (A *ᵥ y) := by
      obtain ⟨K, hk, onB⟩ := PortMinor.extend (overQ T) full y hy j he
      rw [← (PortMinor.clear (overQ T) A K hk).2.2 j y hy.1 onB]
      exact h K hk j
    change terminalTest_aux_dir (A *ᵥ x)
    rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hj with hp | hn
    · exact witness x ha hp
    have e := witness ((-1 : ℚ) • x) (ha.scale (by norm_num)) (by simp [x, hn])
    rw [neg_one_smul, Matrix.mulVec_neg] at e
    rcases e with h | ⟨t, h | h⟩
    · exact .inl (neg_eq_zero.mp h)
    · exact .inr ⟨t, .inr (neg_eq_iff_eq_neg.mp h)⟩
    · exact .inr ⟨t, .inl (neg_injective h)⟩
  intro h K hk j
  by_cases inside : j ∈ Set.range K
  · obtain ⟨i, rfl⟩ := inside
    exact .inl ((PortMinor.clear (overQ T) A K hk).1 i)
  obtain ⟨x, hx, onB⟩ := fundamental (overQ T) K hk j inside
  rw [(PortMinor.clear (overQ T) A K hk).2.2 j x hx.1 onB]
  obtain ⟨z, hz, he⟩ := terminalTest_aux_primitive T hT.1 x hx j onB.1
  rw [he]
  exact h z hz

end Terminal
end GroupOptimization.DeltaModularIP
end
