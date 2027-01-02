import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.SplittingFromLongestPartitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open private largeWidthForcesMarkedPacking_aux_max
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open Shared.splittingFromLongestPartitions_aux_Proof
open private splittingFromLongestPartitions_aux_primitive splittingFromLongestPartitions_aux_parts
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

namespace splittingFromSignedCopies_aux_Proof

open Finset

variable {p r l : ℕ} {Y : Submodule ℤ (Fin n → ℤ)} {x : Fin n → ℤ}
  {y : Fin l → Fin n → ℤ} {ι : Fin r ↪ Fin l} {C : Matrix (Fin n) (Fin p) ℤ}
  {J : Set (Fin p)} {Θ : Matrix (Fin m) (Fin n) ℤ}

private theorem splittingFromSignedCopies_aux_max {I : Type} [Fintype I] (long : Longest Y x y)
    (v : I → Fin n → ℤ) (mem : ∀ i, v i ∈ Y) (ne : ∀ i, v i ≠ 0)
    (sg : ∀ i, Agrees x (v i)) (total : ∑ i, v i = x) : Fintype.card I ≤ l := by
  let e := (Fintype.equivFin I).symm
  exact long.2 (v ∘ e) (splittingFromLongestPartitions_aux_parts.mpr
    ⟨fun i ↦ mem _, fun i ↦ ne _, fun i ↦ sg _, (Equiv.sum_comp e v).trans total⟩)

private theorem splittingFromSignedCopies_aux_replace (long : Longest Y x y)
    (v : Fin (k+1) → Fin n → ℤ) (mem : ∀ i, v i ∈ Y) (ne : ∀ i, v i ≠ 0)
    (sg : ∀ i, Agrees x (v i))
    (rem : Agrees x ((∑ i, y (ι i)) - ∑ j, v j)) : k+1 ≤ r := by
  have part := splittingFromLongestPartitions_aux_parts.mp long.1
  let S := Set.range ι
  let g : ({i // i ∉ S} ⊕ Fin (k+1)) → Fin n → ℤ := Sum.elim (fun j ↦ y j.val) v
  have hmem (i) : g i ∈ Y := by
    cases i with
    | inl j => exact part.mem _
    | inr j => exact mem _
  have hne (i) : g i ≠ 0 := by
    cases i with
    | inl j => exact part.nz _
    | inr j => exact ne _
  have hsg (i) : Agrees x (g i) := by
    cases i with
    | inl j => exact part.signs _
    | inr j => exact sg _
  let a := (∑ i, y (ι i)) - ∑ j, v j
  have ma : a ∈ Y := Y.sub_mem (Y.sum_mem fun _ _ ↦ part.mem _) (Y.sum_mem fun _ _ ↦ mem _)
  let e : Fin r ≃ {i // i ∈ S} := Equiv.ofInjective ι ι.injective
  have eq : (∑ i : {i // i ∈ S}, y i.val) = ∑ i, y (ι i) :=
    (Equiv.sum_comp e (fun i ↦ y i.val)).symm
  have total : a + ∑ i, g i = x := by
    have h : (∑ i : {i // i ∈ S}, y i.val) + (∑ i : {i // i ∉ S}, y i.val) = ∑ i, y i := by
      refine (Fintype.sum_sum_type (Sum.elim (fun i : {i // i ∈ S} ↦ y i.val)
        (fun i : {i // i ∉ S} ↦ y i.val))).symm.trans ?_
      apply Fintype.sum_equiv (Equiv.sumCompl (fun i ↦ i ∈ S))
      rintro (j|j) <;> rfl
    rw [eq, part.total] at h
    rw [Fintype.sum_sum_type, ← h]
    change _ + ((∑ i : {i // i ∉ S}, y i.val) + ∑ j, v j) = _
    unfold a
    abel
  have card : Fintype.card ({i // i ∉ S} ⊕ Fin (k+1)) ≤ l := by
    by_cases ha : a = 0
    · rw [ha, zero_add] at total
      exact splittingFromSignedCopies_aux_max long g hmem hne hsg total
    let f : Option ({i // i ∉ S} ⊕ Fin (k+1)) → Fin n → ℤ := fun i ↦ i.elim a g
    have le := splittingFromSignedCopies_aux_max long f
      (fun i ↦ by cases i; exact ma; exact hmem _)
      (fun i ↦ by cases i; exact ha; exact hne _)
      (fun i ↦ by cases i; exact rem; exact hsg _)
      (by rw [Fintype.sum_option]; exact total)
    rw [Fintype.card_option] at le
    omega
  have cardS : Fintype.card {i // i ∈ S} = r := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have comp : Fintype.card {i // i ∉ S} = l - r := by
    simpa only [cardS, Fintype.card_fin] using Fintype.card_subtype_compl (fun i ↦ i ∈ S)
  rw [Fintype.card_sum, comp, Fintype.card_fin] at card
  omega

private theorem splittingFromSignedCopies_aux_make {f : Fin r → Fin n → ℤ}
    (sg : ∀ i, Agrees x (f i)) :
    ∃ (p : ℕ) (C : Matrix (Fin n) (Fin p) ℤ) (b : Fin p → Option (Fin r)),
      CopyMatrix C ∧ (∀ j, b j ≠ none → Agrees x (C.col j)) ∧
      ∀ i, C *ᵥ (fun j ↦ if b j = some i then 1 else 0) = f i := by
  let I := (Σ i : Fin r, Σ e : Fin n, Fin (f i e).natAbs) ⊕ Fin n
  let e := (Fintype.equivFin I).symm
  let σ (j : Fin n) : ℤˣ := if 0 ≤ x j then 1 else -1
  let v : I → Fin n → ℤ := Sum.elim (fun t ↦ signedUnit t.2.1 (σ t.2.1))
    (fun j ↦ signedUnit j 1)
  let b : I → Option (Fin r) := Sum.elim (fun t ↦ some t.1) (fun _ ↦ none)
  let C := Matrix.of fun j t ↦ v (e t) j
  refine ⟨_, C, b ∘ e, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    change ∃ i ε, v (e j) = signedUnit i ε
    cases e j <;> exact ⟨_, _, rfl⟩
  · intro j
    exact ⟨e.symm (.inr j), by simp [C, v, signedUnit]⟩
  · intro j
    change b (e j) ≠ none → Agrees x (v (e j))
    cases e j with
    | inr => simp [b]
    | inl t =>
      obtain ⟨i, j, u⟩ := t
      intro _ a
      by_cases he : a = j
      · subst a
        have pos := u.isLt
        have h := sg i j
        have nz : x j ≠ 0 := by omega
        rcases lt_or_gt_of_ne nz with h|h
        · simp [v, signedUnit, σ, h.not_ge]
        · simp [v, signedUnit, σ, h.le, h.not_ge]
      · simp [v, signedUnit, he]
  · intro i
    funext j
    change (∑ t, v (e t) j * (if b (e t) = some i then 1 else 0)) = f i j
    rw [Equiv.sum_comp e (fun t ↦ v t j * (if b t = some i then 1 else 0)),
      Fintype.sum_sum_type]
    simp [v, b, Fintype.sum_sigma, signedUnit, mul_ite, Finset.sum_ite_eq,
      Finset.sum_ite_eq']
    have h := sg i j
    by_cases he : 0 ≤ x j
    · simp [σ, he, abs_of_nonneg (h.1 he)]
    · simp [σ, he, abs_of_nonpos (h.2 (le_of_not_ge he))]

private theorem splittingFromSignedCopies_aux_extend {M : Matrix (Fin m) (Fin p) ℤ}
    {z : J → ℤ} (hz : z ∈ lattice (sect (kernel M) J)) :
    M *ᵥ (fun i ↦ if h : i ∈ J then z ⟨i, h⟩ else 0) = 0 := by
  change (fun i ↦ (z i : ℚ)) ∈ sect (kernel M) J at hz
  obtain ⟨w, ⟨hw, zero⟩, eq⟩ := hz
  apply splittingAndRounding_aux_kernel.mp
  suffices intVec ℚ (fun i ↦ if h : i ∈ J then z ⟨i, h⟩ else 0) = w by rw [this]; exact hw
  funext i
  by_cases hi : i ∈ J
  · have h : w i = (z ⟨i, hi⟩ : ℚ) := congrFun eq ⟨i, hi⟩
    simp [intVec, hi, h]
  · have h : w i = 0 :=
      congrFun (show read ℚ (Subtype.val : ↥(Jᶜ) → Fin p) w = 0 from zero) ⟨i, hi⟩
    simp [intVec, hi, h]

private theorem splittingFromSignedCopies_aux_agrees
    (sg : ∀ j ∈ J, Agrees x (C.col j)) {v : Fin p → ℤ}
    (nn : 0 ≤ v) (off : ∀ j, j ∉ J → v j = 0) : Agrees x (C *ᵥ v) := by
  intro e
  unfold mulVec dotProduct
  constructor
  · intro he
    apply sum_nonneg
    intro j _
    by_cases hj : j ∈ J
    · exact mul_nonneg ((sg j hj e).1 he) (nn j)
    simp [off j hj]
  · intro he
    apply sum_nonpos
    intro j _
    by_cases hj : j ∈ J
    · exact mul_nonpos_of_nonpos_of_nonneg ((sg j hj e).2 he) (nn j)
    simp [off j hj]

private theorem splittingFromSignedCopies_aux_ne (cp : CopyMatrix C)
    (sg : ∀ j ∈ J, Agrees x (C.col j)) {v : Fin p → ℤ}
    (nn : 0 ≤ v) (off : ∀ j, j ∉ J → v j = 0) (ne : v ≠ 0) : C *ᵥ v ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  obtain ⟨e, ε, he⟩ := cp.1 j
  have nz : C e j ≠ 0 := by
    change C.col j e ≠ 0
    rw [he]
    simp [signedUnit]
  intro zero
  have eq : ∑ i, C e i * v i = 0 := congrFun zero e
  apply mul_ne_zero nz hj
  rcases le_total 0 (x e) with hx|hx
  · refine (sum_eq_zero_iff_of_nonneg ?_).mp eq j (mem_univ _)
    intro i _
    by_cases hi : i ∈ J
    · exact mul_nonneg ((sg i hi e).1 hx) (nn i)
    simp [off i hi]
  · refine (sum_eq_zero_iff_of_nonpos ?_).mp eq j (mem_univ _)
    intro i _
    by_cases hi : i ∈ J
    · exact mul_nonpos_of_nonpos_of_nonneg ((sg i hi e).2 hx) (nn i)
    simp [off i hi]

private theorem splittingFromSignedCopies_aux_few (long : Longest (kerZ Θ) x y)
    (rk : r ≤ k) (cp : CopyMatrix C) (sg : ∀ j ∈ J, Agrees x (C.col j))
    (total : C *ᵥ (fun j ↦ if j ∈ J then 1 else 0) = ∑ i, y (ι i)) :
    FewWords (sect (kernel (Θ * C)) J) k := by
  rintro ⟨z, hz, dis⟩
  let v (i : Fin (k+1)) (j : Fin p) := if h : j ∈ J then z i ⟨j, h⟩ else 0
  have nn (i) : 0 ≤ v i := by
    intro j
    by_cases hj : j ∈ J
    · rcases (hz i).1 ⟨j, hj⟩ with h|h <;> simp [v, hj, h]
    simp [v, hj]
  have off (i j) (hj : j ∉ J) : v i j = 0 := by simp [v, hj]
  have ne (i) : v i ≠ 0 := by
    intro zero
    apply (hz i).2.1
    funext j
    simpa [v, j.property] using congrFun zero j.val
  have mem (i) : C *ᵥ v i ∈ kerZ Θ := by
    change Θ *ᵥ (C *ᵥ v i) = 0
    rw [mulVec_mulVec]
    exact splittingFromSignedCopies_aux_extend (hz i).2.2
  have le := splittingFromSignedCopies_aux_replace (ι := ι) long _ mem
    (fun i ↦ splittingFromSignedCopies_aux_ne cp sg (nn i) (off i) (ne i))
    (fun i ↦ splittingFromSignedCopies_aux_agrees sg (nn i) (off i))
  apply (Nat.not_succ_le_self k)
  refine (le ?_).trans rk
  rw [← total, ← mulVec_sum, ← mulVec_sub]
  apply splittingFromSignedCopies_aux_agrees sg
  · intro j
    rw [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, sub_nonneg]
    by_cases hj : j ∈ J
    · rw [ite_eq_left hj]
      by_cases hi : ∃ i, z i ⟨j, hj⟩ ≠ 0
      · obtain ⟨i, hi⟩ := hi
        rw [sum_eq_single i]
        · simp [v, hj, ((hz i).1 _).resolve_left hi]
        · intro t _ hti
          have h : z t ⟨j, hj⟩ = 0 := by
            by_contra hn
            exact Set.disjoint_left.mp (dis hti) (show (⟨j, hj⟩ : J) ∈ Function.support (z t)
              from hn) hi
          simp [v, hj, h]
        · simp
      · push Not at hi
        simp [v, hj, hi]
    · simp [v, hj]
  · intro j hj
    simp [Finset.sum_apply, hj, off]

private theorem splittingFromSignedCopies_aux_box {b : Fin p → Option (Fin r)}
    (sg : ∀ j, b j ≠ none → Agrees x (C.col j)) {f : Fin r → Fin n → ℤ}
    {u : Fin r → Fin p → ℤ} (hu : ∀ i j, u i j = if b j = some i then 1 else 0)
    (sum : ∀ i, C *ᵥ u i = f i) (ε : Fin r → ℤˣ) {z : Fin p → ℤ} (bin : Binary z)
    (off : Function.support z ⊆ {j | b j ≠ none}) :
    C *ᵥ (signs (fun j ↦ (b j).elim 1 ε) *ᵥ z) ∈ PartBox f ε := by
  let v := signs (fun j ↦ (b j).elim 1 ε) *ᵥ z
  let a := -(∑ i, if ε i = -1 then u i else 0)
  let d := ∑ i, if ε i = 1 then u i else 0
  have outside (j) (hj : b j = none) : a j = 0 ∧ v j = 0 ∧ d j = 0 := by
    have hz : z j = 0 := by_contra fun hn ↦ off (show j ∈ Function.support z from hn) hj
    simp [a, v, d, signs, mulVec_diagonal, Finset.sum_apply, ite_apply, hu, hj, hz]
  have le (j) : a j ≤ v j ∧ v j ≤ d j := by
    cases hj : b j with
    | none => simp [(outside j hj).1, (outside j hj).2.1, (outside j hj).2.2]
    | some i =>
      have eq (c : ℤˣ) : (∑ l, if ε l = c then u l else 0) j = if ε i = c then 1 else 0 := by
        rw [Finset.sum_apply, sum_eq_single i]
        · simp [ite_apply, hu, hj]
        · intro t _ ht
          simp [ite_apply, hu, hj, Ne.symm ht]
        · simp
      unfold a v d signs
      rw [Pi.neg_apply, eq, eq, mulVec_diagonal]
      simp only [hj, Option.elim_some]
      rcases Int.units_eq_one_or (ε i) with h|h <;>
        rcases bin j with h'|h' <;> norm_num [h, h']
  have lo := splittingFromSignedCopies_aux_agrees (J := {j | b j ≠ none}) sg
    (v := v - a) (sub_nonneg.mpr fun j ↦ (le j).1) (by
      intro j hj
      have h := outside j (by simpa using hj)
      simp [h.1, h.2.1])
  have hi := splittingFromSignedCopies_aux_agrees (J := {j | b j ≠ none}) sg
    (v := d - v) (sub_nonneg.mpr fun j ↦ (le j).2) (by
      intro j hj
      have h := outside j (by simpa using hj)
      simp [h.2.1, h.2.2])
  have eq (c : ℤˣ) : C *ᵥ (∑ i, if ε i = c then u i else 0) =
      ∑ i, if ε i = c then f i else 0 := by
    rw [mulVec_sum]
    exact sum_congr rfl fun i _ ↦ by split <;> simp [sum]
  unfold a at lo
  unfold d at hi
  rw [mulVec_sub, mulVec_neg, eq] at lo
  rw [mulVec_sub, eq] at hi
  intro e
  have l := lo e
  have h := hi e
  rw [Pi.sub_apply] at l h
  change min ((-∑ i, if ε i = -1 then f i else 0) e) ((∑ i, if ε i = 1 then f i else 0) e)
    ≤ (C *ᵥ v) e ∧ (C *ᵥ v) e ≤ max ((-∑ i, if ε i = -1 then f i else 0) e)
      ((∑ i, if ε i = 1 then f i else 0) e)
  omega

private theorem splittingFromSignedCopies_aux_combo {b : Fin p → Option (Fin r)}
    {f : Fin r → Fin n → ℤ} {u : Fin r → Fin p → ℤ}
    (hu : ∀ i j, u i j = if b j = some i then 1 else 0) (sum : ∀ i, C *ᵥ u i = f i)
    (ε : Fin r → ℤˣ) (α : Fin r → ℚ) (A : Matrix (Fin m) (Fin n) ℤ) :
    realMat (A * C * signs (fun j ↦ (b j).elim 1 ε)) *ᵥ
      (fun j ↦ (b j).elim 0 (fun i ↦ (α i : ℝ))) =
      ∑ i, ((α i : ℝ) * ((ε i : ℤ) : ℝ)) • intVec ℝ (A *ᵥ f i) := by
  let σ := fun j ↦ (b j).elim 1 ε
  have expand : (fun j ↦ (b j).elim 0 (fun i ↦ (α i : ℝ))) =
      ∑ i, (α i : ℝ) • intVec ℝ (u i) := by
    funext j
    cases hj : b j with
    | none => simp [Finset.sum_apply, intVec, hu, hj]
    | some i => simp [Finset.sum_apply, intVec, hu, hj]
  rw [expand, mulVec_sum]
  apply sum_congr rfl
  intro i _
  have sign : signs σ *ᵥ u i = (ε i : ℤ) • u i := by
    funext j
    rw [signs, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hu]
    split
    · next h => simp [σ, h]
    · simp
  have cast : realMat (A * C * signs σ) *ᵥ intVec ℝ (u i) =
      intVec ℝ ((A * C * signs σ) *ᵥ u i) :=
    (funext ((Int.castRingHom ℝ).map_mulVec _ _)).symm
  change realMat (A * C * signs σ) *ᵥ _ = _
  rw [mulVec_smul, cast, ← mulVec_mulVec, sign, mulVec_smul, ← mulVec_mulVec, sum]
  funext j
  simp [intVec, mul_assoc]

private theorem splittingFromSignedCopies_aux_test {F : Matrix (Fin k) (Fin n) ℤ}
    {ρ : ℝ} {s : ℕ} (hp : 0 < ρ) (test : CopyTest Θ F ρ s) :
    PartitionTest (kerZ Θ) F ρ s := by
  intro x _ l y long r ι ε α ind nn small v val
  have part := splittingFromLongestPartitions_aux_parts.mp long.1
  have rk : r ≤ k := by simpa using ind.fintype_card_le_finrank
  obtain ⟨p, C, b, cp, sg, recover⟩ := splittingFromSignedCopies_aux_make
    (f := y ∘ ι) (fun i ↦ part.signs _)
  let J := {j | b j ≠ none}
  let u : Fin r → Fin p → ℤ := fun i j ↦ if b j = some i then 1 else 0
  have hu (i j) : u i j = if b j = some i then 1 else 0 := rfl
  let a : Fin p → ℤ := fun j ↦ if j ∈ J then 1 else 0
  have total : C *ᵥ a = ∑ i, y (ι i) := by
    have eq : a = ∑ i, u i := by
      funext j
      cases hj : b j <;> simp [a, J, Finset.sum_apply, hu, hj]
    rw [eq, mulVec_sum]
    exact sum_congr rfl fun i _ ↦ recover i
  have ones : 1 ∈ sect (kernel (Θ * C)) J := by
    refine ⟨intVec ℚ a, ⟨splittingAndRounding_aux_kernel.mpr ?_, ?_⟩, ?_⟩
    · rw [← mulVec_mulVec, total, mulVec_sum]
      exact sum_eq_zero fun _ _ ↦ part.mem _
    · change read ℚ (Subtype.val : ↥(Jᶜ) → Fin p) (intVec ℚ a) = 0
      funext j
      change (a j.val : ℚ) = 0
      simp [a, show j.val ∉ J from j.property]
    · funext j
      change (a j.val : ℚ) = 1
      simp [a, j.property]
  have few : FewWords (sect (kernel (Θ * C)) J) k := by
    apply splittingFromSignedCopies_aux_few (ι := ι) long rk cp sg
    refine Eq.trans (congrArg C.mulVec ?_) total
    funext j
    unfold a
    congr 1
  let σ := fun j ↦ (b j).elim 1 ε
  let t := fun j ↦ (b j).elim 0 (fun i ↦ (α i : ℝ))
  have box (j) : 0 ≤ t j ∧ t j ≤ ρ := by
    have pos (i) : 0 ≤ (α i : ℝ) := by exact_mod_cast nn i
    cases hj : b j with
    | none => simpa [t, hj] using hp.le
    | some i =>
      simp only [t, hj, Option.elim_some]
      exact ⟨pos i, (single_le_sum (s := univ) (fun i _ ↦ pos i) (mem_univ i)).trans small⟩
  have ker : realMat (Θ * C * signs σ) *ᵥ t = 0 := by
    rw [splittingFromSignedCopies_aux_combo hu recover]
    exact sum_eq_zero fun i _ ↦ by
      have ht : Θ *ᵥ (y ∘ ι) i = 0 := part.mem _
      rw [ht]
      ext; simp [intVec]
  have supp : Function.support t ⊆ J := by
    intro j hj he
    exact hj (by simp [t, he])
  have cap : ‖t‖ ≤ ρ := by
    apply (pi_norm_le_iff_of_nonneg hp.le).mpr
    exact fun j ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (box j).1]; exact (box j).2
  have gain : realMat (F * C * signs σ) *ᵥ t = intVec ℝ (s • v) := by
    rw [splittingFromSignedCopies_aux_combo hu recover]
    funext j
    have eq := congrFun val j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intVec, Function.comp_apply] at eq ⊢
    exact_mod_cast eq
  obtain ⟨z, bin, ht, off, he⟩ := test C cp J ones few σ t (fun j ↦ (box j).1) ker supp cap v gain
  rw [← mulVec_mulVec, ← mulVec_mulVec] at ht he
  exact ⟨_, ht, he, splittingFromSignedCopies_aux_box sg hu recover ε bin off⟩

end splittingFromSignedCopies_aux_Proof

/-- Lemma 17.9 (Splitting from rounding on signed copies). The copy test
implies the longest partition test and hence splitting uniformly in k, s and ρ.
Θ denotes the matrix written Θᵀ in the paper. -/
theorem splittingFromSignedCopies (k s : ℕ) (ρ : ℝ) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ B : ℕ, ∀ {n m : ℕ} (Θ : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ),
      CopyTest Θ F ρ s → PartitionTest (kerZ Θ) F ρ s ∧ SplittingBound (kerZ Θ) F B := by
  obtain ⟨B, bound⟩ := splittingFromLongestPartitions k s ρ hk hs hρ hρ'
  refine ⟨B, ?_⟩
  intro n m Θ F test
  have h := splittingFromSignedCopies_aux_Proof.splittingFromSignedCopies_aux_test hρ test
  exact ⟨h, (bound _ _ h).1⟩

end GroupOptimization.DeltaModularIP.StableBox
end
