import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.FewZeroPins
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.SplittingInTheoremCHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.TuSectionForRowSpaces
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.SplittingFromSignedCopies

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)
open leastModulusForAffinePricing_aux_data

namespace splittingInTheoremC_aux_data

open Shared Shared.Gain Finset
open tuSectionForRowSpaces_aux_data fewZeroPins_aux_Proof

variable {r D : ℕ}

private theorem splittingInTheoremC_aux_basis {I : Type} [Fintype I] {L : RationalSpace E}
    [Fintype E] {Φ : Matrix E I ℤ} (h : LatticeBasis Φ L) : IntegralBasis Φ L := by
  let b : Basis I ℤ (lattice L) := (Basis.span h.1).map (LinearEquiv.ofEq _ _ h.2)
  have hb (i) : (b i).val = Φ.col i := Basis.coe_span_apply h.1 i
  have e : (fun j ↦ (Saturation.rationalBasis (L := L) b j).val) = (overQ Φ).col := by
    funext j i
    rw [Saturation.rationalBasis_apply (L:=L) b j]
    change ((b j).val i : ℚ) = _
    rw [hb]; rfl
  rw [IntegralBasis, BasisMatrix, ← e]
  let c := Saturation.rationalBasis (L:=L) b
  refine ⟨c.linearIndependent.map' L.subtype (Submodule.ker_subtype _),?_⟩
  change Submodule.span ℚ (Set.range (L.subtype ∘ c)) = L
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]

private theorem splittingInTheoremC_aux_eq {R : RationalSpace (Fin n)}
    {T : Matrix (Fin m) (Fin n) ℤ} (h : LatticeBasis Tᵀ (dual R)) : kernel T = R := by
  have sp : Cap.rowSpace T = Shared.Binary.dual R := (splittingInTheoremC_aux_basis h).2
  exact (Cap.dual_rowSpace T).symm.trans (by rw [sp, Shared.Binary.dual_dual])

private theorem splittingInTheoremC_aux_copies {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I (Fin n) ℤ} (h : MaxMinors A D)
    {C : Matrix (Fin n) (Fin r) ℤ} (hc : CopyMatrix C) (ε : Fin r → ℤˣ) :
    MaxMinors (A * C * signs ε) D := by
  choose π s hs using hc.1
  have col (j l) : C l j = signedUnit (π j) (s j) l := congrFun (hs j) l
  have sur : Function.Surjective π := by
    intro i
    obtain ⟨j, hj⟩ := hc.2 i
    refine ⟨j, ?_⟩
    by_contra h
    exact hj (by rw [col]; simp [signedUnit, Ne.symm h])
  have mat : A * C = SignedCopies.orient (A.submatrix id π) (fun i ↦ (s i : ℤ)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [col, signedUnit, mul_ite, SignedCopies.orient]
  have sig : A * C * signs ε = SignedCopies.orient (A * C) (fun i ↦ (ε i : ℤ)) := by
    ext; simp [signs, Matrix.mul_diagonal, SignedCopies.orient]
  have unit (u : Fin r → ℤˣ) (i) : |(u i : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (u i) with e|e <;> simp [e]
  rw [sig, mat]
  exact ((h.copies sur).reorient (unit s)).reorient (unit ε)

private theorem splittingInTheoremC_aux_delta {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I (Fin n) ℤ} (h : MaxMinors A D) :
    LinearIndependent ℚ (overQ A).row ∧ DeltaModular A D := by
  have li : LinearIndependent ℚ (overQ A).row := by
    obtain ⟨J, nz⟩ := h.pivot
    apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ A)ᵀ).mpr
    refine ⟨J, ?_⟩
    rw [← transpose_submatrix, det_transpose]
    change ((A.submatrix id J).map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast nz
  refine ⟨li, ?_⟩
  intro r hr i j
  rw [rank_eq_finrank_span_row, finrank_span_eq_card li] at hr
  by_cases hi : Function.Injective i
  · let e : Fin r ≃ I := Equiv.ofBijective i ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hi, by simpa using hr⟩)
    have eq : (A.submatrix i j).det.natAbs = (A.submatrix id (j ∘ e.symm)).det.natAbs := by
      rw [← Int.ofNat_inj, Int.natCast_natAbs, Int.natCast_natAbs,
        ← abs_det_submatrix_equiv_equiv e e (A.submatrix id (j ∘ e.symm))]
      have ee : (A.submatrix id (j ∘ e.symm)).submatrix e e = A.submatrix i j := by
        ext a b
        simp only [submatrix_apply, Function.comp_apply, e.symm_apply_apply]
        rfl
      rw [ee]
    exact eq.trans_le (h.bound _)
  obtain ⟨a,b,he,ne⟩ := Function.not_injective_iff.mp hi
  rw [det_zero_of_row_eq ne (by ext; simp [he])]
  simp

private theorem splittingInTheoremC_aux_sect {I : Type} [Fintype I]
    (A : Matrix (Fin m) I ℤ) (J : Set I) [Fintype J] :
    sect (kernel A) J = kernel (A.submatrix id (Subtype.val : J → I)) := by
  have ker : kernel A = Shared.Binary.dual (Cap.rowSpace A) := (Cap.dual_rowSpace A).symm
  rw [ker, sect_eq, ← Shared.Binary.dual_project]
  have pr : Shared.Binary.project (Cap.rowSpace A) J =
      Cap.rowSpace (A.submatrix id (Subtype.val : J → I)) := (Replication.span_read A _).symm
  rw [pr]
  exact Cap.dual_rowSpace _

private theorem splittingInTheoremC_aux_cap {T : Matrix (Fin m) (Fin r) ℤ}
    (J : Set (Fin r)) [Fintype J] (tu : TUKernel (sect (kernel T) J)) :
    Cap.rho (Cap.rowSpace (restrictCols J.toFinset T)) ≤ 1 := by
  rw [splittingInTheoremC_aux_sect] at tu
  obtain ⟨l,U,reg,eq⟩ := tu
  let V := T.submatrix id (Subtype.val : J → Fin r)
  have dual : Shared.Binary.dual (Cap.rowSpace V) =
      Shared.Binary.dual (Cap.rowSpace U) :=
    (Cap.dual_rowSpace V).trans (eq.trans (Cap.dual_rowSpace _).symm)
  have rows : Cap.rowSpace V = Cap.rowSpace U := by
    simpa only [Shared.Binary.dual_dual] using congrArg Shared.Binary.dual dual
  let e := J.toFinset.orderIsoOfFin rfl
  let f : Fin J.toFinset.card → J := fun i ↦ ⟨e i, Set.mem_toFinset.mp (e i).property⟩
  have sur : Function.Surjective f := by
    intro j
    let a : J.toFinset := ⟨j, Set.mem_toFinset.mpr j.property⟩
    exact ⟨e.symm a, Subtype.ext (congrArg (fun x : J.toFinset ↦ x.val) (e.apply_symm_apply a))⟩
  change Cap.rho (Cap.rowSpace (V.submatrix id f)) ≤ 1
  have pr : Cap.rowSpace (V.submatrix id f) = Replication.copies (Cap.rowSpace V) f :=
    Replication.span_read V f
  rw [pr, Replication.rho_copies sur, rows]
  exact Cap.rho_le_iff.mpr (Shared.Binary.tu_lift reg).1

section

variable {I J : Type} [Fintype I] [Fintype J]
  {M : Matrix (Fin m) I ℤ} {P : Matrix (Fin r) I ℤ} {π : J → I} {z : J → ℤ}

private def splittingInTheoremC_aux_vec {K : Type} (x : K → ℤ) : K → ℚ := fun i ↦ x i

private theorem splittingInTheoremC_aux_int {v : I → ℤ} :
    splittingInTheoremC_aux_vec v ∈ kernel M ↔ M *ᵥ v = 0 := by
  change overQ M *ᵥ splittingInTheoremC_aux_vec v = 0 ↔ _
  have eq : splittingInTheoremC_aux_vec (M *ᵥ v) = overQ M *ᵥ splittingInTheoremC_aux_vec v :=
    funext ((Int.castRingHom ℚ).map_mulVec M v)
  rw [← eq]
  simp [funext_iff, splittingInTheoremC_aux_vec]

private def splittingInTheoremC_aux_merge {R : Type} [AddCommMonoid R] (f : J → I) (x : J → R)
    (j : I) : R := ∑ i, if f i = j then x i else 0

private theorem splittingInTheoremC_aux_read {R : Type} [Semiring R]
    (A : Matrix (Fin m) I R) (f : J → I) (x : J → R) :
    A.submatrix id f *ᵥ x = A *ᵥ splittingInTheoremC_aux_merge f x := by
  funext i
  simp only [mulVec, dotProduct, splittingInTheoremC_aux_merge, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun j k ↦ A i j * (if f k = j then x k else 0))]
  simp [mul_ite]

private theorem splittingInTheoremC_aux_merge_circuit
    (circ : Circuit (kernel (M.submatrix id π)) z)
    (ne : P.submatrix id π *ᵥ z ≠ 0) :
    Circuit (kernel M) (splittingInTheoremC_aux_merge π z) := by
  have ker := splittingInTheoremC_aux_int.mp circ.2.1
  have inj : Set.InjOn π (Function.support z) := by
    intro i hi j hj eq
    by_contra diff
    let w := z - Pi.single i (z i) + Pi.single j (z i)
    have same {k} (A : Matrix (Fin k) I ℤ) :
        A.submatrix id π *ᵥ w = A.submatrix id π *ᵥ z := by
      have col : (A.submatrix id π).col i = (A.submatrix id π).col j := congrArg A.col eq
      unfold w
      rw [mulVec_add, mulVec_sub, mulVec_single, mulVec_single, col, sub_add_cancel]
    have nz : w ≠ 0 := fun zero ↦ ne (by rw [← same P, zero, mulVec_zero])
    have sub : Function.support (splittingInTheoremC_aux_vec w) ⊆ Function.support z := by
      intro k hk
      by_contra absent
      have ki : k ≠ i := fun e ↦ absent (e.symm ▸ hi)
      have kj : k ≠ j := fun e ↦ absent (e.symm ▸ hj)
      have zero : z k = 0 := by_contra absent
      exact hk (by simp [splittingInTheoremC_aux_vec, w, Pi.single_eq_of_ne ki, Pi.single_eq_of_ne kj, zero])
    have supp := circ.2.2.2 (splittingInTheoremC_aux_vec w) (by simpa [splittingInTheoremC_aux_vec, funext_iff] using nz)
      (splittingInTheoremC_aux_int.mpr ((same M).trans ker)) sub
    have active : splittingInTheoremC_aux_vec w i ≠ 0 := supp.symm.subset hi
    exact active (by simp [w, splittingInTheoremC_aux_vec, Pi.single_eq_of_ne diff])
  let u := splittingInTheoremC_aux_merge π z
  have source {j} (hj : u j ≠ 0) : ∃ i, π i = j ∧ z i ≠ 0 := by
    by_contra! vanish
    apply hj
    apply sum_eq_zero
    intro i _
    by_cases eq : π i = j
    · simp [eq, vanish i eq]
    simp [eq]
  rw [splittingInTheoremC_aux_read] at ker ne
  refine ⟨fun hz ↦ ne (by rw [hz, mulVec_zero]), splittingInTheoremC_aux_int.mpr ker, ?_, ?_⟩
  · apply Nat.eq_one_of_dvd_one
    rw [← circ.2.2.1]
    apply Finset.dvd_gcd
    intro i _
    by_cases hi : z i = 0
    · simp [hi]
    have d := gcd_dvd (s := univ) (f := fun j ↦ (u j).natAbs) (mem_univ (π i))
    have at_i : u (π i) = z i := by
      unfold u splittingInTheoremC_aux_merge
      rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
      intro j _ nj
      by_cases hj : z j = 0
      · simp [hj]
      exact ite_eq_right (fun eq ↦ nj (inj hj hi eq))
    rwa [at_i] at d
  intro y ny hy sub
  let w (i) := if z i = 0 then 0 else y (π i)
  have eq : splittingInTheoremC_aux_merge π w = y := by
    funext j
    by_cases hj : y j = 0
    · rw [hj]
      apply sum_eq_zero
      intro i _
      by_cases e : π i = j <;> simp [w, e, hj]
    obtain ⟨i,rfl,hi⟩ := source (sub hj)
    unfold splittingInTheoremC_aux_merge
    rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
    · exact ite_eq_right hi
    intro l _ nl
    by_cases hl : z l = 0
    · simp [w,hl]
    exact ite_eq_right (fun e ↦ nl (inj hl hi e))
  have nw : w ≠ 0 := by
    intro zero
    apply ny
    rw [← eq, zero]
    ext
    simp [splittingInTheoremC_aux_merge]
  have valid : w ∈ kernel (M.submatrix id π) := by
    change (overQ M).submatrix id π *ᵥ w = 0
    rw [splittingInTheoremC_aux_read, eq]
    exact hy
  have same := circ.2.2.2 w nw valid (fun i hi hz ↦ hi (by simp [w,hz]))
  refine Set.Subset.antisymm sub ?_
  intro j hj
  obtain ⟨i,rfl,hi⟩ := source hj
  have hn : w i ≠ 0 := same.symm.subset hi
  simpa [w,hi] using hn

private def splittingInTheoremC_aux_mul (A : Matrix (Fin m) I ℤ) (σ : I → ℤˣ) :=
  Matrix.of fun i j ↦ A i j * (σ j : ℤ)

private theorem splittingInTheoremC_aux_unsign {x : I → ℤ} (σ : I → ℤˣ)
    (hx : Circuit (kernel (splittingInTheoremC_aux_mul M σ)) x) :
    ∃ y, Circuit (kernel M) y ∧ P *ᵥ y = splittingInTheoremC_aux_mul P σ *ᵥ x := by
  let y := fun i ↦ (σ i : ℤ) * x i
  have read {a} (A : Matrix (Fin a) I ℤ) :
      A *ᵥ y = splittingInTheoremC_aux_mul A σ *ᵥ x := by
    ext i
    simp [mulVec, dotProduct, y, splittingInTheoremC_aux_mul, mul_assoc]
  have supp : Function.support y = Function.support x := by
    ext i
    simp [y, Units.ne_zero]
  have ny : y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.1
    exact fun h ↦ (show i ∈ Function.support y from supp.symm.subset hi) (congrFun h i)
  refine ⟨y, ⟨ny, splittingInTheoremC_aux_int.mpr ((read M).trans
    (splittingInTheoremC_aux_int.mp hx.2.1)), ?_, ?_⟩, read P⟩
  · have size (i) : (y i).natAbs = (x i).natAbs := by
      rcases Int.units_eq_one_or (σ i) with h|h <;> simp [y,h]
    rw [funext size]
    exact hx.2.2.1
  intro w nw hw sub
  let v := fun i ↦ ((σ i : ℤ) : ℚ) * w i
  have eq : Function.support v = Function.support w := by
    ext i
    simp [v, Units.ne_zero]
  have nv : v ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp nw
    exact fun h ↦ (show i ∈ Function.support v from eq.symm.subset hi) (congrFun h i)
  have kv : v ∈ kernel (splittingInTheoremC_aux_mul M σ) := by
    change overQ (splittingInTheoremC_aux_mul M σ) *ᵥ v = 0
    change overQ M *ᵥ w = 0 at hw
    rw [← hw]
    ext i
    apply Finset.sum_congr rfl
    intro j _
    rcases Int.units_eq_one_or (σ j) with h|h <;>
      simp [overQ, v, splittingInTheoremC_aux_mul,h]
  rw [supp] at sub ⊢
  rw [← eq] at sub ⊢
  exact hx.2.2.2 v nv kv sub

end

private theorem splittingInTheoremC_aux_packed {q t : ℕ} {S : TUBlocks n}
    (pack : S.linkGraph.PackingAtMost q) (M : Matrix (Fin m) (Fin r) ℤ)
    (P : Matrix (Fin S.v) (Fin r) ℤ) (B : Fin t → Finset (Fin r))
    (b : Fin t ↪ Fin S.t) (all : ∀ j, ∃ i, j ∈ B i) :
    (TUBlocks.mk m S.v t M P B (S.Λ ∘ b)).linkGraph.PackingAtMost q := by
  let U : TUBlocks r := ⟨m, S.v, t, M, P, B, S.Λ ∘ b⟩
  let L := {e : U.Link // U.IsLink e}
  have src (e : L) : ∃ i, e.val.source = Sum.inl i := by
    have h := e.property.2
    cases h' : e.val.source with
    | inl i => exact ⟨i,rfl⟩
    | inr j =>
      rw [h'] at h
      obtain ⟨i,hi⟩ := all j
      exact (h.1 i hi).elim
  choose c hc using src
  let f (e : L) : S.Link := ⟨.inl (b (c e)), e.val.u, e.val.w, e.val.a, e.val.b⟩
  have valid (e : L) : S.IsLink (f e) := by
    have h := e.property.2
    rw [hc e] at h
    exact ⟨e.property.1,h⟩
  let j : L → {e : S.Link // S.IsLink e} := fun e ↦ ⟨f e, valid e⟩
  have inj : Function.Injective j := by
    intro e a h
    have eq : f e = f a := congrArg Subtype.val h
    have h₁ : c e = c a := b.injective (Sum.inl.inj (congrArg TUBlocks.Link.source eq))
    have h₂ := (hc e).trans ((congrArg Sum.inl h₁).trans (hc a).symm)
    have h₃ : e.val.u = a.val.u := congrArg (fun x : S.Link ↦ x.u) eq
    have h₄ : e.val.w = a.val.w := congrArg (fun x : S.Link ↦ x.w) eq
    have h₅ : e.val.a = a.val.a := congrArg (fun x : S.Link ↦ x.a) eq
    have h₆ : e.val.b = a.val.b := congrArg (fun x : S.Link ↦ x.b) eq
    apply Subtype.ext
    generalize e.val = x at h₂ h₃ h₄ h₅ h₆ ⊢
    generalize a.val = y at h₂ h₃ h₄ h₅ h₆ ⊢
    cases x; cases y
    congr
  let lift (C : U.linkGraph.Cycle) : S.linkGraph.Cycle :=
    ⟨C.length, C.positive, C.vertex, C.edge.trans ⟨j,inj⟩, C.follows⟩
  rintro ⟨C, neg, dis⟩
  exact pack ⟨fun i ↦ lift (C i), neg, dis⟩

private theorem splittingInTheoremC_aux_system {S : TUBlocks n} {q : ℕ} (hs : S.System)
    (pack : S.linkGraph.PackingAtMost q) (π : Fin r → Fin n) (σ : Fin r → ℤˣ) (hr : 0 < r) :
    ∃ U : TUBlocks r, U.System ∧ U.linkGraph.PackingAtMost q ∧
      kernel (U.M.fromRows U.P) =
        kernel (SignedCopies.orient ((S.M.fromRows S.P).submatrix id π) (fun j ↦ σ j)) := by
  let H := univ.filter fun i ↦ ∃ j, π j ∈ S.part i
  let b : Fin H.card ↪ Fin S.t := (H.orderEmbOfFin rfl).toEmbedding
  let B (i : Fin H.card) := univ.filter fun j ↦ π j ∈ S.part (b i)
  let M := splittingInTheoremC_aux_mul (S.M.submatrix id π) σ
  let P := splittingInTheoremC_aux_mul (S.P.submatrix id π) σ
  let U : TUBlocks r := ⟨S.m,S.v,H.card,M,P,B,S.Λ ∘ b⟩
  have eq (j i) : j ∈ B i ↔ π j ∈ S.part (b i) := by simp [B]
  have find {i : Fin S.t} {j} (h : π j ∈ S.part i) : ∃ a, b a = i := by
    let v : H := ⟨i,mem_filter.mpr ⟨mem_univ _,j,h⟩⟩
    let e := H.orderIsoOfFin rfl
    exact ⟨e.symm v,congrArg Subtype.val (e.apply_symm_apply v)⟩
  have all (j) : ∃ i, j ∈ B i := by
    obtain ⟨i,hi⟩ := hs.2.1 (π j)
    obtain ⟨a,rfl⟩ := find hi
    exact ⟨a,(eq j a).mpr hi⟩
  refine ⟨U, ⟨?_,all,fun i ↦ hs.2.2.1 (b i),?_⟩,
    splittingInTheoremC_aux_packed pack M P B b all, ?_⟩
  · refine ⟨fun i ↦ ⟨?_,?_⟩, ?_, ?_⟩
    · have h : b i ∈ H := ((H.orderIsoOfFin rfl) i).property
      obtain ⟨j,hj⟩ := (mem_filter.mp h).2
      exact ⟨j,(eq j i).mpr hj⟩
    · have tu := (minorBoundOfSystem_aux_Proof.minorBoundOfSystem_aux_private
        (S := S) ⟨hs.1,hs.2.1,hs.2.2.2⟩).submatrix id π
      have t : TU M := by
        have mat : M = Matrix.of (fun i j ↦ ((1 : ℤˣ) : ℤ) * S.M.submatrix id π i j *
            (σ j : ℤ)) := by ext; simp [M,splittingInTheoremC_aux_mul]
        rw [mat]
        exact Polyhedra.tu_signs tu (fun _ ↦ 1) σ
      exact t.submatrix id _
    · intro i j ne
      exact disjoint_left.mpr fun l h h' ↦ disjoint_left.mp (hs.1.2.1 (b.injective.ne ne))
        ((eq l i).mp h) ((eq l j).mp h')
    · intro a
      obtain ⟨i,hi⟩ := hs.1.2.2 a
      by_cases h : ∃ j, π j ∈ S.part i
      · obtain ⟨j,hj⟩ := h
        obtain ⟨u,rfl⟩ := find hj
        refine ⟨u,fun l hl ↦ ?_⟩
        change S.M a (π l) * (σ l : ℤ) = 0
        rw [hi _ (mt (eq l u).mpr hl), zero_mul]
      obtain ⟨u,_⟩ := all ⟨0,hr⟩
      refine ⟨u,fun l _ ↦ ?_⟩
      change S.M a (π l) * (σ l : ℤ) = 0
      rw [hi _ (fun h' ↦ h ⟨l,h'⟩), zero_mul]
  · intro i z hz
    let p : B i → S.part (b i) := fun j ↦ ⟨π j,(eq j i).mp j.property⟩
    let s : B i → ℤˣ := fun j ↦ σ j
    obtain ⟨y,cy,ey⟩ := splittingInTheoremC_aux_unsign
      (M := (S.block (b i)).submatrix id p) (P := (S.coupling (b i)).submatrix id p) s hz
    change U.coupling i *ᵥ z = 0 ∨ _
    by_cases zero : U.coupling i *ᵥ z = 0
    · exact Or.inl zero
    have ne : (S.coupling (b i)).submatrix id p *ᵥ y ≠ 0 := fun h ↦ zero (ey.symm.trans h)
    have circ := splittingInTheoremC_aux_merge_circuit cy ne
    rw [splittingInTheoremC_aux_read] at ey
    change _ = U.coupling i *ᵥ z at ey
    rw [← ey]
    exact hs.2.2.2 _ _ circ
  · have e : U.M.fromRows U.P =
        SignedCopies.orient ((S.M.fromRows S.P).submatrix id π) (fun j ↦ σ j) := by
      ext (i|i) j <;> rfl
    rw [e]

private theorem splittingInTheoremC_aux_comap {I : Type} (A : Matrix I (Fin n) ℤ)
    (C : Matrix (Fin n) (Fin r) ℤ) :
    kernel (A * C) = (kernel A).comap (overQ C).mulVecLin := by
  ext x
  change overQ (A * C) *ᵥ x = 0 ↔ overQ A *ᵥ overQ C *ᵥ x = 0
  rw [mulVec_mulVec, overQ, Matrix.map_mul]; rfl

private theorem splittingInTheoremC_aux_pull {I J : Type} [Fintype I] [Fintype J]
    {T : Matrix (Fin m) I ℤ} (tu : TUKernel (kernel T)) (f : J → I) :
    TUKernel (kernel (T.submatrix id f)) := by
  obtain ⟨l,U,reg,eq⟩ := tu
  have dual : Shared.Binary.dual (Cap.rowSpace T) =
      Shared.Binary.dual (Cap.rowSpace U) :=
    (Cap.dual_rowSpace T).trans (eq.trans (Cap.dual_rowSpace _).symm)
  have rows : Cap.rowSpace T = Cap.rowSpace U := by
    simpa only [Shared.Binary.dual_dual] using congrArg Shared.Binary.dual dual
  have read {a} (M : Matrix (Fin a) I ℤ) :
      Cap.rowSpace (M.submatrix id f) = Replication.copies (Cap.rowSpace M) f :=
    Replication.span_read M _
  refine ⟨_,U.submatrix id f,reg.submatrix id f,?_⟩
  exact (Cap.dual_rowSpace _).symm.trans ((congrArg Shared.Binary.dual
    ((read T).trans ((congrArg (fun X ↦ Replication.copies X f) rows).trans (read U).symm))).trans
      (Cap.dual_rowSpace _))

private theorem splittingInTheoremC_aux_reindex {I : Type} [Fintype I]
    (T : Matrix (Fin m) I ℤ) (e : Fin n ≃ I)
    (one : 1 ∈ kernel T) (few : FewWords (kernel T) k) :
    1 ∈ kernel (T.submatrix id e) ∧ FewWords (kernel (T.submatrix id e)) k := by
  have eq (x : I → ℚ) : overQ (T.submatrix id e) *ᵥ (x ∘ e) = overQ T *ᵥ x := by
    funext i
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  refine ⟨(eq 1).trans one, ?_⟩
  rintro ⟨y,words,dis⟩
  refine few ⟨fun a ↦ y a ∘ e.symm, fun a ↦ ?_, fun a b ab ↦ ?_⟩
  · refine ⟨fun i ↦ (words a).1 _, ?_, ?_⟩
    · exact fun zero ↦ (words a).2.1 (funext fun j ↦ by
        simpa using congrFun zero (e j))
    · change overQ T *ᵥ splittingInTheoremC_aux_vec (y a ∘ e.symm) = 0
      rw [← eq, show splittingInTheoremC_aux_vec (y a ∘ e.symm) ∘ e = splittingInTheoremC_aux_vec (y a) by ext; simp [splittingInTheoremC_aux_vec]]
      exact (words a).2.2
  · exact Set.disjoint_left.mpr fun i h g ↦ Set.disjoint_left.mp (dis ab)
      (show e.symm i ∈ Function.support (y a) from h) g

private theorem splittingInTheoremC_aux_pins {q p : ℕ}
    (pins : ∀ {a} (U : TUBlocks a), U.System →
      let R := kernel (U.M.fromRows U.P)
      1 ∈ R → FewWords R k → U.linkGraph.PackingAtMost q → LeavesTUKernel R p)
    {S : TUBlocks n} (hs : S.System) (pack : S.linkGraph.PackingAtMost q)
    {Θ : Matrix (Fin m) (Fin n) ℤ} (space : kernel Θ = kernel (S.M.fromRows S.P))
    {C : Matrix (Fin n) (Fin r) ℤ} (hc : CopyMatrix C)
    {J : Set (Fin r)} (ne : J.Nonempty)
    (one : 1 ∈ sect (kernel (Θ * C)) J) (few : FewWords (sect (kernel (Θ * C)) J) k)
    (ε : Fin r → ℤˣ) :
    ∃ P : Set (Fin r), P ⊆ J ∧ P.ncard ≤ p ∧
      TUKernel (sect (kernel (Θ * C * signs ε)) (J \ P)) := by
  let a := Fintype.card J
  let e : Fin a ≃ J := (Fintype.equivFin J).symm
  let g : Fin a → Fin r := Subtype.val ∘ e
  have pos : 0 < a := Fintype.card_pos_iff.mpr ne.to_subtype
  choose π s hs' using hc.1
  obtain ⟨U,hU,pack',ker⟩ := splittingInTheoremC_aux_system hs pack (π ∘ g) (s ∘ g) pos
  let A := S.M.fromRows S.P
  let L := Θ * C
  have mat : SignedCopies.orient (A.submatrix id (π ∘ g)) (fun j ↦ (↑((s ∘ g) j) : ℤ)) =
      (A * C).submatrix id g := by
    ext i j
    have col (l) : C l (g j) = signedUnit (π (g j)) (s (g j)) l := congrFun (hs' (g j)) l
    rw [submatrix_apply, Matrix.mul_apply]
    simp [SignedCopies.orient, col, signedUnit, mul_ite]
  have same : kernel L = kernel (A * C) := by
    unfold L
    rw [splittingInTheoremC_aux_comap, splittingInTheoremC_aux_comap, space]
  have project : kernel (U.M.fromRows U.P) = kernel (L.submatrix id g) := by
    rw [ker, mat]
    have h : kernel ((A * C).submatrix id g) = (kernel (A * C)).comap
        (overQ ((1 : Matrix (Fin r) (Fin r) ℤ).submatrix id g)).mulVecLin := by
      rw [← splittingInTheoremC_aux_comap]
      congr 1
      ext; simp [Matrix.mul_apply, Matrix.one_apply]
    rw [h, ← same, ← splittingInTheoremC_aux_comap]
    have eq : L * (1 : Matrix (Fin r) (Fin r) ℤ).submatrix id g = L.submatrix id g := by
      ext; simp [Matrix.mul_apply, Matrix.one_apply]
    rw [eq]
  rw [splittingInTheoremC_aux_sect] at one few
  obtain ⟨mo,lim⟩ := splittingInTheoremC_aux_reindex _ e one few
  change 1 ∈ kernel (L.submatrix id g) at mo
  change FewWords (kernel (L.submatrix id g)) k at lim
  rw [← project] at mo lim
  obtain ⟨Z,size,tu,_⟩ := pins U hU mo lim pack'
  rw [project, splittingInTheoremC_aux_sect] at tu
  let P := g '' Z
  have sub : P ⊆ J := by rintro _ ⟨i,_,rfl⟩; exact (e i).property
  refine ⟨P,sub,(Set.ncard_image_le).trans size,?_⟩
  have inv (i : ↥(J \ P)) : g (e.symm ⟨i.val,i.property.1⟩) = i.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨i.val,i.property.1⟩)
  let f : ↥(J \ P) → ↥(Zᶜ) := fun i ↦ ⟨e.symm ⟨i.val,i.property.1⟩,
    fun h ↦ i.property.2 ⟨_,h,inv i⟩⟩
  have eq : ((L.submatrix id g).submatrix id (Subtype.val : ↥(Zᶜ) → _)).submatrix id f =
      L.submatrix id (Subtype.val : ↥(J \ P) → _) := by
    ext i j
    exact congrArg (L i) (inv j)
  have reg := splittingInTheoremC_aux_pull tu f
  rw [eq] at reg
  have signed := fewZeroPins_aux_signed reg (fun i ↦ ε i.val)
  rw [fewZeroPins_aux_sign_eq] at signed
  rw [splittingInTheoremC_aux_sect]
  have sign : (Θ * C * signs ε).submatrix id (Subtype.val : ↥(J \ P) → _) =
      Matrix.of (fun i j ↦ L i j.val * (ε j.val : ℤ)) := by
    ext; simp [signs, Matrix.mul_diagonal,L]
  rw [sign]
  exact signed

private theorem splittingInTheoremC_aux_fixed (k q D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {n m} (S : TUBlocks n) (b : Bool) (Θ : Matrix (Fin m) (Fin n) ℤ)
      (F : Matrix (Fin k) (Fin n) ℤ), S.System → S.Independent → S.linkGraph.PackingAtMost q →
      kernel Θ = S.space b → MaxMinors (Θ.fromRows F) D → SplittingBound (kerZ Θ) F B := by
  obtain ⟨δ,s,pos,small,hs,round⟩ :=
    Shared.splittingInTheoremC_aux_Proof.splittingInTheoremC_aux_sectionRounding k D hk hD
  obtain ⟨c,hc,move⟩ := tuSectionForRowSpaces k D q k hk hD
  obtain ⟨p,pins⟩ := (fewZeroPins k hk).2 q
  let ρ : ℝ := min (δ / (p+1 : ℝ)) (δ / (2*c))
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp' : 0 < 2*c := by positivity
  have hρ : 0 < ρ := lt_min (div_pos pos hp) (div_pos pos hp')
  have load : ((p : ℝ)+1) * ρ ≤ δ := (le_div_iff₀' hp).mp (min_le_left _ _)
  have low : ρ ≤ δ := by nlinarith [show (0:ℝ) ≤ p by positivity]
  have cm : c * (2 * ρ) ≤ δ := by
    have h : 2*c*ρ ≤ δ := (le_div_iff₀' hp').mp (min_le_right _ _)
    linarith
  obtain ⟨B,split⟩ := splittingFromSignedCopies k s ρ hk hs hρ (low.trans small)
  refine ⟨B+1, by omega, ?_⟩
  intro n m S b Θ F hS hi pack eq bound
  suffices test : CopyTest Θ F ρ s by
    refine ⟨by omega, ?_⟩
    intro z hz u hu a ha he
    obtain ⟨r,y,hy,hw⟩ := (split Θ F test).2.2 z hz u hu a ha he
    refine ⟨r,y,hy,fun i ↦ ?_⟩
    obtain ⟨j,hj,hj'⟩ := hw i
    exact ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩,hj'⟩
  intro r C cp J R one few ε T W x px tx sub nx v wx
  have joint : MaxMinors (T.fromRows W) D := by
    have e : T.fromRows W = (Θ.fromRows F) * C * signs ε := by
      ext (i|i) j <;> simp [T,W,Matrix.mul_apply]
    rw [e]
    exact splittingInTheoremC_aux_copies bound cp ε
  have on : On J.toFinset x := by
    intro i h
    exact Classical.byContradiction fun ne ↦ h (Set.mem_toFinset.mpr (sub ne))
  have box (i) : 0 ≤ x i ∧ x i ≤ ρ := by
    have u := (pi_norm_le_iff_of_nonneg hρ.le).mp nx i
    exact ⟨px i,(le_abs_self _).trans u⟩
  have level : realMatrix W *ᵥ x = (s : ℝ) • realGain v := by
    rw [show realMatrix W = realMat W from rfl,wx]
    ext; simp [intVec,realGain]
  have solve (A P : Set (Fin r)) [Fintype ↥(A \ P)] (incl : A ⊆ J) (inside : P ⊆ A)
      (tu : TUKernel (sect (kernel T) (A \ P)))
      (y : Fin r → ℝ) (supp : On A.toFinset y) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ δ)
      (budget : (∑ i ∈ P.toFinset, y i) ≤ δ)
      (ty : realMatrix T *ᵥ y = 0) (wy : realMatrix W *ᵥ y = (s : ℝ) • realGain v) :
      ∃ z, Binary z ∧ T *ᵥ z = 0 ∧ Function.support z ⊆ J ∧ W *ᵥ z = s • v := by
    have cap := splittingInTheoremC_aux_cap (A \ P) tu
    rw [show (A \ P).toFinset = A.toFinset \ P.toFinset by ext; simp] at cap
    obtain ⟨z,hz,bz,tz,wz⟩ := round T W joint A.toFinset P.toFinset
      (fun i h ↦ Set.mem_toFinset.mpr (inside (Set.mem_toFinset.mp h))) cap y v supp hy budget ty wy
    refine ⟨z,bz,tz,?_,by simpa using wz⟩
    intro i h
    have a : i ∈ A.toFinset \ P.toFinset := Classical.byContradiction fun e ↦ h (hz i e)
    exact incl (Set.mem_toFinset.mp (mem_sdiff.mp a).1)
  cases b with
  | true =>
    by_cases ne : J.Nonempty
    · obtain ⟨P,hP,size,tu⟩ := splittingInTheoremC_aux_pins pins hS pack
        (Θ := Θ) (J := J) eq cp ne one few ε
      refine solve J P Set.Subset.rfl hP tu x on (fun i ↦ ⟨px i,(box i).2.trans low⟩) ?_ tx level
      calc
        ∑ i ∈ P.toFinset, x i ≤ ∑ _i ∈ P.toFinset, ρ := sum_le_sum fun i _ ↦ (box i).2
        _ = (P.ncard : ℝ) * ρ := by rw [sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card']
        _ ≤ ((p:ℝ)+1)*ρ := mul_le_mul_of_nonneg_right (by
            have : (P.ncard : ℝ) ≤ p := by exact_mod_cast size
            linarith) hρ.le
        _ ≤ δ := load
    have zero : x = 0 := funext fun i ↦ Classical.byContradiction fun e ↦ ne ⟨_,sub e⟩
    rw [zero,mulVec_zero] at wx
    refine ⟨0,fun _ ↦ Or.inl rfl,mulVec_zero _,by simp,?_⟩
    rw [mulVec_zero]
    simpa [intVec,funext_iff] using wx
  | false =>
    have sp : kernel (Θ * C) = (row (S.M.fromRows S.P)).comap (overQ C).mulVecLin := by
      rw [splittingInTheoremC_aux_comap,eq]; rfl
    have sign : signedSpace (kernel (Θ * C)) ε = kernel T := by
      rw [fewZeroPins_aux_sign_eq]
      have e : T = Matrix.of (fun i j ↦ (Θ * C) i j * (ε j : ℤ)) := by
        ext; simp [T, signs, Matrix.mul_diagonal]
      rw [e]
    obtain ⟨full,delta⟩ := splittingInTheoremC_aux_delta joint
    have select := move S C J ε T W hS hi pack cp
    dsimp only at select
    rw [← sp,sign] at select
    let rhs : Fin m ⊕ Fin k → ℤ := Sum.elim 0 (s • v)
    have total : realMatrix (T.fromRows W) *ᵥ x = fun i ↦ (rhs i : ℝ) := by
      funext i
      cases i with
      | inl i => exact (congrFun tx i).trans Int.cast_zero.symm
      | inr i => exact congrFun wx i
    obtain ⟨y,py,sy,ny,hy⟩ := tuSectionForRowSpaces_aux_approx joint rhs J.toFinset x on
      hρ.le (low.trans small) box total
    have ty : y ∈ kernel T := by
      change overQ T *ᵥ y = 0
      exact funext fun i ↦ (congrFun hy (.inl i)).trans Int.cast_zero
    have wy : overQ W *ᵥ y = intVec ℚ (s • v) := funext fun i ↦ congrFun hy (.inr i)
    have sJ : Function.support y ⊆ J :=
      fun i h ↦ Classical.byContradiction fun hn ↦ h (sy i (mt Set.mem_toFinset.mp hn))
    have le : c * ‖y‖ ≤ δ := (mul_le_mul_of_nonneg_left ny hc.le).trans cm
    obtain ⟨A,hA,z,tz,pz,sz,wz,nz,tu⟩ := select one few rfl full delta y ty py sJ ⟨_,wy⟩
      ((le_div_iff₀' hc).mpr (le.trans small))
    let u := fun i ↦ (z i : ℝ)
    have transport (J K : Set (Fin r)) [Fintype J] [Fintype K] (e : J = K)
        (h : TUKernel (sect (kernel T) J)) : TUKernel (sect (kernel T) K) := by
      subst K
      convert h using 1
    refine solve A ∅ (hA.trans sJ) (Set.empty_subset _) (transport A _ (by simp) tu)
      u ?_ ?_ (by simpa using pos.le) ?_ ?_
    · intro i hi'
      exact Rat.cast_eq_zero.mpr (Classical.byContradiction fun hn ↦ hi' (Set.mem_toFinset.mpr (sz hn)))
    · intro i
      refine ⟨by unfold u; exact_mod_cast (show 0 ≤ z i from pz i), ?_⟩
      have bd := (pi_norm_le_iff_of_nonneg pos.le).mp (nz.trans le) i
      rw [← Rat.norm_cast_real] at bd
      exact (le_abs_self _).trans bd
    · change overQ T *ᵥ z = 0 at tz
      funext i
      have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (congrFun tz i)
      simpa [u,realMatrix,overQ,mulVec,dotProduct] using h
    · rw [wy] at wz
      funext i
      have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (congrFun wz i)
      simpa [u,realMatrix,overQ,mulVec,dotProduct,intVec,realGain] using h

private theorem splittingInTheoremC_aux_dim {I : Type} [Fintype I]
    {L : RationalSpace (Fin n)} {A : Matrix (Fin n) I ℤ} (h : LatticeBasis A L) :
    finrank ℚ L = Fintype.card I := by
  have h' := splittingInTheoremC_aux_basis h
  exact (congrArg (fun V : RationalSpace (Fin n) ↦ finrank ℚ V) h'.2.symm).trans
    (finrank_span_eq_card h'.1)

end splittingInTheoremC_aux_data
open splittingInTheoremC_aux_data in
/-- Claim 18.A (Splitting in the proof of Theorem C). The rows of Θ (Θᵀ in the paper)
form a lattice basis of Rᗮ. For any extension by k₀ ≥ 1 rows F to a lattice basis of Zᗮ,
splitting in Rℤ along F has a bound depending only on D, h and q. The codimension gives
k₀ and μ(Z) bounds the maximal minors of the stack. Lemma 2.7 separately gives short rows
for bounding the number of levels in the pricing algorithm. -/
theorem splittingInTheoremC (D h q : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℕ, ∀ {n m k₀ : ℕ} (S : TUBlocks n) (useKernel : Bool) (Z : RationalSpace (Fin n))
      (Θ : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k₀) (Fin n) ℤ),
      S.System → S.Independent → S.linkGraph.PackingAtMost q →
      let R := S.space useKernel
      Z ≤ R → finrank ℚ R - finrank ℚ Z ≤ h → μ Z ≤ D →
      1 ≤ k₀ → LatticeBasis Θᵀ (dual R) → LatticeBasis (Θ.fromRows F)ᵀ (dual Z) →
      SplittingBound (lattice R) F B := by
  choose B pos solve using fun i : Fin h ↦
    splittingInTheoremC_aux_fixed (i.val+1) q D (Nat.succ_pos _) hD
  let b := Finset.univ.sup B
  refine ⟨b+1, ?_⟩
  intro n m k S choice Z Θ F hS hi pack R _ cod cap hk basis basis'
  have kh : k ≤ h := by
    have hr := splittingInTheoremC_aux_dim basis
    have hz := splittingInTheoremC_aux_dim basis'
    rw [Fintype.card_fin,dual_eq] at hr
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,dual_eq] at hz
    have dr := Shared.Binary.finrank_add_finrank_dual R
    have dz := Shared.Binary.finrank_add_finrank_dual Z
    omega
  have delta := (splittingInTheoremC_aux_minors _ Z basis' cap).2
  have space := splittingInTheoremC_aux_eq basis
  have latticeEq : lattice R = kerZ Θ := by
    ext x
    change intVec ℚ x ∈ R ↔ Θ *ᵥ x = 0
    rw [← space]
    exact splittingAndRounding_aux_kernel
  rw [latticeEq]
  have full : LinearIndependent ℚ (overQ (Θ.fromRows F)).row :=
    (splittingInTheoremC_aux_basis basis').1
  have bound : Shared.Gain.MaxMinors (Θ.fromRows F) D := by
    have a := largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max full
    exact ⟨a.pivot,fun i ↦ (a.bound i).trans ((rankMinorMax_le_iff _ _).mpr delta)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let i : Fin h := ⟨k,kh⟩
  have le : B i ≤ b := Finset.le_sup (f := B) (Finset.mem_univ i)
  have split := solve i S choice Θ F hS hi pack space bound
  refine ⟨by omega, ?_⟩
  intro z hz u hu a ha he
  obtain ⟨r,y,hy,hw⟩ := split.2 z hz u hu a ha he
  refine ⟨r,y,hy,fun j ↦ ?_⟩
  obtain ⟨l,hl,hl'⟩ := hw j
  exact ⟨l,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1,
    (Finset.mem_Icc.mp hl).2.trans (le.trans (Nat.le_succ _))⟩,hl'⟩

end GroupOptimization.DeltaModularIP.StableBox
end
