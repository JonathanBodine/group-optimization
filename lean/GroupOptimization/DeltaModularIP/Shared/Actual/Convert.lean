import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestForm
import GroupOptimization.DeltaModularIP.Shared.Program.ReuseRegularAdapter
import GroupOptimization.DeltaModularIP.Shared.Trace.Cost

/-! # Signed incidence readings on actual graph vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

def readings (K : Type) [Field K] (A : Matrix (Fin N) (Fin m) ℤ) :=
  Submodule.span K (Set.range (A.map (Int.castRingHom K)).col)

def Defect (A : Matrix (Fin N) (Fin m) ℤ) (k : ℕ) :=
  ∀ S : Set (Fin N), finrank ℚ (project (readings ℚ A) S) ≤
    finrank (ZMod 2) (project (readings (ZMod 2) A) S) + k

/-- Original relations may have arbitrary rational coefficients.
Only the number of vertices on which they are visible is bounded. -/
def thin (A : Matrix (Fin N) (Fin m) ℤ) (r : Fin N → ℚ) (d : ℕ) :=
  #{v | (A.map (Int.castRingHom ℚ)).col v ⬝ᵥ r ≠ 0} ≤ d

def keep (A : Matrix (Fin N) (Fin m) ℤ) (R : Set (Fin N → ℚ)) : Finset (Fin m) :=
  {v | ∀ r ∈ R, (A.map (Int.castRingHom ℚ)).col v ⬝ᵥ r = 0}

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Keeping a binary column basis among the allowed vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

def Retains (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m))
    (s : Fin p → Fin m) :=
  Injective s ∧ (∀ i, s i ∈ S) ∧ grounded (A.submatrix id s) ∧
    finrank (ZMod 2) (readings (ZMod 2) A) ≤ p + (m - S.card) ∧
    ∀ E : Set (Fin N), finrank (ZMod 2) (project (readings (ZMod 2) A) E) ≤
      finrank (ZMod 2) (project (readings (ZMod 2) (A.submatrix id s)) E) + (m - S.card)

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Binary column selection with simultaneous bounds on all projections -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix Module Binary Gain.Reading

private theorem rank_bound {I : Type} [Fintype I]
    (U W D : Submodule (ZMod 2) (I → ZMod 2)) (covered : U ≤ W ⊔ D) :
    finrank (ZMod 2) U ≤ finrank (ZMod 2) W + finrank (ZMod 2) D := by
  exact (Submodule.finrank_mono covered).trans ((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq W D))

theorem select :
    open Finset Function Cap Saturation in
    open scoped Classical in
    ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) →
      ∀ S : Finset (Fin m), ∃ (p : ℕ) (s : Fin p → Fin m), Retains A S s := by
  classical
  intro N m A simple S
  let col := (A.map (Int.castRingHom (ZMod 2))).col
  let v : ↥S → Fin N → ZMod 2 := fun j ↦ col j.val
  obtain ⟨I,g,inj,spans,ind⟩ := exists_linearIndependent' (ZMod 2) v
  let _ : Finite I := Finite.of_injective g inj
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let s : Fin (Fintype.card I) → Fin m := fun i ↦ (g (e i)).val
  have si : Function.Injective s := Subtype.val_injective.comp (inj.comp e.injective)
  let M := (A.submatrix id s).map (Int.castRingHom (ZMod 2))
  have independent : LinearIndependent (ZMod 2) M.col := ind.comp e e.injective
  let W := readings (ZMod 2) (A.submatrix id s)
  have span : W = Submodule.span (ZMod 2) (Set.range v) := by
    change Submodule.span (ZMod 2) (Set.range ((v ∘ g) ∘ e)) = _
    rw [e.surjective.range_comp,spans]
  let D := Submodule.span (ZMod 2) (col '' (↑S : Set (Fin m))ᶜ)
  have small : finrank (ZMod 2) D ≤ m - S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans
      (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_compl,Nat.card_fin,Set.ncard_coe_finset]
  have covered : readings (ZMod 2) A ≤ W ⊔ D := by
    rw [span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ S
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,hj,rfl⟩)
  refine ⟨_,s,si,fun i ↦ (g (e i)).property,?_,?_,?_⟩
  · apply (criterion _ (Core.simple_select simple si)).mpr
    have inject : Function.Injective M.mulVec := mulVec_injective_iff.mpr independent
    exact fun x hx ↦ inject (hx.trans (mulVec_zero M).symm)
  · have dim : finrank (ZMod 2) W = Fintype.card I := by
      rw [span,← spans,finrank_span_eq_card ind]
    exact (rank_bound _ _ _ covered).trans (Nat.add_le_add dim.le small)
  intro E
  have inc := Submodule.map_mono (f := restrictCoords (ZMod 2) E) covered
  rw [Submodule.map_sup] at inc
  exact (rank_bound _ _ _ inc).trans
    (Nat.add_le_add_left ((Submodule.finrank_map_le _ _).trans small) _)

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Defect, cap and exact relations after selecting actual vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

structure Solution (L : Submodule ℚ (Fin N → ℚ)) (R : Set (Fin N → ℚ))
    (A : Matrix (Fin N) (Fin m) ℤ) (b q : ℕ) : Prop where
  simple : ∀ e, Simple (A e)
  root : grounded A
  exactRelations : ∀ r ∈ R, r ∈ dual (readings ℚ A)
  near : distance L (readings ℚ A) ≤ b
  cap : rho (readings ℚ A) ≤ 2 ^ q
  packing : Stable.Clause.Packing (physical A) q

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # The actual-vertex signed lift, with arbitrary bounded-support relations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open StarRepair Subdivision

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

def Exact (a z : Fin N → Fin m) (s : Fin p → Fin m)
    (B : Matrix (Fin N) (Fin p) ℤ) :=
  ∀ e i, B e i ≠ 0 ↔ e ∈ star a z (s i)

def touches (a z : Fin N → Fin m) (r : Fin N → ℚ) : Finset (Fin m) :=
  {v | ∃ e ∈ star a z v, r e ≠ 0}

def defectBound (D k : ℕ) :=
  ForestLift.editBound D k + Nat.log 2 D + (k + 4 * (D * budget D k))

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Computing the grounded selection on the integer machine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {N m p t d b : ℕ} {A : Matrix (Fin N) (Fin m) ℤ}
    {L : Submodule ℚ (Fin N → ℚ)} {B : Matrix (Fin b) (Fin N) ℤ}

def slots (S : Finset (Fin m)) : Fin S.card → Fin m := S.orderEmbOfFin rfl

def restrictTo (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m)) :=
  A.submatrix id (slots S)

def answer (s : Fin p → Fin m) (Y : Matrix (Fin N) (Fin p) ℤ) : Value :=
  .pair (Path.labels s) (raw Y)

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Finding a signed matrix before relation repair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision

variable {N m p r b D k d : ℕ}
    {H : Matrix (Fin r) (Fin N) ℤ} {a z : Fin N → Fin m}
    {A : Matrix (Fin N) (Fin m) ℤ} {B : Fin b → Fractions N}

structure Preliminary (D k : ℕ) (L : Submodule ℚ (Fin N → ℚ))
    (a z : Fin N → Fin m) (A : Matrix (Fin N) (Fin m) ℤ) : Prop where
  simple : ∀ e, Simple (A e)
  near : distance L (readings ℚ A) ≤ ForestLift.editBound D k
  gap : Defect A (defectBound D k)
  shape : ∃ S : Finset (Fin m), ∀ e v, A e v ≠ 0 ↔ v ∉ S ∧ e ∈ star a z v

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Uniform signed lift for any list of rational relations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision

variable {N m p r b D k d : ℕ}
    {H : Matrix (Fin r) (Fin N) ℤ} {a z : Fin N → Fin m}
    {A : Matrix (Fin N) (Fin m) ℤ} {B : Fin b → Fractions N}

def listData (B : Fin b → Fractions N) := Value.vec b fun j ↦ .fractions (B j)

def listed (B : Fin b → Fractions N) := Set.range fun j ↦ (B j).val

def problem (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → Fractions N) := Value.pair (StarCode.pack H a z) (listData B)

/-- The matrix is returned in vertex-by-label order, including the empty case. -/
def result (s : Fin p → Fin m) (Y : Matrix (Fin N) (Fin p) ℤ) :=
  Value.pair (Path.labels s) (.integerMatrix Yᵀ)

def correct (D k d : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → Fractions N) (out : Value) :=
  let t := ForestLift.editBound D k
  let q := defectBound D k + d*t
  ∃ (p : ℕ) (s : Fin p → Fin m) (Y : Matrix (Fin N) (Fin p) ℤ),
    out = result s Y ∧ Injective s ∧ Exact a z s Y ∧
      Solution (Cap.rowSpace H) (listed B) Y (t + q) q

def allowed (d : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → Fractions N) :=
  ∀ w ∈ listed B, w ∈ dual (Cap.rowSpace H) ∧ (touches a z w).card ≤ d

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Signed lift inputs and their size measure -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open IP StarRepair Subdivision

structure Input (D k d : ℕ) where
  N : ℕ
  m : ℕ
  r : ℕ
  b : ℕ
  H : Matrix (Fin r) (Fin N) ℤ
  a : Fin N → Fin m
  z : Fin N → Fin m
  B : Fin b → Fractions N
  full : LinearIndependent ℚ (overQ H).row
  cap : rho (Cap.rowSpace H) ≤ D
  close : distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k
  support : allowed d H a z B

variable {D k d : ℕ}

def Input.size (I : Input D k d) := I.N + I.m + I.r + I.b
def Input.src (I : Input D k d) := problem I.H I.a I.z I.B
def Input.accept (I : Input D k d) := correct D k d I.H I.a I.z I.B

theorem labelWords {Ω : Type} {L N m : Ω → ℕ} (a : ∀ i, Fin (N i) → Fin (m i))
    (n : Time L N) (v : Time L m) :
    Time L (fun i ↦ (Path.labels (a i)).words) := by
  simp only [Path.labels,Value.words]
  refine (((n.mul v).add n).add (.const 1)).mono fun i ↦ ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _e : Fin (N i), m i := Finset.sum_le_sum fun e _ ↦ (a i e).isLt
    _ = _ := by simp

theorem Input.words :
    Time (@Input.size D k d) (fun I ↦ I.src.words) := by
  have n : Time (@Input.size D k d) Input.N :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have v : Time (@Input.size D k d) Input.m :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have r : Time (@Input.size D k d) Input.r :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have b : Time (@Input.size D k d) Input.b :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have row := (n.add n).add (.const 1)
  have matrix := ((r.mul row).add r).add (.const 1)
  have pair := ((labelWords Input.a n v).add (labelWords Input.z n v)).add (.const 1)
  have data := ((v.add (.const 1)).add ((matrix.add pair).add (.const 1))).add (.const 1)
  have relations := ((b.mul ((row.add row).add (.const 1))).add b).add (.const 1)
  simp only [Input.src,problem,StarCode.pack,listData,Value.integerMatrix,Value.fractions,
    Value.words,Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact (data.add relations).add (.const 1)

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Initializing from a nonempty independent family of equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates
open scoped Classical

private theorem entry {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ)
    (full : LinearIndependent ℚ (overQ H).row) (j : Fin r) :
    ∃ e, H j e ≠ 0 := by
  by_contra! zero
  exact full.ne_zero j (by ext e; simp [overQ,zero])

theorem vertexPositive {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a : Fin N → Fin m)
    (full : LinearIndependent ℚ (overQ H).row) (pos : 0 < r) : Nonempty (Fin m) := by
  obtain ⟨e,_⟩ := entry H full ⟨0,pos⟩
  exact ⟨a e⟩

theorem eqSeed {Ω : Type} {E : Env Ω} {N r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    (data : Act E (fun i ↦ .integerMatrix (H i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (pos : ∀ i, 0 < r i) : Act E (fun _ ↦ Seed.seed true) := by
  refine TrimodularIP.UnitBox.Recovery.discrete data data pos ?_
  intro D ha
  let j := fun i ↦ (⟨0,pos i⟩ : Fin (r i))
  have ex := fun i ↦ entry (H i) (full i) (j i)
  have row := ha.get (i := j) (Seed.Run.zero D)
  have hi := row.len.selectIndex (R := fun i e ↦ H i (j i) e ≠ 0) ex (by
    intro F t ht
    have val := (row.pull t).get (i := fun u ↦ u.2) ht
    exact (val.eqQ (val.subQ val)).neg.iff fun _ ↦ by simp)
  have v := row.get (i := fun i ↦ Machine.pick (ex i)) hi
  have ne (i) : (H i (j i) (Machine.pick (ex i)) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Machine.pick_spec (ex i))
  exact (Seed.Run.one D).both ((v.divQ v ne).congr fun i ↦ by simp [div_self (ne i)])

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Bounding all violations by the supports of independent relations -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Module Binary Submodule
open scoped Classical

private theorem cover {m d : ℕ} (U : Submodule ℚ (Fin m → ℚ))
    (S : Set (Fin m)) [Fintype S] (y : Fin m → Fin m → ℚ)
    (inside : ∀ v ∈ S, y v ∈ U) (hits : ∀ v ∈ S, y v v ≠ 0)
    (small : ∀ v ∈ S, #{j | y v j ≠ 0} ≤ d) :
    S.toFinset.card ≤ d * finrank ℚ U := by
  obtain ⟨B,sub,_,spans,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ y) (Set.empty_subset S)
  let part (i : Fin m) : Finset (Fin m) := {j | y i j ≠ 0}
  have rank : B.toFinset.card ≤ finrank ℚ U := by
    have hi : LinearIndependent ℚ (y ∘ (Subtype.val : B → Fin m)) := ind
    rw [Set.toFinset_card,← finrank_span_eq_card hi,Set.range_comp,Subtype.range_coe]
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact inside i (sub hi)
  have incl : S.toFinset ⊆ B.toFinset.biUnion part := by
    intro j hj
    have mem := Set.mem_toFinset.mp hj
    by_contra miss
    have zero : span ℚ (y '' B) ≤ LinearMap.ker (LinearMap.proj j : (Fin m → ℚ) →ₗ[ℚ] ℚ) := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      apply LinearMap.mem_ker.mpr
      by_contra ne
      exact miss (mem_biUnion.mpr ⟨i,Set.mem_toFinset.mpr hi,
        mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
    exact hits j mem (LinearMap.mem_ker.mp (zero (spans (Set.mem_image_of_mem y mem))))
  rw [Nat.mul_comm d]
  exact (card_le_card incl).trans ((card_biUnion_le_card_mul _ part d
    (fun i hi ↦ small i (sub (Set.mem_toFinset.mp hi)))).trans (Nat.mul_le_mul_right d rank))

theorem violations :
    open Matrix Function Cap Saturation in
    open Gain.Reading in
    ∀ {N m t d : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Submodule ℚ (Fin N → ℚ))
      (R : Set (Fin N → ℚ)), distance L (readings ℚ A) ≤ t →
      (∀ r ∈ R, r ∈ dual L ∧ thin A r d) → m ≤ (keep A R).card + d * t := by
  intro N m t d A L R dist sparse
  let f : (Fin N → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    LinearMap.pi fun v ↦ dotProductBilin ℚ ℚ ((A.map (Int.castRingHom ℚ)).col v)
  have rank : finrank ℚ ((dual L).map f) ≤ t := by
    have ker : dual (readings ℚ A) ≤ LinearMap.ker f := by
      intro r hr
      apply LinearMap.mem_ker.mpr
      funext v
      exact mem_dual.mp hr _ (subset_span (Set.mem_range_self v))
    have cmp := Submodule.finrank_mono (inf_le_inf (le_refl (dual L)) ker)
    have loss := ((distance_le_iff _ _).mp
      ((distance_dual L (readings ℚ A)).trans_le dist)).1
    have dim := finrank_map_add_finrank_inf_ker (dual L) f
    omega
  let S := {v | v ∉ keep A R}
  have witness (v) (hv : v ∈ S) : ∃ r ∈ R, f r v ≠ 0 := by
    by_contra! none
    exact hv (mem_filter.mpr ⟨mem_univ _,none⟩)
  choose! r hr hit using witness
  have bound := cover (d := d) ((dual L).map f) S (fun v ↦ f (r v))
    (fun v hv ↦ ⟨r v,(sparse _ (hr v hv)).1,rfl⟩) hit
    (fun v hv ↦ (sparse _ (hr v hv)).2)
  have all : (univ : Finset (Fin m)) ⊆ keep A R ∪ S.toFinset :=
    fun v _ ↦ mem_union.mpr ((em (v ∈ keep A R)).imp_right Set.mem_toFinset.mpr)
  simpa only [card_univ,Fintype.card_fin] using
    (card_le_card all).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (bound.trans (Nat.mul_le_mul_left d rank)) _))

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Integral signed incidence rows and their two column spans -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Gain.Reading StarRepair Subdivision
open Stable.Box (act)
open scoped Classical

private theorem sparse {m : ℕ} (w : Fin m → ℤ) (u v : Fin m)
    (sign : ∀ i, w i ≠ 0 → ∃ b, w i = act b 1)
    (ends : ∀ i, w i ≠ 0 → u ≠ v ∧ (u = i ∨ v = i)) : Simple w := by
  have off (i) (hu : i ≠ u) (hv : i ≠ v) : w i = 0 := by
    by_contra nz
    exact hv ((ends i nz).2.resolve_left (Ne.symm hu)).symm
  by_cases hu : w u = 0
  · by_cases hv : w v = 0
    · refine Or.inl (funext fun i ↦ ?_)
      by_cases h : i = u
      · exact h.symm ▸ hu
      by_cases k : i = v
      · exact k.symm ▸ hv
      exact off i h k
    obtain ⟨b,hb⟩ := sign v hv
    refine Or.inr (Or.inl ⟨(v,b),?_⟩)
    funext i
    by_cases k : i = v
    · simp [unit,k,hb]
    by_cases h : i = u
    · subst i
      simp [unit,hu,k]
    simp [unit,k,off i h k]
  obtain ⟨a,ha⟩ := sign u hu
  have ne := (ends u hu).1
  by_cases hv : w v = 0
  · refine Or.inr (Or.inl ⟨(u,a),?_⟩)
    funext i
    by_cases h : i = u
    · simp [unit,h,ha]
    by_cases k : i = v
    · subst i
      simp [unit,hv,h]
    simp [unit,h,off i h k]
  obtain ⟨b,hb⟩ := sign v hv
  refine Or.inr (Or.inr ⟨(u,a),(v,b),ne,?_⟩)
  funext i
  by_cases h : i = u
  · simp [unit,h,ha,ne]
  by_cases k : i = v
  · simp [unit,k,hb,ne.symm]
  simp [unit,h,k,off i h k]

private theorem bit {N m : ℕ} (a z : Fin N → Fin m) (i : Fin m) (e : Fin N) :
    diff (ZMod 2) a z (Pi.single i 1) e = if e ∈ star a z i then 1 else 0 := by
  change (Pi.single i 1 : Fin m → ZMod 2) (z e) - (Pi.single i 1 : Fin m → ZMod 2) (a e) = _
  by_cases loop : a e = z e
  · simp [StarRepair.star,loop]
  by_cases ha : a e = i
  · have hz : z e ≠ i := fun h ↦ loop (ha.trans h.symm)
    simp [StarRepair.star,ha,hz,hz.symm,CharTwo.neg_eq]
  by_cases hz : z e = i <;> simp [StarRepair.star,loop,hz,ha]

theorem realize :
    open Finset Matrix Module Binary Function Cap Saturation in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP IP in
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (S : Finset (Fin m)) (M : Fin m → Fin N → ℚ),
      Marked a z S M →
      ∃ A : Matrix (Fin N) (Fin m) ℤ, (∀ e, Simple (A e)) ∧
        (∀ e i, A e i ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) ∧
        readings ℚ A = generated M ∧ distance (readings (ZMod 2) A) (tension (ZMod 2) a z) ≤ S.card ∧
        (overQ A).col = M := by
  intro N m a z S M marked
  have entry (e i) : ∃ c : ℤ, (c : ℚ) = M i e ∧
      (c ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) ∧
      (c ≠ 0 → ∃ b, c = act b 1) ∧
      (c : ZMod 2) = if i ∉ S ∧ e ∈ star a z i then 1 else 0 := by
    have h := marked i e
    split at h
    next hit =>
      rcases h with h|h
      · exact ⟨1,by simp [h],by simp [hit],fun _ ↦ ⟨true,rfl⟩,by simp [hit]⟩
      exact ⟨-1,by simp [h],by simp [hit],fun _ ↦ ⟨false,rfl⟩,by simp [hit,CharTwo.neg_eq]⟩
    next off => exact ⟨0,by simp [h],by simp [off],by simp,by simp [off]⟩
  choose c rational nz sign binary using entry
  let A := Matrix.of c
  refine ⟨A,fun e ↦ sparse (A e) (a e) (z e) (sign e)
    (fun i h ↦ ((nz e i).mp h).2),nz,?_,?_,funext fun i ↦ funext fun e ↦ rational e i⟩
  · have eq : (A.map (Int.castRingHom ℚ)).col = M :=
      funext fun i ↦ funext fun e ↦ rational e i
    rw [readings,eq,generated]
  have eq : (A.map (Int.castRingHom (ZMod 2))).col =
      fun i ↦ if i ∈ S then 0 else diff (ZMod 2) a z (Pi.single i 1) := by
    funext i e
    change (c e i : ZMod 2) = _
    rw [binary]
    by_cases h : i ∈ S <;> simp [h,bit]
  rw [readings,eq]
  have bound := StarRepair.parity a z S
  have dec : (fun x y : Fin m ↦ Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
  rw [dec] at bound
  exact bound

theorem convert :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (S : Finset (Fin m)) (M : Fin m → Fin N → ℚ),
      Marked a z S M →
      ∃ A : Matrix (Fin N) (Fin m) ℤ, (∀ e, Simple (A e)) ∧
        (∀ e i, A e i ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) ∧
        readings ℚ A = generated M ∧ distance (readings (ZMod 2) A) (tension (ZMod 2) a z) ≤ S.card := by
  intro N m a z S M marked
  obtain ⟨A,simple,hit,space,near,_⟩ := realize a z S M marked
  exact ⟨A,simple,hit,space,near⟩

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Rank loss for actual signed readings and their retained columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Binary Module Saturation Gain.Reading

theorem compareRanks :
    open Finset Matrix Function Cap in
    open scoped Classical in
    ∀ {N m D k t : ℕ} (L : Submodule ℚ (Fin N → ℚ)) (A : Matrix (Fin N) (Fin m) ℤ),
      rho L ≤ D → distance L (readings ℚ A) ≤ t →
      distance (modTwo L) (readings (ZMod 2) A) ≤ k → Defect A (t + Nat.log 2 D + k) := by
  intro N m D k t L A cap nearQ nearB E
  have loss := rank_loss_le_log_of_atMost (Cap.rho_le_iff.mp cap) E
  have rational := finrank_le_finrank_add_distance (project (readings ℚ A) E) (project L E)
  have binary := finrank_le_finrank_add_distance
    (project (modTwo L) E) (project (readings (ZMod 2) A) E)
  rw [distance_comm] at nearQ
  have q := (distance_project_le _ _ E).trans nearQ
  have b := (distance_project_le _ _ E).trans nearB
  omega

theorem preserve :
    open Finset Matrix Function Cap in
    open scoped Classical in
    ∀ {N m p k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m)) (s : Fin p → Fin m),
      (∀ e, Simple (A e)) → Retains A S s → Defect A k →
        Defect (A.submatrix id s) (k + (m - S.card)) ∧
        distance (readings ℚ A) (readings ℚ (A.submatrix id s)) ≤ k + (m - S.card) := by
  intro N m p k A S s simple retained defect
  obtain ⟨inj,_,root,total,localRank⟩ := retained
  have sub : readings ℚ (A.submatrix id s) ≤ readings ℚ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨s i,rfl⟩
  constructor
  · intro E
    have q := (Submodule.finrank_mono (project_mono sub E)).trans (defect E)
    have b := localRank E
    omega
  have dim : finrank ℚ (readings ℚ (A.submatrix id s)) = p := by
    rw [readings,← Matrix.rank_eq_finrank_span_cols]
    exact readingRank (inverse _ (Core.simple_select simple inj) root).1 ℚ
  have bound := defect (Set.range (id : Fin N → Fin N))
  rw [Trace.finrank_project_range,Trace.finrank_project_range,
    Replication.copies_id,Replication.copies_id] at bound
  rw [distance_comm,distance_of_le sub,dim]
  omega

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Touch counts and exact supports after grounding -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix Finset Gain.Reading

theorem restrict :
    open Module Binary Function Cap Saturation in
    open scoped Classical in
    open StarRepair Subdivision in
    ∀ {N m p : ℕ} (a z : Fin N → Fin m) (S : Finset (Fin m))
      (A : Matrix (Fin N) (Fin m) ℤ),
      (∀ e i, A e i ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) →
      (∀ r, thin A r (touches a z r).card) ∧
      ∀ s : Fin p → Fin m, (∀ e, Simple (A.submatrix id s e)) →
        grounded (A.submatrix id s) → Exact a z s (A.submatrix id s) := by
  classical
  intro N m p a z S A support
  constructor
  · intro r
    apply card_le_card
    intro i hi
    have hit := (mem_filter.mp hi).2
    unfold dotProduct at hit
    obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hit
    change (A e i : ℚ) * r e ≠ 0 at ne
    have nz : A e i ≠ 0 := fun eq ↦ ne (by rw [eq,Int.cast_zero,zero_mul])
    exact mem_filter.mpr ⟨mem_univ i,e,((support e i).mp nz).2,
      fun eq ↦ ne (by rw [eq,mul_zero])⟩
  intro s simple root e i
  have kept : s i ∉ S := by
    intro gone
    have zero (j) : A j (s i) = 0 := by
      by_contra nz
      exact ((support j (s i)).mp nz).1 gone
    have killed := (criterion _ simple).mp root (Pi.single i 1) (by
      funext j
      simp [mulVec_single,zero])
    exact one_ne_zero (by simpa using congrFun killed i : (1 : ZMod 2) = 0)
  exact (support e (s i)).trans (and_iff_right kept)

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Testing the listed relations on every actual vertex -/

