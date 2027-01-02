import GroupOptimization.DeltaModularIP.Shared.Interpolation.Save
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairDrop

/-! # The two boundary relations of a linear system -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

/-- The transpose acts on a row of gap coefficients, returning
the coefficients of the potentials in the same functional. -/
def transposes [Fintype M] (d δ : Bits M →ₗ[ZMod 2] Bits M) :=
  ∀ x y, δ x ⬝ᵥ y = x ⬝ᵥ d y

def fullEven [Fintype M] (d : Bits M →ₗ[ZMod 2] Bits M) :=
  ∀ y, y ∈ LinearMap.range d ↔ (∑ i, y i) = 0

def Coordinates [Fintype E] [Fintype M] (Q : Relations.Rel E M)
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M) :=
  fullEven d ∧ transposes d δ ∧ dual Q = display W (δ.comp H)

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # A bounded vertex or gap repair from separate tests on each basis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def alternatives (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
    (δ : Bits M →ₗ[ZMod 2] Bits M) (k : ℕ) :=
  ∀ D, chart W D → low W (δ.comp H) D k ∨ forest W H D k

def threshold (k : ℕ) := 3 * uniformBound k

def cyclicTest [Fintype E] {n : ℕ} (Q : Relations.Rel E (Fin (n+1))) (k : ℕ) :=
  ∃ (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))), ∃ δ,
    Coordinates Q W H (cyclic n) δ ∧ alternatives W H δ k

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # The transpose of cyclic differences has at most one lost dimension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem transposeRank :
    ∀ {M : Type} [Fintype M] (d δ : Bits M →ₗ[ZMod 2] Bits M),
      fullEven d → transposes d δ → finrank (ZMod 2) (LinearMap.ker δ) ≤ 1 := by
  intro M _ d δ even adj
  let C := Submodule.span (ZMod 2) {(1 : Bits M)}
  have incl : LinearMap.ker δ ≤ C := by
    intro x hx
    rw [← dual_dual C]
    apply mem_dual.mpr
    intro y hy
    have total := mem_dual.mp hy 1 (Submodule.subset_span rfl)
    rw [one_dotProduct] at total
    obtain ⟨z,rfl⟩ := (even y).mpr total
    rw [dotProduct_comm,← adj,LinearMap.mem_ker.mp hx,zero_dotProduct]
  refine (Submodule.finrank_mono incl).trans ?_
  exact (finrank_span_le_ncard _ (Set.toFinite _)).trans_eq (Set.ncard_singleton _)

theorem adjoint [Fintype M] (d : Bits M →ₗ[ZMod 2] Bits M) :
    transposes d (LinearMap.toMatrix' d).vecMulLinear := by
  intro x y
  change x ᵥ* (LinearMap.toMatrix' d) ⬝ᵥ y = _
  rw [← dotProduct_mulVec,LinearMap.toMatrix'_mulVec]

theorem cyclicTranspose :
    ∀ n, fullEven (cyclic n) ∧ ∃ δ, transposes (cyclic n) δ := by
  intro n
  obtain ⟨_,even,full⟩ := cycleLaws n
  refine ⟨fun y ↦ ⟨?_,full y⟩,_,adjoint _⟩
  rintro ⟨x,rfl⟩
  exact even x

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Physical charts and their marked unit rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair
open scoped Classical

variable {E M : Type} {W : Space E} {D : Set E} {x : Bits E} {i : E}

/-- A physical chart of a graph is exactly a chart of its domain. -/
private theorem chart_display (Y : Bits E →ₗ[ZMod 2] Bits M) :
    chart (display W Y) (Sum.inl '' D) ↔ chart W D := by
  obtain ⟨inj,_,_,mem⟩ := displaySpec W Y
  have lift (z) (hz : z ∈ W) : Sum.elim z (Y z) ∈ display W Y :=
    (mem _).mpr ⟨hz,rfl⟩
  constructor
  · rintro ⟨detect,free⟩
    constructor
    · intro z hz zero
      have gone : Sum.elim z (Y z) = 0 := by
        apply detect _ (lift z hz)
        rintro _ ⟨a,ha,rfl⟩
        exact zero a ha
      exact funext fun a ↦ congrFun gone (.inl a)
    intro z
    obtain ⟨y,hy,eq⟩ := free (Sum.elim z 0)
    exact ⟨_,((mem _).mp hy).1,fun a ha ↦ eq _ ⟨a,ha,rfl⟩⟩
  rintro ⟨detect,free⟩
  constructor
  · intro y hy zero
    apply inj hy (display W Y).zero_mem
    rw [map_zero]
    exact detect _ ((mem _).mp hy).1 (fun a ha ↦ zero _ ⟨a,ha,rfl⟩)
  intro y
  obtain ⟨z,hz,eq⟩ := free (phys E M y)
  refine ⟨_,lift z hz,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact eq a ha

private theorem unit_display (Y : Bits E →ₗ[ZMod 2] Bits M) (h : release W D i x) :
    release (display W Y) (Sum.inl '' D) (.inl i) (Sum.elim x (Y x)) := by
  refine ⟨((displaySpec W Y).2.2.2 _).mpr ⟨h.1,rfl⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  simpa using h.2 j hj

/-- The same correcting subspace works for the table of the graph and
for the images under the displayed map of the domain's unit rows. -/
theorem chartTable :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M]
      (W : Space E) (Y : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ),
      tableCost (display W Y) k ↔ ∀ D, chart W D → low W Y D k := by
  intro E M _ _ W Y k
  constructor
  · intro cost D base v idn
    obtain ⟨F,rank,edit⟩ := cost (Sum.inl '' D) (Set.image_subset_range _ _)
      ((chart_display (W := W) (D := D) Y).mpr base)
    refine ⟨F,rank,?_⟩
    intro i hi
    have correction := edit (.inl i) ⟨i,hi,rfl⟩ (Sum.elim (v i) (Y (v i)))
      (unit_display Y (idn.2 i hi))
    exact correction
  intro cost B sub base
  obtain ⟨D,rfl⟩ : ∃ D : Set E, (Sum.inl : E → E ⊕ M) '' D = B :=
    ⟨Sum.inl ⁻¹' B,Set.image_preimage_eq_of_subset sub⟩
  have dom := (chart_display (W := W) (D := D) Y).mp base
  choose! v mem unit using (onUnits W D).mp dom.2
  have idn : IdentityRows W D v := ⟨dom,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  obtain ⟨F,rank,edit⟩ := cost D dom v idn
  refine ⟨F,rank,?_⟩
  rintro _ ⟨i,hi,rfl⟩ y rel
  have row := unit_display Y (idn.2 i hi)
  have eq := base.1.agree rel.1 row.1 (fun j hj ↦ (rel.2 j hj).trans (row.2 j hj).symm)
  rw [eq]
  exact edit i hi

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Moving a binary chart back by one or two pivots -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair
open scoped Classical

variable {J : Type} [Fintype J] {W : Space J} {D R B C : Set J}
    {v : J → Bits J} {i a : J}

private theorem pivotRows (base : IdentityRows W D v) (hi : i ∈ D) (ha : a ∉ D)
    (one : v i a = 1) :
    ∃ w, IdentityRows W (insert a (D \ {i})) w ∧
      ∀ l ∈ D \ {i}, w l = v l + v l a • v i := by
  have row := base.2 i hi
  have chart' := (swapFrame W D base.1 i hi (v i) row a ha (one ▸ one_ne_zero)).1
  let w := fun l ↦ if l = a then v i else v l + v l a • v i
  have eq (l) (hl : l ∈ D \ {i}) : w l = v l + v l a • v i :=
    ite_eq_right fun e : l = a ↦ ha (e ▸ hl.1)
  refine ⟨w, ⟨chart', ?_⟩, eq⟩
  intro l hl
  rcases hl with rfl | hl
  · rw [show w l = v i from ite_eq_left rfl]
    refine ⟨row.1, ?_⟩
    rintro k (rfl | ⟨hk, ne⟩)
    · simpa using one
    have diff : k ≠ l := fun e ↦ ha (e ▸ hk)
    rw [row.2 k hk, ite_eq_right (show k ≠ i from ne), ite_eq_right diff]
  rw [eq l hl]
  have old := base.2 l hl.1
  refine ⟨W.add_mem old.1 (W.smul_mem _ row.1), ?_⟩
  intro k hk
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hk with rfl | ⟨hk, ne⟩
  · have diff : k ≠ l := fun e ↦ ha (e.symm ▸ hl.1)
    rw [one, mul_one, CharTwo.add_self_eq_zero, ite_eq_right diff]
  rw [row.2 k hk, ite_eq_right (show k ≠ i from ne), mul_zero, add_zero, old.2 k hk]

private theorem pivotBetween (hi : i ∈ D \ R) (ha : a ∈ R \ D) :
    Between D R (insert a (D \ {i})) := by
  refine ⟨fun l hl ↦ .inr ⟨hl.1, fun e ↦ hi.2 ((show l = i from e) ▸ hl.2)⟩,
    ?_, Set.ncard_lt_ncard ?_⟩
  · rintro l (rfl | hl)
    · exact .inr ha.1
    exact .inl hl.1
  constructor
  · rintro l ⟨rfl | hl, off⟩
    · exact (off ha.1).elim
    exact ⟨hl.1, off⟩
  intro le
  rcases (le hi).1 with e | h
  · exact hi.2 (e.symm ▸ ha.1)
  exact h.2 rfl

omit [Fintype J] in
private theorem stepBetween (first : Between D R B) (second : Between B R C) :
    Between D R C := by
  refine ⟨fun l hl ↦ second.1 ⟨first.1 hl, hl.2⟩, ?_, second.2.2.trans first.2.2⟩
  intro l hl
  exact (second.2.1 hl).elim (fun h ↦ first.2.1 h) Or.inr

theorem basisMove :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R : Set J),
      IdentityRows W D v → chart W R → (D \ R).Nonempty →
      ∃ i ∈ D \ R, ∃ B v', Between D R B ∧ IdentityRows W B v' ∧
        D \ {i} ⊆ B ∧ ∀ l ∈ D \ {i}, v' l - v l ∈ Submodule.span (ZMod 2) {v i} := by
  intro J _ W v D R base target diff
  obtain ⟨i, hi⟩ := diff
  have row := base.2 i hi.1
  have hit : ∃ a ∈ R \ D, v i a ≠ 0 := by
    by_contra! miss
    have zero : v i = 0 := by
      apply target.1 _ row.1
      intro a ha
      by_cases mem : a ∈ D
      · exact (row.2 a mem).trans (ite_eq_right fun eq : a = i ↦ hi.2 (eq ▸ ha))
      exact miss a ⟨ha, mem⟩
    have atI := row.2 i hi.1
    simp [zero] at atI
  obtain ⟨a, ha, nz⟩ := hit
  have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz
  obtain ⟨w, hw, eq⟩ := pivotRows base hi.1 ha.2 one
  refine ⟨i, hi, _, w, pivotBetween hi ha, hw, Set.subset_insert _ _, fun l hl ↦ ?_⟩
  rw [eq l hl, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem makeUndo :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R X : Set J) (n : ℕ),
      IdentityRows W D v → X ⊆ D \ R → undo v D R X n →
      ∃ i j B L v', UndoData W v D R X n i j B L v' := by
  intro J _ W v D R X n base sub pivot
  rcases pivot with ⟨i, hi, a, ha, one, count⟩ |
    ⟨i, hi, j, hj, a, ha, b, hb, ia, ib, ja, jb, count⟩
  · obtain ⟨w, hw, eq⟩ := pivotRows base (sub hi).1 ha.2 one
    let L := {l ∈ X | v l a = 0}
    have keep (l) (hl : l ∈ L) : l ∈ D \ {i,i} := by
      have ne : l ≠ i := by
        rintro rfl
        exact one_ne_zero (one.symm.trans hl.2)
      exact ⟨(sub hl.1).1, fun h ↦ h.elim ne ne⟩
    have off (l) (hl : l ∈ D \ {i,i}) : l ∈ D \ {i} := ⟨hl.1, fun h ↦ hl.2 (.inr h)⟩
    refine ⟨i, i, _, L, w, hi, hi, pivotBetween (sub hi) ha, hw, fun l hl ↦ .inr (off l hl),
      fun _ hl ↦ hl.1, keep, count, ?_, ?_⟩
    · intro l hl
      have twice : v i + v i = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
      rw [eq l (off l (keep l hl)), hl.2, zero_smul, twice]
    intro l hl
    rw [eq l (off l hl), add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))
  have ji : j ≠ i := fun e ↦ one_ne_zero (ia.symm.trans (e ▸ ja))
  have ba : b ≠ a := fun e ↦ one_ne_zero (ia.symm.trans (e ▸ ib))
  let B := insert a (D \ {i})
  obtain ⟨w, hw, eq⟩ := pivotRows base (sub hi).1 ha.2 ia
  have oldJ : j ∈ D \ {i} := ⟨(sub hj).1, ji⟩
  have wj : w j = v j := by rw [eq j oldJ, ja, zero_smul, add_zero]
  have inB : j ∈ B \ R := ⟨.inr oldJ, (sub hj).2⟩
  have outB : b ∈ R \ B := ⟨hb.1, fun h ↦ h.elim ba (fun h ↦ hb.2 h.1)⟩
  obtain ⟨z, hz, next⟩ := pivotRows hw inB.1 outB.2 (show w j b = 1 by rw [wj, jb])
  let L := {l ∈ X | v l a = 1 ∧ v l b = 1}
  have keep (l) (hl : l ∈ L) : l ∈ D \ {i,j} := by
    refine ⟨(sub hl.1).1, ?_⟩
    rintro (rfl | rfl)
    · exact one_ne_zero (hl.2.2.symm.trans ib)
    exact one_ne_zero (hl.2.1.symm.trans ja)
  have off (l) (hl : l ∈ D \ {i,j}) : l ∈ D \ {i} := ⟨hl.1, fun h ↦ hl.2 (.inl h)⟩
  have mid (l) (hl : l ∈ D \ {i,j}) : l ∈ B \ {j} :=
    ⟨.inr (off l hl), fun h ↦ hl.2 (.inr h)⟩
  have formula (l) (hl : l ∈ D \ {i,j}) :
      z l = v l + (v l a • v i + v l b • v j) := by
    rw [next l (mid l hl), wj, eq l (off l hl), Pi.add_apply, Pi.smul_apply, ib,
      smul_zero, add_zero, add_assoc]
  refine ⟨i, j, _, L, z, hi, hj, stepBetween (pivotBetween (sub hi) ha) (pivotBetween inB outB),
    hz, fun l hl ↦ .inr (mid l hl), fun _ hl ↦ hl.1, keep, count, ?_, ?_⟩
  · intro l hl
    rw [formula l (keep l hl), hl.2.1, hl.2.2, one_smul, one_smul]
  intro l hl
  rw [formula l hl, add_sub_cancel_left]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (.inr rfl)))

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Minimal failures and the difference between two tables -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations Block PairRepair Module Function
open scoped Classical

theorem augmentEdit :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k → (D \ R).Nonempty → low W Y D (k+1) := by
  intro I J _ _ W Y D R k minimal diff v base
  obtain ⟨i, hi, B, w, mid, hw, keep, change⟩ :=
    basisMove W v D R base minimal.start diff
  obtain ⟨F, small, fit⟩ := minimal.earlier B mid w hw
  let L := (Submodule.span (ZMod 2) {v i}).map Y
  refine ⟨F ⊔ L, ?_, ?_⟩
  · have nz : v i ≠ 0 := by
      intro zero
      have one := (base.2 i hi.1).2 i hi.1
      simp [zero] at one
    have rank : finrank (ZMod 2) L ≤ 1 :=
      (Submodule.finrank_map_le _ _).trans_eq (finrank_span_singleton nz)
    have := Submodule.finrank_sup_add_finrank_inf_eq F L
    omega
  intro j hj
  by_cases eq : j = i
  · subst j
    have mem : Y (v i) ∈ L := ⟨v i, Submodule.subset_span rfl, rfl⟩
    exact ⟨Y (v i), Submodule.mem_sup_right mem, by simp [wt]⟩
  have old : j ∈ D \ {i} := ⟨hj, eq⟩
  obtain ⟨e, he, few⟩ := fit j (keep old)
  have mem : Y (w j) - Y (v j) ∈ L := ⟨_, change j old, map_sub _ _ _⟩
  refine ⟨e - (Y (w j) - Y (v j)), Submodule.sub_mem _
    (Submodule.mem_sup_left he) (Submodule.mem_sup_right mem), ?_⟩
  rw [comp_apply, show Y (v j) - (e - (Y (w j) - Y (v j))) = Y (w j) - e by abel]
  exact few

theorem findMinimal :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (R : Set J) (k : ℕ), chart W R →
      (∃ B, chart W B ∧ ¬ low W Y B k) → ∃ D, Minimal W Y D R k := by
  intro I J _ _ W Y R k start fail
  let A := {B | chart W B ∧ ¬ low W Y B k}
  obtain ⟨D, ⟨stop, bad⟩, least⟩ := Set.exists_min_image A (fun B ↦ (B \ R).ncard)
    A.toFinite fail
  refine ⟨D, start, stop, bad, ?_⟩
  intro B mid v base
  by_contra no
  exact mid.2.2.not_ge (least B ⟨base.1, fun h ↦ no (h v base)⟩)

theorem betweenTables_of_bound (b : (
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k →
      ∀ v, IdentityRows W D v → finrank (ZMod 2) (rows (Y ∘ v) (D \ R)) ≤ pivotBound k)) :
    open Finset Matrix Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k →
      ∀ v w, IdentityRows W D v → IdentityRows W R w →
      ∀ l : R → D, (∀ i : R, i.val ∈ D → (l i).val = i.val) →
        (∀ i : R, i.val ∉ D → (l i).val ∉ R) →
        finrank (ZMod 2) (rows (fun i : R ↦ Y (w i.val) - Y (v (l i).val)) Set.univ) ≤ pivotBound k := by
  intro I J _ _ W Y D R k minimal v w dv rw' l fixed moved
  refine le_trans (Submodule.finrank_mono ?_) (b W Y D R k minimal v dv)
  have image : rows (Y ∘ v) (D \ R) = (rows v (D \ R)).map Y := by
    rw [rows, rows, Submodule.map_span, Set.image_image, Function.comp_def]
  rw [image, (rowsSection W D v dv (D \ R) Set.sdiff_subset).1]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  refine ⟨w i.val - v (l i).val, ?_, map_sub _ _ _⟩
  have first := rw'.2 i.val i.property
  have second := dv.2 (l i).val (l i).property
  refine mem_cut.mpr ⟨W.sub_mem first.1 second.1, ?_⟩
  intro j hj
  have hit : j ∈ R := by_contra fun off ↦ hj.2 ⟨hj.1, off⟩
  rw [Pi.sub_apply, first.2 j hit, second.2 j hj.1]
  by_cases inside : i.val ∈ D
  · rw [fixed i inside, sub_self]
  have ne : j ≠ i.val := fun e ↦ inside (e ▸ hj.1)
  have diff : j ≠ (l i).val := fun e ↦ moved i inside (e ▸ hit)
  rw [ite_eq_right ne, ite_eq_right diff, sub_self]

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Preserving the forbidden submatrix while undoing pivots -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem undo_basis :
    ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R X : Set J) (n : ℕ),
      IdentityRows W D v → chart W R → X ⊆ D \ R → 3*n+3 < X.ncard →
      ∃ i j B L v', UndoData W v D R X n i j B L v' := undo_of_move makeUndo

theorem undoTest_of_save (save : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (C : Set I)
      (X : Set J) (u : Bits I) (p : ℕ), Prepared f R C X u p → 2 ≤ X.ncard →
      ∀ i ∈ X, ∀ j ∈ X, ∀ e, wt (e - (u + (f i + f j))) + p ≤ 2 →
      ∃ h : Bits I →ₗ[ZMod 2] Bits I, (∀ x, wt (h x) ≤ wt x) ∧
        (∀ l ∈ R, h (f l) = clip C (f l)) ∧ h (f i) = h e ∧ h (f j) = h e)) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ) (v : J → Bits J), Minimal W Y D R k → IdentityRows W D v →
      ∀ S ⊆ D, ∀ (C : Set I) (X : Set J) (u : Bits I) (p : ℕ),
      X ⊆ (D \ R) \ S → steps k < X.ncard →
      Prepared (Y ∘ v) S C X u p → cost (Y ∘ v) S C k := by
  intro I J _ _ W Y D R k v minimal base S sub C X u p hx large prep
  obtain ⟨i,j,B,L,w,mv⟩ := undo_basis W v D R X (2^k*4) base minimal.start
    (hx.trans Set.sdiff_subset) large
  obtain ⟨V,rank,fit⟩ := (costFull _ _ _).mpr (minimal.earlier B mv.middle w mv.base)
  let f := Y ∘ v
  let g := Y ∘ w
  let t := u + (f i + f j)
  have same (l) (hl : l ∈ L) : g l - t = f l - u := by
    simp only [g,t,f,Function.comp_apply,mv.common l hl,map_add]
    abel
  have err : petals g L t p := by
    constructor
    · intro l hl
      rw [same l hl]
      exact prep.errors.1 l (mv.sub hl)
    intro l hl a ha diff
    rw [same l hl, same a ha]
    exact prep.errors.2 l (mv.sub hl) a (mv.sub ha) diff
  obtain ⟨e,mem,num⟩ := commonError g L t p k V err prep.width rank
    (fit.restrict (mv.retained.trans mv.keeps)) mv.many
  obtain ⟨h,nonexpand,fixes,hi,hj⟩ := save f S C X u p prep (by unfold steps at large; omega)
    i mv.left j mv.right e num
  have keep : S ⊆ D \ {i,j} := by
    intro l hl
    refine ⟨sub hl,?_⟩
    rintro (rfl | eq)
    · exact (hx mv.left).2 hl
    exact (hx mv.right).2 (eq ▸ hl)
  refine ⟨V.map h,(Submodule.finrank_map_le _ _).trans rank,
    shiftCost f g S C V h nonexpand fixes ?_ (fit.restrict (keep.trans mv.keeps))⟩
  have submem : Submodule.span (ZMod 2) {v i,v j} ≤ (V.map h).comap (h.comp Y) := by
    apply Submodule.span_le.mpr
    rintro z (rfl | eq)
    · exact ⟨e,mem,hi.symm⟩
    change z = v j at eq
    subst z
    exact ⟨e,mem,hj.symm⟩
  intro l hl
  change h (Y (w l) - Y (v l)) ∈ V.map h
  rw [← map_sub]
  exact submem (mv.change l (keep hl))

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # The changed rows have bounded rank at a nearest failure -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem undoTest :
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ) (v : J → Bits J), Minimal W Y D R k → IdentityRows W D v →
      ∀ S ⊆ D, ∀ (C : Set I) (X : Set J) (u : Bits I) (p : ℕ),
      X ⊆ (D \ R) \ S → steps k < X.ncard →
      Prepared (Y ∘ v) S C X u p → cost (Y ∘ v) S C k := undoTest_of_save saveWitness

theorem smallChange_of_undo (aug : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k → (D \ R).Nonempty → low W Y D (k+1))) (test : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ) (v : J → Bits J), Minimal W Y D R k → IdentityRows W D v →
      ∀ S ⊆ D, ∀ (C : Set I) (X : Set J) (u : Bits I) (p : ℕ),
      X ⊆ (D \ R) \ S → steps k < X.ncard →
      Prepared (Y ∘ v) S C X u p → cost (Y ∘ v) S C k)) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k →
      ∀ v, IdentityRows W D v → finrank (ZMod 2) (rows (Y ∘ v) (D \ R)) ≤ pivotBound k := by
  intro I J _ _ W Y D R k minimal v base
  have fail : ¬editRows (Y ∘ v) D k := by
    rintro ⟨F,rk,fit⟩
    apply minimal.fail
    intro w hw
    refine ⟨F,rk,?_⟩
    intro l hl
    have eq : w l = v l := by
      apply base.1.1.agree (hw.2 l hl).1 (base.2 l hl).1
      intro i hi
      rw [(hw.2 l hl).2 i hi,(base.2 l hl).2 i hi]
    rw [Function.comp_apply,eq]
    exact fit l hl
  obtain ⟨S,sd,ss,C,cs,bad⟩ := smallWitness _ _ k fail
  by_contra! big
  have ne : (D \ R).Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty] at big
    rw [rows, Set.image_empty, Submodule.span_empty, finrank_bot] at big
    exact Nat.not_lt_zero _ big
  have extra := aug W Y D R k minimal ne v base
  have restricted := (costFull _ _ _).mp (((costFull _ _ _).mpr extra).restrict
    (show D \ R ⊆ D from Set.sdiff_subset))
  obtain ⟨X,hx,large,u,p,prep⟩ := prepare _ (D \ R) S C _ _ (k+1) (steps k)
    ss cs restricted big
  exact bad (test W Y D R k v minimal base S sd C X u p hx large prep)

theorem smallChange :
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k →
      ∀ v, IdentityRows W D v → finrank (ZMod 2) (rows (Y ∘ v) (D \ R)) ≤ pivotBound k := smallChange_of_undo augmentEdit undoTest

theorem betweenTables :
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k →
      ∀ v w, IdentityRows W D v → IdentityRows W R w →
      ∀ l : R → D, (∀ i : R, i.val ∈ D → (l i).val = i.val) →
        (∀ i : R, i.val ∉ D → (l i).val ∉ R) →
        finrank (ZMod 2) (rows (fun i : R ↦ Y (w i.val) - Y (v (l i).val)) Set.univ) ≤ pivotBound k := betweenTables_of_bound smallChange

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Transporting row approximations between charts -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Module Binary Function Relations PairRepair
open scoped Classical

/-- Both charts have the dimension of the same space. Match their
differences arbitrarily and keep all shared coordinates fixed. -/
theorem relabel :
    open Finset Matrix Cap Saturation in
    open Block in
    ∀ {J : Type} [Fintype J] (W : Space J) (D R : Set J), chart W D → chart W R →
      ∃ l : R ≃ D, (∀ i : R, i.val ∈ D → (l i).val = i.val) ∧
        (∀ i : R, i.val ∉ D → (l i).val ∉ R) := by
  intro J _ W D R hd hr
  have count (B : Set J) (h : chart W B) : B.ncard = finrank (ZMod 2) W :=
    ((rankRules W B).2.1.mp h.2).symm.trans ((rankRules W B).1.mp h.1)
  have size : R.ncard = D.ncard := (count R hr).trans (count D hd).symm
  have diff : (R \ D).ncard = (D \ R).ncard := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard R D
    rw [Set.inter_comm,size] at h
    exact Nat.add_left_cancel (h.trans (Set.ncard_inter_add_ncard_sdiff_eq_ncard D R).symm)
  let e : ↥(R \ D) ≃ ↥(D \ R) := Fintype.equivOfCardEq (by
    rwa [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,Nat.card_coe_set_eq])
  let l (i : R) : D :=
    if h : i.val ∈ D then ⟨i.val,h⟩ else
      ⟨(e ⟨i.val,i.property,h⟩).val,(e ⟨i.val,i.property,h⟩).property.1⟩
  have fixed (i : R) (hi : i.val ∈ D) : (l i).val = i.val := by simp [l,hi]
  have moved (i : R) (hi : i.val ∉ D) : (l i).val ∉ R := by
    simp only [l,dite_eq_right hi]
    exact (e ⟨i.val,i.property,hi⟩).property.2
  have inj : Injective l := by
    intro i j eq
    have same : (l i).val = (l j).val := congrArg Subtype.val eq
    by_cases hi : i.val ∈ D
    · rw [fixed i hi] at same
      by_cases hj : j.val ∈ D
      · exact Subtype.ext (same.trans (fixed j hj))
      exact (moved j hj (same ▸ i.property)).elim
    by_cases hj : j.val ∈ D
    · rw [fixed j hj] at same
      exact (moved i hi (same.symm ▸ j.property)).elim
    simp only [l,dite_eq_right hi,dite_eq_right hj] at same
    exact Subtype.ext (congrArg (Subtype.val : ↥(R \ D) → J) (e.injective (Subtype.ext same)))
  refine ⟨Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card l).mpr
    ⟨inj,?_⟩),fixed,moved⟩
  rwa [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq]

theorem liftRank :
    open Finset Matrix Cap Saturation in
    open Block in
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      (f : J → Bits L) (D : Set J) (d : Bits L →ₗ[ZMod 2] Bits I),
      finrank (ZMod 2) (LinearMap.ker d) ≤ 1 →
      finrank (ZMod 2) (rows f D) ≤ finrank (ZMod 2) (rows (d ∘ f) D) + 1 := by
  intro I J L _ _ _ f D d loss
  rw [← map_rows,← finrank_map_add_finrank_inf_ker (rows f D) d]
  exact Nat.add_le_add_left ((Submodule.finrank_mono inf_le_right).trans loss) _

/-- Transport the laminar family by the given bijection. Each new error
is the sum of a transported error and the change of its row. -/
theorem pullLaminar :
    open Finset Matrix Cap Saturation in
    open Block in
    ∀ {J L : Type} [Fintype J] [Fintype L] (f g : J → Bits L) (D R : Set J)
      (l : R ≃ D) (k n : ℕ), laminarCost f D k →
      finrank (ZMod 2) (rows (fun i : R ↦ g i.val - f (l i).val) Set.univ) ≤ n →
      laminarCost g R (k+n) := by
  rintro J L _ _ f g D R l k n ⟨h,tree,cost⟩ change
  let t := extend (Subtype.val : R → J) (fun i ↦ h (l i).val) 0
  have read (i : R) : t i.val = h (l i).val :=
    Subtype.val_injective.extend_apply _ _ i
  refine ⟨t,?_,?_⟩
  · intro i hi j hj
    rw [read ⟨i,hi⟩,read ⟨j,hj⟩]
    exact tree _ (l _).property _ (l _).property
  let H := rows (f - h) D
  let V := rows (fun i : R ↦ g i.val - f (l i).val) Set.univ
  have sub : rows (g - t) R ≤ H ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let j : R := ⟨i,hi⟩
    have left : f (l j).val - h (l j).val ∈ H :=
      Submodule.subset_span ⟨_,(l j).property,rfl⟩
    have right : g i - f (l j).val ∈ V :=
      Submodule.subset_span ⟨j,Set.mem_univ _,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,left,_,right,?_⟩
    rw [Pi.sub_apply,read j]
    abel
  apply (Submodule.finrank_mono sub).trans
  exact (Nat.le_add_right _ _).trans
    ((Submodule.finrank_sup_add_finrank_inf_eq H V).le.trans (Nat.add_le_add cost change))

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # A uniform choice between sparse differences and laminar supports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem uniform_of_tables (tables : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J) (Y : Bits J →ₗ[ZMod 2] Bits I)
      (D R : Set J) (k : ℕ), Minimal W Y D R k →
      ∀ v w, IdentityRows W D v → IdentityRows W R w →
      ∀ l : R → D, (∀ i : R, i.val ∈ D → (l i).val = i.val) →
        (∀ i : R, i.val ∉ D → (l i).val ∉ R) →
        finrank (ZMod 2) (rows (fun i : R ↦ Y (w i.val) - Y (v (l i).val)) Set.univ) ≤ pivotBound k)) :
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits L) (d : Bits L →ₗ[ZMod 2] Bits I)
      (k : ℕ), finrank (ZMod 2) (LinearMap.ker d) ≤ 1 →
      (∀ D, chart W D → low W (d.comp H) D k ∨ forest W H D k) →
      (∀ D, chart W D → low W (d.comp H) D k) ∨
      (∀ D, chart W D → forest W H D (uniformBound k)) := by
  intro I J L _ _ _ W H d k ker alt
  by_cases all : ∀ D, chart W D → low W (d.comp H) D k
  · exact Or.inl all
  push Not at all
  right
  intro R start w base
  obtain ⟨D,minimal⟩ := findMinimal W (d.comp H) R k start all
  have lam := (alt D minimal.stop).resolve_left minimal.fail
  choose! v mem unit using (onUnits W D).mp minimal.stop.2
  have idn : IdentityRows W D v := ⟨minimal.stop,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  obtain ⟨l,fixed,moved⟩ := relabel W D R minimal.stop start
  have bound := tables W (d.comp H) D R k minimal v w idn base l fixed moved
  rw [uniformBound, Nat.add_assoc]
  refine pullLaminar (H ∘ v) (H ∘ w) D R l _ _ (lam v idn) ?_
  refine le_trans (liftRank _ _ d ker) ?_
  have eq : (d ∘ fun i : R ↦ (H ∘ w) i.val - (H ∘ v) (l i).val) =
      (fun i : R ↦ d (H (w i.val)) - d (H (v (l i).val))) := by
    funext i
    exact map_sub d _ _
  rw [eq]
  exact Nat.add_le_add_right bound 1

theorem uniform :
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits L) (d : Bits L →ₗ[ZMod 2] Bits I)
      (k : ℕ), finrank (ZMod 2) (LinearMap.ker d) ≤ 1 →
      (∀ D, chart W D → low W (d.comp H) D k ∨ forest W H D k) →
      (∀ D, chart W D → low W (d.comp H) D k) ∨
      (∀ D, chart W D → forest W H D (uniformBound k)) := uniform_of_tables betweenTables

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end

/-! # Realizing arbitrary physical pins by a subset of chart rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Block Binary Module
open scoped Classical

theorem extendTest :
    open Finset Matrix Function Cap Saturation in
    ∀ {J : Type} [Fintype J] (W : Space J) (F : Set J),
      ∃ D R v, IdentityRows W D v ∧ R ⊆ D ∧ center W F = rows v R := by
  intro J _ W F
  obtain ⟨A, sub, _, same, rank⟩ := Grid.rank_extend W ∅ F
  have empty : onto W ∅ := fun y ↦ ⟨0, W.zero_mem, by simp⟩
  simp only [Set.empty_union] at same rank
  simp only [Mark.rk, (rankRules W ∅).2.1.mp empty, Set.ncard_empty,
    zero_add] at same rank
  have pins : center W F = center W A := by
    apply Submodule.eq_of_le_of_finrank_eq (cut_sub le_rfl sub)
    have first := (rankRules W F).2.2
    have second := (rankRules W A).2.2
    omega
  have full : sees W (A ∪ Set.univ) :=
    fun x _ zero ↦ funext fun i ↦ zero i (.inr (Set.mem_univ i))
  obtain ⟨R, _, apart, base⟩ := thinList W A Set.univ ((rankRules W A).2.1.mpr rank) full
  choose! v mem unit using (onUnits W (A ∪ R)).mp base.2
  have idRows : IdentityRows W (A ∪ R) v := ⟨base, fun i hi ↦ ⟨mem i hi, unit i hi⟩⟩
  have diff : (A ∪ R) \ R = A := by
    ext i
    exact ⟨fun h ↦ h.1.resolve_right h.2,
      fun hi ↦ ⟨.inl hi, Set.disjoint_left.mp apart hi⟩⟩
  refine ⟨A ∪ R, R, v, idRows, Set.subset_union_right, ?_⟩
  rw [(rowsSection W _ v idRows R Set.subset_union_right).1, diff, pins]

theorem forestPins_of_laminar (lp : (
    open Finset Matrix Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      laminarCost f D k → closePairs (parity (rows f D)) k)) :
    open Finset Matrix Function Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J]
      (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits I) (k : ℕ),
      (∀ D, chart W D → forest W H D k) →
      ∀ F, closePairs (parity ((center W F).map H)) k := by
  intro I J _ _ W H k all F
  obtain ⟨D, R, v, base, sub, pins⟩ := extendTest W F
  have image : (center W F).map H = rows (H ∘ v) R := by
    rw [pins, rows, rows, Submodule.map_span, Set.image_image, Function.comp_def]
  rw [image]
  obtain ⟨g, nested, bound⟩ := all D base.1 v base
  apply lp (H ∘ v) R k
  refine ⟨g, fun i hi j hj ↦ nested i (sub hi) j (sub hj), ?_⟩
  exact (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono sub))).trans bound

end GroupOptimization.DeltaModularIP.Shared.Interpolation
