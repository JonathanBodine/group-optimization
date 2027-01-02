import GroupOptimization.DeltaModularIP.Shared.Detour.Wall
import GroupOptimization.DeltaModularIP.Shared.OddChart.Properties
import GroupOptimization.DeltaModularIP.Shared.Switch.Star

/-! # A rational chart with its information coordinates in a prescribed set -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Matrix Binary Module Replication
open scoped Classical

namespace Observations

/-- Lift the rows of a chart for the projection. Separation ensures that the
unit readings recover the entire word, including the unobserved positions. -/
theorem chart {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (P : Set E)
    (sep : ∀ y ∈ L, (∀ i ∈ P, y i = 0) → y = 0) :
    ∃ (n : ℕ) (J : Fin n → E) (A : Matrix (Fin n) E ℚ),
      n ≤ finrank ℚ L ∧ (∀ i, J i ∈ P) ∧ A.submatrix id J = 1 ∧ Display.space A = L ∧
      ∀ x ∈ L, x = ∑ i, x (J i) • A.row i := by
  let n := finrank ℚ (project L P)
  obtain ⟨j,B,one,space,_,inj,_⟩ := OddChart.choose (project L P) (n := n) rfl
  have lift (i : Fin n) : ∃ y ∈ L, restrictCoords ℚ P y = B.row i := by
    apply mem_project.mp
    rw [← space]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose rows mem eq using lift
  let A := Matrix.of rows
  let J : Fin n → E := fun i ↦ j i
  have entry (i k : Fin n) : A i (J k) = if i = k then 1 else 0 := by
    refine (congrFun (eq i) (j k)).trans ?_
    change B.submatrix id j i k = _
    rw [one,Matrix.one_apply]
  have recover (x : E → ℚ) (hx : x ∈ L) : x = ∑ i, x (J i) • A.row i := by
    apply sub_eq_zero.mp
    refine sep _ (L.sub_mem hx (L.sum_mem fun i _ ↦ L.smul_mem _ (mem i))) ?_
    intro e he
    suffices zero : restrictCoords ℚ P (x - ∑ i, x (J i) • A.row i) = 0 from
      congrFun zero ⟨e,he⟩
    apply inj (mem_project.mpr ⟨_,L.sub_mem hx (L.sum_mem fun i _ ↦
      L.smul_mem _ (mem i)),rfl⟩) (project L P).zero_mem
    funext k
    change x (J k) - (∑ i, x (J i) • A.row i) (J k) = 0
    simp [Finset.sum_apply,Matrix.row,entry]
  refine ⟨n,J,A,finrank_project_le L P,fun i ↦ (j i).property,?_,?_,recover⟩
  · ext i k
    exact (entry i k).trans (Matrix.one_apply.symm)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  intro x hx
  rw [recover x hx]
  exact (Display.space A).sum_mem fun i _ ↦
    (Display.space A).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

end Observations

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # Bounded observations in a two-dimensional section -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Binary Cap Matrix Module Saturation
open scoped Classical

namespace Observations

def terms (d : ℕ) : Set ℚ := {x | x = 0 ∨ |x| ∈ Display.ratio d}

theorem finite (d : ℕ) : (terms d).Finite := by
  have h := Display.ratio_finite d
  refine ((h.union (h.image (fun x ↦ -x))).insert 0).subset ?_
  rintro x (rfl|hx)
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  rcases le_total 0 x with pos|neg
  · exact .inl (abs_of_nonneg pos ▸ hx)
  exact .inr ⟨|x|,hx,by simp [abs_of_nonpos neg]⟩

/-- Complete a one-entry minor using the other identity columns. -/
theorem entry {E : Type} [Fintype E] {n d : ℕ} {J : Fin n → E} {A : Matrix (Fin n) E ℚ}
    (one : A.submatrix id J = 1) (cap : rho (Display.space A) ≤ d)
    (i : Fin n) (j : E) : A i j ∈ terms d := by
  by_cases zero : A i j = 0
  · exact .inl zero
  obtain ⟨I,eq⟩ := exists_full_minor_eq_of_identity one (fun _ : Fin 1 ↦ i)
    (fun _ ↦ j) (Function.injective_of_subsingleton _)
  rw [Matrix.det_fin_one] at eq
  have unit : 1 ∈ Schur.magnitudes A := ⟨one_ne_zero,J,by rw [one,det_one,abs_one]⟩
  exact .inr (Display.magnitudes_subset_ratio unit (rho_le_iff.mp cap)
    ⟨abs_ne_zero.mpr zero,I,congrArg abs eq⟩)

theorem scaled {d : ℕ} {c x : ℚ} (hc : small c) (hx : x ∈ terms d) :
    c * x ∈ terms d := by
  rcases hc with rfl|rfl|rfl
  · exact .inl (zero_mul _)
  · rwa [one_mul]
  simp only [terms,Set.mem_ofPred_eq,neg_mul,one_mul,neg_eq_zero,abs_neg]
  exact hx

theorem two_terms {d n : ℕ} (hn : n ≤ 2) (x : Fin n → ℚ) (hx : ∀ i, x i ∈ terms d) :
    (∑ i, x i) ∈ Set.image2 (· + ·) (terms d) (terms d) := by
  have zero : 0 ∈ terms d := .inl rfl
  interval_cases n
  · exact ⟨0,zero,0,zero,by simp⟩
  · exact ⟨x 0,hx 0,0,zero,by simp⟩
  exact ⟨x 0,hx 0,x 1,hx 1,(Fin.sum_univ_two x).symm⟩

end Observations

open Observations

theorem values :
    open Finset Function in
    open Relations Replication Subdivision BoxGrid Switch in
    ∀ d : ℕ, ∃ A : Set ℚ, A.Finite ∧
      ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (P : Set E),
      rho L ≤ d → finrank ℚ L ≤ 2 →
      (∀ y ∈ L, (∀ i ∈ P, y i = 0) → y = 0) →
      ∀ x ∈ L, (∀ i ∈ P, small (x i)) → ∀ j, x j ∈ A := by
  intro d
  refine ⟨_,(finite d).image2 (· + ·) (finite d),?_⟩
  intro E _ L P cap dim sep x hx obs j
  obtain ⟨n,J,A,count,sub,one,eq,recover⟩ := chart L P sep
  rw [← eq] at cap
  have sum : x j = ∑ i, x (J i) * A i j := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row] using congrFun (recover x hx) j
  rw [sum]
  exact two_terms (count.trans dim) _ fun i ↦ scaled (obs _ (sub i)) (entry one cap i j)

/-- Pinned coordinates contribute only zero. On the complement the cap
cannot increase, and the surviving observations still separate the section. -/
theorem pinValues :
    open Finset Function in
    open Relations Replication Subdivision BoxGrid Switch in
    ∀ d : ℕ, ∃ A : Set ℚ, A.Finite ∧
      ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (P S : Set E),
      rho L ≤ d → finrank ℚ (pinned L S) ≤ 2 →
      (∀ y ∈ L, (∀ i ∈ P, y i = 0) → y = 0) →
      ∀ x ∈ pinned L S, (∀ i ∈ P, small (x i)) → ∀ j, x j ∈ A := by
  intro d
  obtain ⟨A,fin,vals⟩ := values d
  refine ⟨insert 0 A,fin.insert _,?_⟩
  intro E _ L P S cap dim sep x hx obs j
  by_cases hit : j ∈ S
  · exact .inl (congrFun (LinearMap.mem_ker.mp hx.2) ⟨j,hit⟩)
  have rank : finrank ℚ (sectionSpace L Sᶜ) ≤ 2 := by
    rw [finrank_sectionSpace_eq_finrank_inf_ker,compl_compl]
    exact dim
  let Q := (Subtype.val : ↥(Sᶜ) → E) ⁻¹' P
  have separate (y) (hy : y ∈ sectionSpace L Sᶜ) (off : ∀ i ∈ Q, y i = 0) : y = 0 := by
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    rw [compl_compl] at zero
    have vanish : z = 0 := by
      apply sep _ hz
      intro i hi
      by_cases inside : i ∈ S
      · exact congrFun zero ⟨i,inside⟩
      exact off ⟨i,inside⟩ hi
    rw [vanish,map_zero]
  have mem : restrictCoords ℚ Sᶜ x ∈ sectionSpace L Sᶜ :=
    mem_sectionSpace.mpr ⟨x,hx.1,by rw [compl_compl]; exact LinearMap.mem_ker.mp hx.2,rfl⟩
  exact .inr (vals _ Q ((rho_section_le L Sᶜ).trans cap) rank separate _ mem
    (fun i hi ↦ obs i hi) ⟨j,hit⟩)

end GroupOptimization.DeltaModularIP.Shared.Detour

/-! # A bound on the support of one row on separated sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

theorem observed :
    ∀ d : ℕ, ∃ A : Set ℚ, A.Finite ∧
      ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V) (e : E) (C : I → V → ℚ),
      Bypass a z e → Neutral C → rho (model a z e C) ≤ d →
        ∀ t : V → Option Unit, Star a z t → ∀ i, C i ⬝ᵥ signal t ∈ A := by
  intro d
  obtain ⟨A,finite,uniform⟩ := pinValues d
  refine ⟨A,finite,?_⟩
  intro E V I _ _ _ a z e C bypass neutral cap t star i
  let P := Set.range (Sum.inl : Others e → Others e ⊕ I)
  let S := pins a z e I t
  let x := obs a z e C (signal t)
  have live : x ∈ pinned (model a z e C) S := by
    refine ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext j
    obtain ⟨_,⟨j,hj,rfl⟩⟩ := j
    change signal t (z j.val) - signal t (a j.val) = 0
    change t (a j.val) = t (z j.val) at hj
    simp [signal,hj]
  refine uniform (model a z e C) P S cap (twoParameters a z e C t neutral star)
    (fun y hy empty ↦ determined a z e C bypass neutral y hy
      (fun j ↦ empty _ (Set.mem_range_self j))) x live ?_ (.inr i)
  rintro _ ⟨j,rfl⟩
  change small (signal t (z j.val) - signal t (a j.val))
  unfold signal small
  split_ifs <;> norm_num

theorem thinRows :
    ∀ d : ℕ, ∃ h n, ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
      (a z : E → V) (e : E) (C : I → V → ℚ) (S : Set V),
      Bypass a z e → Neutral C → rho (model a z e C) ≤ d → Mobile a z S h → Thin C S n := thinFrom observed

end GroupOptimization.DeltaModularIP.Shared.Detour

end

/-! # Counting the columns left after removing the template supports -/

namespace GroupOptimization.DeltaModularIP.Shared.Detour

open Function Relations Switch
open scoped Classical

/-- Each column needs two rows, and no row can serve two columns. -/
theorem doubleCount :
    open Finset Matrix Module Binary Cap Saturation in
    open Replication Subdivision BoxGrid in
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (S : Set V),
      Thin A S 1 →
      (∀ v ∈ S, column A v ≠ 0 ∧ (∑ i, A i v) = 0) → 2*S.ncard ≤ Fintype.card I := by
  intro I V _ _ A S thin test
  have two (v : S) : ∃ i j, A i v ≠ 0 ∧ A j v ≠ 0 ∧ i ≠ j := by
    obtain ⟨live,even⟩ := test v v.property
    obtain ⟨i,hi⟩ := Function.ne_iff.mp live
    change A i v ≠ 0 at hi
    by_contra! alone
    have van (j) (ne : j ≠ i) : A j v = 0 := by
      by_contra nz
      exact ne (alone i j hi nz).symm
    exact hi ((Fintype.sum_eq_single i van).symm.trans even)
  choose i j a b ne using two
  let f (x : S × Bool) := if x.2 then i x.1 else j x.1
  have hit (x : S × Bool) : A (f x) x.1 ≠ 0 := by
    unfold f
    split
    · exact a _
    exact b _
  have inj : Injective f := by
    intro x y eq
    have same : x.1 = y.1 := by
      apply Subtype.ext
      exact Set.ncard_le_one_iff_subsingleton.mp (thin (f x))
        ⟨x.1.property,hit x⟩ ⟨y.1.property,by rw [eq]; exact hit y⟩
    rcases x with ⟨v,c⟩
    rcases y with ⟨w,d⟩
    change v = w at same
    subst w
    cases c <;> cases d <;> simp [f,ne v,(ne v).symm] at eq ⊢
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_bool,← Nat.card_eq_fintype_card (α := ↥S),
    Nat.card_coe_set_eq,mul_comm] at bound
  exact bound

private theorem supports_bound {I V : Type} [Fintype I] [Fintype V] {A : I → Bits V}
    {S : Set V} {n : ℕ} (thin : Thin A S n) (D : Set I) :
    (⋃ j ∈ D, {v ∈ S | A j v ≠ 0}).ncard ≤ D.ncard * n := by
  induction D, Set.toFinite D using Set.Finite.induction_on with
  | empty => simp
  | @insert i D fresh _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (thin i) ih)

theorem binaryLimit :
    open Finset Matrix Module Binary Cap Saturation in
    open Replication Subdivision BoxGrid in
    ∀ p n : ℕ, ∃ h b : ℕ, ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
      (a z : E → V) (A : I → Bits V) (S : Set V),
      Switch.Even A → Mobile a z S h → ¬ HasMinor (system a z A) (Clique.gradient p) →
      Thin A S n → (∀ v ∈ S, column A v ≠ 0 ∧ (∑ i, A i v) = 0) →
        2*S.ncard ≤ Fintype.card I + b := by
  intro p n
  obtain ⟨h,l,bound⟩ := interiorBound p
  refine ⟨h,2*(l+l+l*n),?_⟩
  intro E V I _ _ _ a z A S even mobile no thin test
  obtain ⟨D,X,Y,best⟩ := Switch.choose A S
  obtain ⟨x,y,dis,ia,ib⟩ := best.1
  have inj : Injective (Subtype.val : D → I) := Subtype.val_injective
  have rich : Rich (A ∘ (Subtype.val : D → I)) S :=
    ⟨X,Y,x,y,dis,fun i j eq ↦ inj (ia i.property j.property eq),
      fun i j eq ↦ inj (ib i.property j.property eq)⟩
  have size := bound a z (A ∘ (Subtype.val : D → I)) S (fun i ↦ even i.val) mobile
    (fun minor ↦ no ((rowMinor _ _ A Subtype.val inj).trans minor)) rich
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at size
  let B := X ∪ Y ∪ (⋃ j ∈ D, {v ∈ S | A j v ≠ 0})
  have small : B.ncard ≤ l+l+l*n :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (best.2.1.trans size)
        (best.2.2.1.trans size))) ((supports_bound thin D).trans (Nat.mul_le_mul_right n size)))
  have one : Thin A (S \ B) 1 := by
    intro i
    obtain ⟨j,hj,good⟩ := templates _ _ _ _ _ best i
    refine (Set.ncard_le_ncard ?_).trans good
    rintro v ⟨⟨hv,out⟩,nz⟩
    refine ⟨⟨hv,fun hit ↦ out (.inl hit)⟩,?_⟩
    intro eq
    exact out (.inr (Set.mem_biUnion hj ⟨hv,eq ▸ nz⟩))
  have count := doubleCount A _ one (fun v hv ↦ test v hv.1)
  have cover : S ⊆ (S \ B) ∪ B := by
    intro v hv
    by_cases hit : v ∈ B
    · exact .inr hit
    exact .inl ⟨hv,hit⟩
  have := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  omega

end GroupOptimization.DeltaModularIP.Shared.Detour
