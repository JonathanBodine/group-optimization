import GroupOptimization.DeltaModularIP.Shared.Binary.SparseRepair
import GroupOptimization.DeltaModularIP.Shared.Flag.Internal

/-! # Nested graded minors

The labels in a second grade are nested subtypes. We explicitly pull back
along their original names so that regularity is independent of indexing.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary Replication

section

variable {ι K : Type} [Field K] {U : Submodule K (ι → K)} {A B : Set ι}

theorem mem_grade {y : ↥(B \ A) → K} :
    y ∈ grade U A B ↔ ∃ x ∈ U, (∀ i ∈ A, x i = 0) ∧ ∀ i : ↥(B \ A), x i = y i := by
  constructor
  · rintro ⟨x,⟨hx,hA⟩,rfl⟩
    exact ⟨x,hx,fun i hi ↦ congrFun (LinearMap.mem_ker.mp hA) ⟨i,hi⟩,fun _ ↦ rfl⟩
  rintro ⟨x,hx,hA,hxy⟩
  exact ⟨x,⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ hA _ i.property)⟩,funext hxy⟩

/-- Restrict to B, then contract A, retaining the original labels. -/
theorem grade_eq_section_project (U : Submodule K (ι → K)) (hAB : A ⊆ B) :
    grade U A B = copies (sectionSpace (project U B) {i : B | i.val ∉ A})
      (fun i : ↥(B \ A) ↦ ⟨⟨i.val,i.2.1⟩,i.2.2⟩) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,hA,hxy⟩ := mem_grade.mp hy
    refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr
      ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,?_,rfl⟩,funext hxy⟩
    exact funext fun i ↦ hA _ (not_not.mp i.property)
  intro hy
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hy
  obtain ⟨z,hz,ha,rfl⟩ := mem_sectionSpace.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_project.mp hz
  refine mem_grade.mpr ⟨x,hx,fun i hi ↦ ?_,fun _ ↦ rfl⟩
  exact congrFun ha ⟨⟨i,hAB hi⟩,fun hn ↦ hn hi⟩

variable {X Y : Set ι}

/-- Read an inner layer using the labels of the original space. -/
def inner (hAX : A ⊆ X) (hYB : Y ⊆ B) (i : ↥(Y \ X)) :
    ↥(((Subtype.val : ↥(B \ A) → ι) ⁻¹' Y) \ (Subtype.val ⁻¹' X)) :=
  ⟨⟨i.val,hYB i.2.1,fun h ↦ i.2.2 (hAX h)⟩,i.2.1,i.2.2⟩

theorem grade_eq_nested (U : Submodule K (ι → K))
    (hAX : A ⊆ X) (hXY : X ⊆ Y) (hYB : Y ⊆ B) :
    grade U X Y =
      copies (grade (grade U A B) (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y))
        (inner hAX hYB) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,hX,hxz⟩ := mem_grade.mp hz
    have h₁ : restrictCoords K (B \ A) x ∈ grade U A B :=
      mem_grade.mpr ⟨x,hx,fun i hi ↦ hX i (hAX hi),fun _ ↦ rfl⟩
    refine mem_copies.mpr ⟨_,mem_grade.mpr
      ⟨_,h₁,fun i hi ↦ hX _ hi,fun _ ↦ rfl⟩,funext hxz⟩
  intro hz
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hz
  obtain ⟨w,hw,hX,he⟩ := mem_grade.mp hv
  obtain ⟨x,hx,hA,hxw⟩ := mem_grade.mp hw
  refine mem_grade.mpr ⟨x,hx,fun i hi ↦ ?_,fun i ↦ ?_⟩
  · by_cases ha : i ∈ A
    · exact hA i ha
    let j : ↥(B \ A) := ⟨i,hYB (hXY hi),ha⟩
    exact (hxw j).trans (hX j hi)
  exact (hxw _).trans (he (inner hAX hYB i))

end

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) {A B X Y : Set ι}

theorem regular_grade_of_regular_project [Fintype ι] (hAB : A ⊆ B)
    (h : Regular (project U B)) : Regular (grade U A B) := by
  classical
  rw [grade_eq_section_project U hAB]
  exact Replication.regular _ (h.sectionSpace _)

theorem regular_grade [Fintype ι] (hAB : A ⊆ B) (h : Regular U) : Regular (grade U A B) :=
  regular_grade_of_regular_project U hAB (h.project _)

/-- Nonregularity persists when viewing a layer inside any larger interval. -/
theorem nonregular_grade_grade (hAX : A ⊆ X) (hXY : X ⊆ Y) (hYB : Y ⊆ B)
    (h : ¬ Regular (grade U X Y)) :
    ¬ Regular (grade (grade U A B) (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y)) := by
  intro hr
  apply h
  rw [grade_eq_nested U hAX hXY hYB]
  exact Replication.regular _ hr

theorem nonregular_superinterval [Fintype ι] (hAX : A ⊆ X) (hXY : X ⊆ Y) (hYB : Y ⊆ B)
    (h : ¬ Regular (grade U X Y)) : ¬ Regular (grade U A B) := by
  classical
  exact fun hr ↦ nonregular_grade_grade U hAX hXY hYB h
    (regular_grade _ (Set.preimage_mono hXY) hr)

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Counting nonregular layers without assuming a strict flag -/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- The one-step flag works also on the empty ground set. -/
theorem counts_nonempty : (counts U).Nonempty := by
  let F := fun i : ℕ ↦ if i = 0 then (∅ : Set ι) else Set.univ
  have hm : Monotone F := by
    intro i j hij
    by_cases hi : i = 0
    · simp [F,hi]
    have hj : j ≠ 0 := by omega
    simp [F,hj]
  exact ⟨_,1,F,le_rfl,hm,by simp [F],by simp [F],rfl⟩

variable [Fintype ι]

/-- Absorb skipped layers into intervals ending just after each chosen layer.
The resulting chain may stop before the whole ground set. -/
theorem chain_of_bad {F : ℕ → Set ι} (hF : Monotone F) (k : ℕ) :
    ∃ G : ℕ → Set ι, Monotone G ∧
      ∀ i, i < (bad U F k).card → ¬ Regular (grade U (G i) (G (i+1))) := by
  classical
  let T := bad U F k
  let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  let G := fun i : ℕ ↦ {x | ∃ j : Fin T.card, j.val < i ∧ x ∈ F (e j + 1)}
  have hm : Monotone G := by
    rintro i i' hii' x ⟨j,hj,hx⟩
    exact ⟨j,hj.trans_le hii',hx⟩
  refine ⟨G,hm,fun i hi ↦ ?_⟩
  let t : Fin T.card := ⟨i,hi⟩
  have hn : ¬ Regular (grade U (F (e t)) (F (e t + 1))) :=
    (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl t)).2
  refine nonregular_superinterval U ?_ (hF (Nat.le_succ _)) ?_ hn
  · rintro x ⟨j,hj,hx⟩
    exact hF (Nat.succ_le_of_lt (e.strictMono (show j < t from hj))) hx
  exact fun _ hx ↦ ⟨t,Nat.lt_succ_self i,hx⟩

/-- A bound on chains of nonregular intervals controls every ordinary flag,
including flags with repetitions and arbitrarily many regular layers. -/
theorem bound_of_chains {b : ℕ}
    (h : ∀ (G : ℕ → Set ι) (k : ℕ), Monotone G →
      (∀ i, i < k → ¬ Regular (grade U (G i) (G (i+1)))) → k ≤ b) :
    ∀ t ∈ counts U, t ≤ b := by
  rintro _ ⟨k,F,_,hF,_,_,rfl⟩
  obtain ⟨G,hG,hbad⟩ := chain_of_bad U hF k
  exact h G _ hG hbad

omit [Fintype ι] in
/-- Nonregularity forces at least one label in the layer. -/
theorem strict_of_nonregular {A B : Set ι} (hAB : A ⊆ B)
    (h : ¬ Regular (grade U A B)) : A ⊂ B := by
  refine ⟨hAB,fun hBA ↦ h ?_⟩
  have hz : grade U A B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x _
    rw [Submodule.mem_bot]
    exact funext fun i ↦ (i.2.2 (hBA i.2.1)).elim
  rw [hz]
  exact regular_bot

theorem counts_bdd : BddAbove (counts U) := by
  classical
  refine ⟨Fintype.card ι,bound_of_chains U ?_⟩
  intro F k hF hn
  have hs (i : ℕ) (hi : i ≤ k) : i ≤ (F i).toFinset.card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := strict_of_nonregular U (hF (Nat.le_succ i)) (hn i hi)
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Finset.card_lt_card (by simpa using hlt)))
  exact (hs k le_rfl).trans (Finset.card_le_univ _)

theorem nonregularity_mem : nonregularity U ∈ counts U :=
  Nat.sSup_mem (counts_nonempty U) (counts_bdd U)

theorem bad_le {F : ℕ → Set ι} {k : ℕ} (hk : 1 ≤ k) (hm : Monotone F)
    (h₀ : F 0 = ∅) (h₁ : F k = Set.univ) :
    (bad U F k).card ≤ nonregularity U :=
  le_csSup (counts_bdd U) ⟨k,F,hk,hm,h₀,h₁,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Charging a change of regularity to a change of layer dimension

Along a fixed flag the dimensions of the graded spaces sum to the
original dimension. The grade of the intersection lies inside both
grades, so a change of regularity costs at least one dimension in one
of these inclusions. Summing charges gives the two codimensions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary Module Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

section
variable {K : Type} [Field K] (U : Submodule K (ι → K))

private def remaining (A : Set ι) := U ⊓ LinearMap.ker (restrictCoords K A)

private theorem layer_rank {A B : Set ι} (h : A ⊆ B) :
    finrank K (grade U A B) + finrank K (remaining U B) = finrank K (remaining U A) := by
  have eq : remaining U A ⊓ LinearMap.ker (restrictCoords K (B \ A)) = remaining U B := by
    ext x
    constructor
    · rintro ⟨⟨hx,ha⟩,hd⟩
      refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
      by_cases hi : i.val ∈ A
      · exact congrFun (LinearMap.mem_ker.mp ha) ⟨i.val,hi⟩
      exact congrFun (LinearMap.mem_ker.mp hd) ⟨i.val,i.property,hi⟩
    rintro ⟨hx,hb⟩
    have zero := LinearMap.mem_ker.mp hb
    exact ⟨⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i.val,h i.property⟩)⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i.val,i.property.1⟩)⟩
  have rank := finrank_map_add_finrank_inf_ker (remaining U A) (restrictCoords K (B \ A))
  rw [eq] at rank
  exact rank

theorem sum_finrank_grade {F : ℕ → Set ι} {k : ℕ} (hm : Monotone F)
    (h₀ : F 0 = ∅) (hk : F k = Set.univ) :
    ∑ i ∈ range k, finrank K (grade U (F i) (F (i+1))) = finrank K U := by
  have start : remaining U (F 0) = U := by
    rw [h₀,remaining]
    exact inf_eq_left.mpr fun _ _ ↦ LinearMap.mem_ker.mpr
      (funext fun i ↦ (Set.notMem_empty _ i.property).elim)
  have stop : remaining U (F k) = ⊥ := by
    rw [hk]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    change x = 0
    exact funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Set.mem_univ _⟩
  have total (r : ℕ) :
      (∑ i ∈ range r, finrank K (grade U (F i) (F (i+1)))) +
        finrank K (remaining U (F r)) = finrank K U := by
    induction r with
    | zero => rw [start]; simp
    | succ r ih =>
      rw [sum_range_succ,add_assoc,layer_rank U (hm (Nat.le_succ r))]
      exact ih
  have h := total k
  rw [stop,finrank_bot,add_zero] at h
  exact h

end

variable (U V : Submodule (ZMod 2) (ι → ZMod 2))

private theorem charge (A B : Set ι) :
    (if ¬ Regular (grade U A B) then 1 else 0) + 2 * finrank (ZMod 2) (grade (U ⊓ V) A B) ≤
    (if ¬ Regular (grade V A B) then 1 else 0) + finrank (ZMod 2) (grade U A B) +
      finrank (ZMod 2) (grade V A B) := by
  have hu : grade (U ⊓ V) A B ≤ grade U A B :=
    project_mono (inf_le_inf inf_le_left le_rfl) _
  have hv : grade (U ⊓ V) A B ≤ grade V A B :=
    project_mono (inf_le_inf inf_le_right le_rfl) _
  have a := Submodule.finrank_mono hu
  have b := Submodule.finrank_mono hv
  by_cases eq : grade U A B = grade V A B
  · rw [eq] at a ⊢
    omega
  have diff : finrank (ZMod 2) (grade (U ⊓ V) A B) ≠ finrank (ZMod 2) (grade U A B) ∨
      finrank (ZMod 2) (grade (U ⊓ V) A B) ≠ finrank (ZMod 2) (grade V A B) := by
    by_contra! same
    exact eq ((Submodule.eq_of_le_of_finrank_eq hu same.1).symm.trans
      (Submodule.eq_of_le_of_finrank_eq hv same.2))
  split_ifs <;> omega

/-- The sum of the codimensions bounds the change in the maximum number
of nonregular layers. Exchanging the spaces gives the other direction. -/
theorem lipschitz :
    ∀ {ι : Type} [Fintype ι] (U V : Submodule (ZMod 2) (ι → ZMod 2)),
      nonregularity U ≤ nonregularity V + Binary.codimSum U V := by
  intro ι _ U V
  obtain ⟨k,F,hk,hm,h₀,h₁,count⟩ := nonregularity_mem U
  have cost := codimSum_add_twice_finrank_inf U V
  have total := sum_le_sum (s := range k) (fun i _ ↦ charge U V (F i) (F (i+1)))
  simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,sum_finrank_grade _ hm h₀ h₁]
    at total
  have other := bad_le V hk hm h₀ h₁
  unfold bad at count other
  omega

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Concatenating a projection flag and a section flag

Read the projection flag first. Its last set pins the whole first shore
for each layer of the section flag. Restriction to the original labels of
each layer therefore recovers its graded space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary Replication Finset
open scoped Classical

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- A layer on surviving coordinates has the inherited pins in both endpoints. -/
private theorem liftBad {T : Set ι} (P : Set ι) (dis : ∀ i : T, i.val ∉ P)
    (V : Submodule (ZMod 2) (T → ZMod 2))
    (mem : ∀ y, y ∈ V ↔ ∃ x ∈ U, (∀ i ∈ P, x i = 0) ∧ restrictCoords (ZMod 2) T x = y)
    {A B : Set T} (h : ¬ Regular (grade V A B)) :
    ¬ Regular (grade U (P ∪ Subtype.val '' A) (P ∪ Subtype.val '' B)) := by
  let X := P ∪ Subtype.val '' A
  let Y := P ∪ Subtype.val '' B
  let f : ↥(B \ A) → ↥(Y \ X) := fun i ↦
    ⟨i.val.val, .inr ⟨i.val,i.2.1,rfl⟩, by
      rintro (hp | ⟨j,hj,he⟩)
      · exact dis i.val hp
      exact i.2.2 ((Subtype.ext he : j = i.val) ▸ hj)⟩
  have eq : grade V A B = copies (grade U X Y) f := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hA,hyz⟩ := mem_grade.mp hz
      obtain ⟨x,hx,hP,rfl⟩ := (mem y).mp hy
      refine mem_copies.mpr ⟨restrictCoords _ (Y \ X) x, mem_grade.mpr
        ⟨x,hx,?_,fun _ ↦ rfl⟩,funext hyz⟩
      rintro i (hp | ⟨j,hj,rfl⟩)
      · exact hP i hp
      exact hA j hj
    intro hz
    obtain ⟨w,hw,rfl⟩ := mem_copies.mp hz
    obtain ⟨x,hx,hX,hxw⟩ := mem_grade.mp hw
    exact mem_grade.mpr ⟨_, (mem _).mpr ⟨x,hx,fun i hi ↦ hX i (.inl hi),rfl⟩,
      fun j hj ↦ hX _ (.inr ⟨j,hj,rfl⟩),fun i ↦ hxw (f i)⟩
  intro hr
  exact h (eq.symm ▸ Replication.regular f hr)

theorem concat :
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι),
      nonregularity (Binary.project U S) + nonregularity (Binary.sectionSpace U Sᶜ) ≤
        nonregularity U := by
  intro ι _ U S
  obtain ⟨k,F,hk,mF,zF,tF,cF⟩ := nonregularity_mem (project U S)
  obtain ⟨l,G,_,mG,zG,tG,cG⟩ := nonregularity_mem (sectionSpace U Sᶜ)
  let H := fun i ↦ Subtype.val '' F i ∪ Subtype.val '' G (i-k)
  have mH : Monotone H := fun _ _ hij ↦ Set.union_subset_union
    (Set.image_mono (mF hij)) (Set.image_mono (mG (Nat.sub_le_sub_right hij _)))
  have left (i) (hi : i ≤ k) : H i = ∅ ∪ Subtype.val '' F i := by
    simp [H,Nat.sub_eq_zero_of_le hi,zG]
  have right (i) : H (k+i) = S ∪ Subtype.val '' G i := by
    have top : F (k+i) = Set.univ :=
      Set.eq_univ_of_univ_subset (tF ▸ mF (Nat.le_add_right k i))
    simp [H,top]
  have zero : H 0 = ∅ := by simp [left _ (Nat.zero_le k),zF]
  have top : H (k+l) = Set.univ := by
    simp [right,tG]
    exact Set.union_compl_self S
  let L := bad (project U S) F k
  let R := bad (sectionSpace U Sᶜ) G l
  have lt {i} (hi : i ∈ L) : i < k := mem_range.mp (mem_filter.mp hi).1
  have dis : Disjoint L (R.image (k + ·)) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (lt hj).not_ge (Nat.le_add_right k i)
  have sub : L ∪ R.image (k + ·) ⊆ bad U H (k+l) := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · have hi := lt h
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rw [left i hi.le, left (i+1) hi]
      apply liftBad U ∅ (fun _ ↦ Set.notMem_empty _) (project U S) _ (mem_filter.mp h).2
      intro y
      simp [mem_project]
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hjl := mem_range.mp (mem_filter.mp hj).1
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [right,add_assoc,right]
    apply liftBad U S (fun i ↦ i.property) (sectionSpace U Sᶜ) _ (mem_filter.mp hj).2
    intro y
    rw [mem_sectionSpace]
    simp only [compl_compl,funext_iff,restrictCoords_apply,Pi.zero_apply,Subtype.forall]
  have bound := (card_le_card sub).trans (bad_le U (by omega) mH zero top)
  have inj : Function.Injective (k + ·) := fun _ _ h ↦ Nat.add_left_cancel h
  rw [card_union_of_disjoint dis, card_image_of_injective _ inj] at bound
  rw [← cF,← cG]
  exact bound

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Detecting regularity by a single flag -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Finset Matrix Module Binary
open scoped Classical

variable {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))

omit [Fintype ι] in
/-- Read the grade on the entire ground set back on the original labels. -/
theorem regular_of_full_grade (h : Regular (grade U ∅ Set.univ)) : Regular U := by
  let p : ι → ↥((Set.univ : Set ι) \ ∅) := fun i ↦ ⟨i,by simp⟩
  have he : Replication.copies (grade U ∅ Set.univ) p = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Replication.mem_copies.mp hx
      obtain ⟨z,hz,_,hz'⟩ := mem_grade.mp hy
      exact (show z = Replication.read (ZMod 2) p y from funext fun i ↦ hz' (p i)) ▸ hz
    intro hx
    exact Replication.mem_copies.mpr
      ⟨_,mem_grade.mpr ⟨x,hx,by simp,fun _ ↦ rfl⟩,rfl⟩
  exact he ▸ Replication.regular p h

theorem vanishing :
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
      nonregularity U = 0 ↔ Regular U := by
  intro ι _ U
  constructor
  · intro hz
    apply regular_of_full_grade
    by_contra hn
    let F := fun i : ℕ ↦ if i = 0 then (∅ : Set ι) else Set.univ
    have hm : Monotone F := by
      intro i j hij
      by_cases hi : i = 0
      · simp [F,hi]
      have hj : j ≠ 0 := by omega
      simp [F,hj]
    have h : 0 ∈ bad U F 1 := Finset.mem_filter.mpr ⟨by simp,by simpa [F] using hn⟩
    exact Nat.not_lt_zero _ ((Finset.card_pos.mpr ⟨_,h⟩).trans_le
      ((bad_le U le_rfl hm (by simp [F]) (by simp [F])).trans_eq hz))
  intro hr
  obtain ⟨k,F,_,hm,_,_,he⟩ := nonregularity_mem U
  rw [← he,Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem fun i hi ↦
    (Finset.mem_filter.mp hi).2 (regular_grade U (hm (Nat.le_succ i)) hr)

theorem concat_compl (S : Set ι) :
    nonregularity (project U Sᶜ) + nonregularity (sectionSpace U S) ≤ nonregularity U := by
  have h := concat U Sᶜ
  rwa [compl_compl] at h

theorem monotonicity :
    ∀ {ι κ : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (V : Submodule (ZMod 2) (κ → ZMod 2)), Minor U V → nonregularity V ≤ nonregularity U := by
  intro ι κ _ U V h
  induction h with
  | refl => exact le_rfl
  | @project κ Y h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (Nat.le_add_right _ _).trans ((concat Y S).trans ih)
  | @sectionSpace κ Y h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (Nat.le_add_left _ _).trans ((concat_compl Y S).trans ih)

theorem nonregularity_le_cost : nonregularity U ≤ regularCost U := by
  obtain ⟨R,hr,he⟩ := exists_min_cost U
  have h := lipschitz U R
  rwa [(vanishing R).mpr hr,zero_add,he] at h

theorem lowerBound :
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
      nonregularity U ≤ 2 * regularDistance U := fun U ↦
  (nonregularity_le_cost U).trans (regularCost_le_twice_regularDistance U)

end GroupOptimization.DeltaModularIP.Shared.Flag

end

/-! # Binary splitting and the cost of a three-set cover

Separating the two projections enlarges the space by the cut order.
Separating the two sections shrinks it by the same amount. For a cover
by three regular projections, two successive projection splits suffice.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary

theorem split :
    open Finset Matrix Module in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι),
      regularDistance B ≤ regularDistance (project B S) +
        regularDistance (project B Sᶜ) + cutOrder B S ∧
      regularDistance B ≤ regularDistance (sectionSpace B S) +
        regularDistance (sectionSpace B Sᶜ) + cutOrder B S := by
  classical
  intro ι _ B S
  constructor
  · have gap : distance B (cutSum S (project B S) (project B Sᶜ)) = cutOrder B S := by
      rw [distance_of_le (le_cutSum_project B S),finrank_cutSum,cutOrder]
    rw [add_comm _ (cutOrder B S),← gap]
    exact (regularDistance_triangle _ _).trans
      (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)
  have gap : distance B (cutSum S (sectionSpace B S) (sectionSpace B Sᶜ)) =
      cutOrder B S := by
    rw [distance_comm,distance_of_le (cutSum_sectionSpace_le B S),finrank_cutSum]
    have := finrank_sectionSpace_add_finrank_project B S
    have h := cutOrder_add_finrank_sectionSpace B Sᶜ
    rw [cutOrder_compl] at h
    omega
  rw [add_comm _ (cutOrder B S),← gap]
  exact (regularDistance_triangle _ _).trans
    (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)

private theorem nested {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {S Y : Set ι} {T : Set S} (h : Regular (project U Y))
    (inside : ∀ i : T, i.val.val ∈ Y) : Regular (project (project U S) T) := by
  let p : T → Y := fun i ↦ ⟨i.val.val,inside i⟩
  have eq : project (project U S) T = Replication.copies (project U Y) p := by
    rw [project,project,Replication.copies,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  rw [eq]
  exact Replication.regular p h

theorem cover_cost {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {X Y Z : Set ι}
    (hx : Regular (project U X)) (hy : Regular (project U Y)) (hz : Regular (project U Z))
    (hc : X ∪ Y ∪ Z = Set.univ) :
    regularDistance U ≤ cutOrder U X + cutOrder U Y := by
  classical
  let T : Set ↥(Xᶜ) := Subtype.val ⁻¹' Y
  have left : Regular (project (project U Xᶜ) T) := nested hy fun i ↦ i.property
  have right : Regular (project (project U Xᶜ) Tᶜ) := by
    refine nested hz fun i ↦ ?_
    have mem : i.val.val ∈ X ∪ Y ∪ Z := by rw [hc]; exact Set.mem_univ _
    rcases mem with (x|y)|z
    · exact (i.val.property x).elim
    · exact (i.property y).elim
    exact z
  have first := (split U X).1
  have second := (split (project U Xᶜ) T).1
  rw [hx.zero,zero_add,add_comm] at first
  rw [left.zero,right.zero,zero_add,zero_add] at second
  exact first.trans (Nat.add_le_add_left (second.trans (cutOrder_project_le U Xᶜ Y)) _)

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # A consistent choice of small shores from a lower-count bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Finset Matrix Module Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {a L : ℕ}

omit [Fintype ι] in
theorem Tangle.lower {l : ℕ} {P : Set ι → Prop} (h : Tangle U L P)
    (hl : l ≤ L) : Tangle U l P :=
  ⟨fun X hx ↦ h.orient X (hx.trans hl),fun X Y Z hx hy hz ↦
    h.avoid X Y Z (hx.trans hl) (hy.trans hl) (hz.trans hl),h.single⟩

omit [Fintype ι] in
theorem regular_singleton (i : ι) (V : Submodule (ZMod 2) (↥({i} : Set ι) → ZMod 2)) :
    Regular V := by
  apply regularDistance_eq_zero_iff.mp
  have := regularDistance_le_corank V
  have := regularDistance_le_finrank V
  have : Fintype.card ↥({i} : Set ι) = 1 := by simp
  omega

/-- The two full-count minors must be on the same shore. On the other
shore both the projection and section have count zero. -/
theorem align {p q r s k : ℕ} (h₁ : p + s ≤ k) (h₂ : q + r ≤ k)
    (hp : k ≤ p ∨ k ≤ q) (hs : k ≤ r ∨ k ≤ s) :
    (p = 0 ∧ r = 0) ∨ (q = 0 ∧ s = 0) := by omega

theorem regular_side (ha : LowerCount U a) (hd : 2 * a + L < regularDistance U)
    (S : Set ι) (hl : cutOrder U S ≤ L) : Small U S ∨ Small U Sᶜ := by
  have hp : nonregularity U ≤ nonregularity (project U S) ∨
      nonregularity U ≤ nonregularity (project U Sᶜ) := by
    by_contra! h
    have := ha _ (.project .refl S) h.1
    have := ha _ (.project .refl Sᶜ) h.2
    have := (split U S).1
    omega
  have hs : nonregularity U ≤ nonregularity (sectionSpace U S) ∨
      nonregularity U ≤ nonregularity (sectionSpace U Sᶜ) := by
    by_contra! h
    have := ha _ (.sectionSpace .refl S) h.1
    have := ha _ (.sectionSpace .refl Sᶜ) h.2
    have := (split U S).2
    omega
  rcases align (concat U S) (concat_compl U S) hp hs with h | h
  · exact Or.inl ⟨(vanishing _).mp h.1,(vanishing _).mp h.2⟩
  exact Or.inr ⟨(vanishing _).mp h.1,(vanishing _).mp h.2⟩

/-- The sharper two-cut threshold. -/
theorem orientation :
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (a L : ℕ), LowerCount B a →
      max (2 * a + L) (2 * L) < regularDistance B → Tangle B L (Small B) := by
  intro ι _ U a L ha hd
  refine ⟨?_,?_,fun i ↦ ⟨regular_singleton i _,regular_singleton i _⟩⟩
  · intro S hl
    constructor
    · intro hx hy
      have h := (split U S).1
      rw [hx.1.zero,hy.1.zero] at h
      omega
    exact (regular_side ha (by omega) S hl).resolve_right
  intro X Y Z hx hy _ hX hY hZ hc
  have := cover_cost hX.1 hY.1 hZ.1 hc
  omega

end GroupOptimization.DeltaModularIP.Shared.Flag

end

/-! # Chains and single-word extensions

A chain with arbitrary endpoints embeds into a complete flag by adding
two endpoints. Adjoining one word costs at most one nonregular layer
by the codimension estimate.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary Finset Module
open scoped Classical

variable {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))

theorem chain_le (F : ℕ → Set ι) (n : ℕ) (h : Monotone F)
    (hb : ∀ i, i < n → ¬ Regular (grade U (F i) (F (i+1)))) :
    n ≤ nonregularity U := by
  let G := fun i : ℕ ↦ if i = 0 then (∅ : Set ι) else
    if i ≤ n+1 then F (i-1) else Set.univ
  have mono : Monotone G := by
    intro i j hij
    dsimp only [G]
    split_ifs <;> first | exact Set.empty_subset _ | exact Set.subset_univ _ |
      exact h (Nat.sub_le_sub_right hij 1) | omega
  have step (i : ℕ) (hi : i ≤ n) : G (i+1) = F i := by simp [G,hi]
  have top : G (n+2) = Set.univ := by simp [G]
  refine le_trans ?_ (bad_le U (by omega : 1 ≤ n+2) mono (by simp [G]) top)
  rw [← card_range n]
  refine card_le_card_of_injOn Nat.succ ?_ Nat.succ_injective.injOn
  intro i hi
  have lt := mem_range.mp hi
  refine mem_filter.mpr ⟨mem_range.mpr (by simp; omega),?_⟩
  rw [step i lt.le,step (i+1) lt]
  exact hb i lt

theorem adjoin_le (w : ι → ZMod 2) :
    nonregularity (U ⊔ Submodule.span (ZMod 2) {w}) ≤ nonregularity U + 1 := by
  refine (lipschitz _ U).trans (Nat.add_le_add_left ?_ _)
  rw [codimSum_comm,codimSum_of_le le_sup_left]
  have dim : finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) ≤ 1 := by
    by_cases hw : w = 0
    · rw [hw,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot]
      exact Nat.zero_le _
    exact (finrank_span_singleton hw).le
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {w})
  omega

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Duality of complementary layers

Inside B, taking the section on B ∖ A after projection to B is dual
to projecting a section on B. Retain the original labels when reading
the latter space as a layer of the complementary flag.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary Replication

variable {ι : Type} {A B : Set ι}

private theorem project_section_eq {K : Type} [Field K] (V : Submodule K (ι → K)) :
    project (sectionSpace V B) {i : B | i.val ∉ A} =
      copies (grade V Bᶜ Aᶜ)
        (fun i : ↥{j : B | j.val ∉ A} ↦ ⟨i.val.val,i.property,fun h ↦ h i.val.property⟩) := by
  ext y
  constructor
  · intro hy
    obtain ⟨v,hv,rfl⟩ := mem_project.mp hy
    obtain ⟨x,hx,hB,rfl⟩ := mem_sectionSpace.mp hv
    exact mem_copies.mpr ⟨restrictCoords K (Aᶜ \ Bᶜ) x,
      mem_grade.mpr ⟨x,hx,fun i hi ↦ congrFun hB ⟨i,hi⟩,fun _ ↦ rfl⟩,rfl⟩
  intro hy
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hy
  obtain ⟨x,hx,hB,he⟩ := mem_grade.mp hv
  refine mem_project.mpr ⟨_,mem_sectionSpace.mpr
    ⟨x,hx,funext fun i ↦ hB _ i.property,rfl⟩,?_⟩
  exact funext fun i ↦ he ⟨i.val.val,i.property,fun h ↦ h i.val.property⟩

theorem regular_grade_of_dual [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    (hAB : A ⊆ B) (h : Regular (grade (dual U) Bᶜ Aᶜ)) :
    Regular (grade U A B) := by
  classical
  rw [grade_eq_section_project U hAB]
  apply Replication.regular
  rw [← regular_dual_iff, dual_sectionSpace, dual_project, project_section_eq]
  exact Replication.regular _ h

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Complementing and reversing a maximizing flag -/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary Finset

variable {ι : Type} [Fintype ι]

/-- The layer at position i moves to position k − (i + 1). This remains
injective on layer positions even if some consecutive sets coincide. -/
theorem nonregularity_le_dual (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    nonregularity U ≤ nonregularity (dual U) := by
  classical
  obtain ⟨k,F,hk,hm,h₀,h₁,eq⟩ := nonregularity_mem U
  let G := fun i : ℕ ↦ (F (k - i))ᶜ
  have mono : Monotone G := fun _ _ h ↦ Set.compl_subset_compl.mpr (hm (Nat.sub_le_sub_left h k))
  rw [← eq]
  refine le_trans ?_ (bad_le (dual U) (F := G) hk mono (by simp [G,h₁]) (by simp [G,h₀]))
  refine card_le_card_of_injOn (fun i ↦ k - (i + 1)) ?_ ?_
  · intro i hi
    obtain ⟨lt,hn⟩ := mem_filter.mp hi
    have := mem_range.mp lt
    refine mem_filter.mpr ⟨mem_range.mpr (show k - (i + 1) < k by omega),?_⟩
    dsimp only [G]
    rw [show k - (k - (i + 1)) = i + 1 by omega,
      show k - (k - (i + 1) + 1) = i by omega]
    exact fun reg ↦ hn (regular_grade_of_dual (hm (Nat.le_succ i)) reg)
  intro i hi j hj hij
  change k - (i + 1) = k - (j + 1) at hij
  have := mem_range.mp (mem_filter.mp hi).1
  have := mem_range.mp (mem_filter.mp hj).1
  omega

theorem dual_eq :
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
      nonregularity (Binary.dual U) = nonregularity U := by
  intro ι _ U
  exact le_antisymm (by simpa using nonregularity_le_dual (dual U)) (nonregularity_le_dual U)

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Restoring a uniform bound from internally four-connected minors

Induct on the maximum number of nonregular layers. At the successor
step the induction hypothesis controls lower counts in every minor.
This supplies the orientation threshold for both restoration steps,
first on three-connected minors and then on the original space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary

theorem InternalTest.minor {ι κ : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {V : Submodule (ZMod 2) (κ → ZMod 2)} {a : ℕ}
    (test : InternalTest U a) (h : Minor U V) : InternalTest V a := by
  intro η _ W minor
  exact test W (h.trans minor)

private def bound (a L b : ℕ) := max (max (2 * a + L) (2 * L)) b

private theorem via_tangle {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {a L b : ℕ} (low : LowerCount U a)
    (restore : Tangle U L (Small U) → regularDistance U ≤ b) :
    regularDistance U ≤ bound a L b := by
  rcases le_or_gt (regularDistance U) (max (2 * a + L) (2 * L)) with le | gt
  · exact le.trans (le_max_left _ _)
  exact (restore (orientation U a L low gt)).trans (le_max_right _ _)

theorem restoration :
    open Finset Matrix Module in
    open scoped Classical in
    RestoreOne → RestoreTwo → InternalBound := by
  intro one two k a
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    intro ι _ U count _
    exact ((vanishing U).mp (Nat.eq_zero_of_le_zero count)).zero.le
  | succ k ih =>
    obtain ⟨A,previous⟩ := ih
    have lower {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
        (count : nonregularity U ≤ k + 1) (test : InternalTest U a) : LowerCount U A := by
      intro κ _ V minor lt
      exact previous V (by omega) (test.minor minor)
    obtain ⟨L₂,b₂,_,restore₂⟩ := two (k+1) a
    obtain ⟨L₁,b₁,_,restore₁⟩ := one (k+1) (bound A L₂ b₂)
    refine ⟨bound A L₁ b₁,?_⟩
    intro ι _ U count test
    have three : ThreeTest U (bound A L₂ b₂) := by
      intro κ _ V minor connected
      have cv := (monotonicity U V minor).trans count
      have tv : InternalTest V a := test.minor minor
      exact via_tangle (lower V cv tv) fun t ↦
        restore₂ V (Small V) cv connected tv t (fun _ _ h ↦ h)
    exact via_tangle (lower U count test) fun t ↦
      restore₁ U (Small U) count three t (fun _ _ h ↦ h)

end GroupOptimization.DeltaModularIP.Shared.Flag

/-! # Closure under cuts within the tangle budget

Two small shores cannot cover because the third shore may repeat one
of them. A subset or a union must then be small whenever the alternative
orientation would yield a forbidden cover.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Binary

namespace Tangle

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {L : ℕ}
    {P : Set ι → Prop} (h : Tangle U L P) {X Y : Set ι}

include h

theorem not_compl (hx : cutOrder U X ≤ L) (px : P X) : ¬ P Xᶜ :=
  (h.orient X hx).mp px

theorem no_cover (hx : cutOrder U X ≤ L) (hy : cutOrder U Y ≤ L)
    (px : P X) (py : P Y) : X ∪ Y ≠ Set.univ := by
  intro cover
  exact h.avoid X Y Y hx hy hy px py py (by rw [cover,Set.univ_union])

theorem subset (hx : cutOrder U X ≤ L) (px : P X) (sub : Y ⊆ X)
    (hy : cutOrder U Y ≤ L) : P Y := by
  refine (h.orient Y hy).mpr fun py ↦ h.no_cover hx (by simpa using hy) px py ?_
  exact Set.eq_univ_of_forall fun i ↦ by
    by_cases hi : i ∈ Y
    · exact Or.inl (sub hi)
    exact Or.inr hi

theorem union (hx : cutOrder U X ≤ L) (hy : cutOrder U Y ≤ L)
    (px : P X) (py : P Y) (bound : cutOrder U (X ∪ Y) ≤ L) : P (X ∪ Y) := by
  refine (h.orient _ bound).mpr fun pn ↦ ?_
  exact h.avoid X Y (X ∪ Y)ᶜ hx hy (by rw [cutOrder_compl]; exact bound)
    px py pn (Set.union_compl_self _)

variable [Fintype ι]

theorem not_univ : ¬ P Set.univ :=
  fun p ↦ h.no_cover (by simp) (by simp) p p (by simp)

theorem empty : P ∅ :=
  (h.orient ∅ (by simp)).mpr (by simpa using h.not_univ)

end Tangle

end GroupOptimization.DeltaModularIP.Shared.Flag
