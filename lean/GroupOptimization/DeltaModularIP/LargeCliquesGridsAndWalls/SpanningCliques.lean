import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.LayerNumberLipschitz
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.SpanningCliquesHelpers
import GroupOptimization.DeltaModularIP.Shared.Terminal.Block

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Matrix Shared.Clique

variable {E M J : Type} [Fintype M] [Fintype E] [Fintype J]

private theorem spanningCliques_aux_regular (A : Matrix M E 𝔽₂)
    (h : ∀ e, (support (A.col e)).ncard ≤ 2) : Regular (spanningCliques_aux_rows A) := by
  have ker : Binary.dual (spanningCliques_aux_rows A) = LinearMap.ker A.mulVecLin := by
    ext x
    rw [Binary.mem_dual, LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro hx
      unfold spanningCliques_aux_rows at hx
      rw [range_vecMulLinear] at hx
      exact funext fun i ↦ hx _ (Submodule.subset_span ⟨i, rfl⟩)
    rintro eq _ ⟨u, rfl⟩
    rw [vecMulLinear_apply, ← dotProduct_mulVec, eq, dotProduct_zero]
  rw [regular_iff, ← Binary.dual_dual (spanningCliques_aux_rows A), ker]
  apply Binary.Regular.dual
  apply Pair.graphicKernel
  intro i
  rw [Nat.card_coe_set_eq, mulVecLin_apply, mulVec_single_one]
  exact h i

private theorem spanningCliques_aux_sum {n : ℕ} (x : Fin n → M → 𝔽₂)
    (h : ∀ a : Fin n → 𝔽₂, a ≠ 0 →
      3 * n * n < (support (∑ i, a i • x i)).ncard)
    (D : Finset M) (small : D.card ≤ 3 * n * n) (j : Fin n) :
    ∃ B : Finset M, Disjoint B D ∧ B.card ≤ n ∧
      ∀ i, ∑ u ∈ B, x i u = if i = j then 1 else 0 := by
  let row (u : M) (i : Fin n) := x i u
  let S := row '' {u | u ∉ D}
  have full : Submodule.span 𝔽₂ S = ⊤ := by
    have zero : Binary.dual (Submodule.span 𝔽₂ S) = ⊥ := by
      apply eq_bot_iff.mpr
      intro a ha
      change a = 0
      by_contra ne
      apply (h a ne).not_ge
      refine (Set.ncard_le_ncard (t := (D : Set M)) ?_).trans (by simpa using small)
      intro u hu
      by_contra out
      have dot := Binary.mem_dual.mp ha (row u) (Submodule.subset_span ⟨u, out, rfl⟩)
      rw [dotProduct_comm] at dot
      apply hu
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, row] using dot
    rw [← Binary.dual_dual (Submodule.span 𝔽₂ S), zero]
    exact eq_top_iff.mpr fun a _ ↦ Binary.mem_dual.mpr (by
      intro y hy
      rw [show y = 0 from hy, zero_dotProduct])
  have mem : (Pi.single j 1 : Fin n → 𝔽₂) ∈ Submodule.span 𝔽₂ S := full ▸ Submodule.mem_top
  obtain ⟨c, size, sub, eq⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp mem
  rw [full, finrank_top, finrank_pi, Fintype.card_fin] at size
  have each (v : ↥c.support) : ∃ u, u ∉ D ∧ row u = v.val := sub v.property
  choose f out val using each
  have inj : Injective f := fun a b he ↦ Subtype.ext
    ((val a).symm.trans ((congrArg row he).trans (val b)))
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact out v
  · simpa only [Finset.card_image_of_injective _ inj, Finset.card_univ,
      Fintype.card_coe] using size
  intro i
  rw [Finset.sum_image inj.injOn]
  have ee : ∑ v : ↥c.support, row (f v) = Pi.single j 1 := by
    rw [← eq, Finsupp.sum, ← Finset.sum_attach c.support, Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro v _
    have one := (by decide : ∀ a : 𝔽₂, a ≠ 0 → a = 1) _
      (Finsupp.mem_support_iff.mp v.property)
    rw [val, one, one_smul]
  simpa only [Finset.sum_apply, row, Pi.single_apply] using congrFun ee i

private theorem spanningCliques_aux_blocks {n : ℕ} (x : Fin n → M → 𝔽₂)
    (h : ∀ a : Fin n → 𝔽₂, a ≠ 0 →
      3 * n * n < (support (∑ i, a i • x i)).ncard) :
    ∃ B : Fin n × Fin 3 → Finset M, Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ j i, ∑ u ∈ B j, x i u = if i = j.1 then 1 else 0 := by
  have partials (s : Finset (Fin n × Fin 3)) :
      ∃ B : Fin n × Fin 3 → Finset M, (s : Set _).PairwiseDisjoint B ∧
        ∀ j ∈ s, (B j).card ≤ n ∧ ∀ i, ∑ u ∈ B j, x i u = if i = j.1 then 1 else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ ∅, by simp, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨B, dis, info⟩ := ih
      have small : (s.biUnion B).card ≤ 3 * n * n := by
        apply (Finset.card_biUnion_le_card_mul _ _ _ (fun i hi ↦ (info i hi).1)).trans
        apply Nat.mul_le_mul_right
        simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n 3] using
          (Finset.card_le_univ s)
      obtain ⟨D, hd, hsize, eq⟩ := spanningCliques_aux_sum x h _ small j.1
      have sep (i) (hi : i ∈ s) : Disjoint D (B i) :=
        hd.mono_right (Finset.subset_biUnion_of_mem B hi)
      let C := Function.update B j D
      have keep (i) (hi : i ∈ s) : C i = B i :=
        Function.update_of_ne (show i ≠ j from fun e ↦ hj (e ▸ hi)) _ _
      refine ⟨C, ?_, ?_⟩
      · intro a ha' b hb' ne
        change Disjoint (C a) (C b)
        rcases Finset.mem_insert.mp ha' with rfl | ha <;>
          rcases Finset.mem_insert.mp hb' with rfl | hb
        · exact (ne rfl).elim
        · rw [keep _ hb, show C a = D from update_self ..]
          exact sep _ hb
        · rw [keep _ ha, show C b = D from update_self ..]
          exact (sep _ ha).symm
        · rw [keep _ ha, keep _ hb]
          exact dis ha hb ne
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [show C i = D from update_self ..]
          exact ⟨hsize, eq⟩
        · rw [keep _ hi]
          exact info i hi
  obtain ⟨B, apart, info⟩ := partials Finset.univ
  exact ⟨B, fun i j h ↦ apart (Finset.mem_univ i) (Finset.mem_univ j) h,
    fun j ↦ (info j (Finset.mem_univ j)).2⟩

omit [Fintype E] in
/-- Contract within disjoint blocks of vertices and merge the unused
vertices with the root. The zero columns of the resulting display
include all the edges needed for these identifications. -/
private theorem spanningCliques_aux_contract [DecidableEq J] (A : Matrix M E 𝔽₂) (full : Complete A)
    (B : J → Finset M) (apart : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (active : ∀ i, (B i).Nonempty) (D : Matrix J E 𝔽₂)
    (sums : ∀ e j, D.col e j = ∑ u ∈ B j, A.col e u) :
    Complete D ∧ ∀ y : E → 𝔽₂, y ∈ spanningCliques_aux_rows D ↔
      y ∈ spanningCliques_aux_rows A ∧ ∀ e, D.col e = 0 → y e = 0 := by
  choose rep hr using active
  have unit {e : E} {u : M} (hu : A.col e = Pi.single u 1) (j : J) :
      D.col e j = if u ∈ B j then 1 else 0 := by
    rw [sums, hu]
    simp [Pi.single_apply]
  have pairEq {e : E} {u v : M} (hu : A.col e = Pi.single u 1 + Pi.single v 1) (j : J) :
      D.col e j = (if u ∈ B j then 1 else 0) + (if v ∈ B j then 1 else 0) := by
    rw [sums, hu]
    simp [Pi.single_apply, Finset.sum_add_distrib]
  have index {u : M} {i : J} (hu : u ∈ B i) (j : J) : u ∈ B j ↔ j = i :=
    ⟨fun hj ↦ by_contra fun ne ↦ Finset.disjoint_left.mp (apart ne) hj hu, fun h ↦ h.symm ▸ hu⟩
  constructor
  · constructor
    · intro i
      obtain ⟨e, he⟩ := full.units (rep i)
      exact ⟨e, funext fun j ↦ by simp only [unit he, index (hr i), Pi.single_apply]⟩
    intro i j ne
    have diff : rep i ≠ rep j := fun eq ↦ ne (index (hr j) i |>.mp (eq ▸ hr i))
    obtain ⟨e, he⟩ := full.pairs _ _ diff
    exact ⟨e, funext fun l ↦ by
      simp only [pairEq he, index (hr i), index (hr j), Pi.add_apply, Pi.single_apply, Pi.single_apply]⟩
  let lift (v : J → 𝔽₂) (u : M) := ∑ j, if u ∈ B j then v j else 0
  have dot (v : J → 𝔽₂) (e : E) : lift v ⬝ᵥ A.col e = v ⬝ᵥ D.col e := by
    simp only [dotProduct, lift, Finset.sum_mul, sums, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  intro y
  rw [spanningCliques_aux_shows D, spanningCliques_aux_shows A]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨⟨lift v, fun e ↦ (hv e).trans (dot v e).symm⟩, fun e h ↦ by
      rw [hv, h, dotProduct_zero]⟩
  rintro ⟨⟨a, ha⟩, zero⟩
  let v := a ∘ rep
  have eq : a = lift v := by
    funext u
    by_cases h : ∃ i, u ∈ B i
    · obtain ⟨i, hi⟩ := h
      have same : a u = a (rep i) := by
        by_cases he : u = rep i
        · rw [he]
        obtain ⟨e, edge⟩ := full.pairs _ _ he
        have hz := zero e (funext fun j ↦ by
          simp only [pairEq edge, index hi, index (hr i), CharTwo.add_self_eq_zero, Pi.zero_apply])
        rw [ha, edge, dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one] at hz
        exact (by decide : ∀ x y : 𝔽₂, x + y = 0 → x = y) _ _ hz
      simpa [lift, index hi, v] using same
    · push Not at h
      obtain ⟨e, he⟩ := full.units u
      have hz := zero e (funext fun j ↦ by rw [unit he, ite_eq_right (h j)]; rfl)
      rw [ha, he, dotProduct_single, mul_one] at hz
      simp [lift, h, hz]
  exact ⟨v, fun e ↦ by rw [ha, eq, dot]⟩

/-- Three disjoint parity readings per column give a chain of Fano
restrictions. Contracted edges belong to the bottom of every interval. -/
private theorem spanningCliques_aux_many (A : Matrix M E 𝔽₂) (full : Complete A)
    {n : ℕ} (e : Fin n → E)
    (h : ∀ a : Fin n → 𝔽₂, a ≠ 0 →
      3 * n * n < (support (∑ i, a i • A.col (e i))).ncard) :
    n ≤ layers (spanningCliques_aux_rows A) := by
  obtain ⟨B, apart, eq⟩ := spanningCliques_aux_blocks (fun i ↦ A.col (e i)) h
  let D : Matrix (Fin n × Fin 3) E 𝔽₂ := Matrix.of fun j a ↦ ∑ u ∈ B j, A.col a u
  have active (j) : (B j).Nonempty := by
    by_contra bad
    have := eq j j.1
    simp [Finset.not_nonempty_iff_eq_empty.mp bad] at this
  obtain ⟨hd, pin⟩ := spanningCliques_aux_contract A full B apart active D (fun _ _ ↦ rfl)
  let S (i : ℕ) := {j : Fin n × Fin 3 | j.1.val < i}
  let F (i) := labelsOn D (S i)
  have sm : Monotone S := fun _ _ h _ h' ↦ lt_of_lt_of_le h' h
  have mono : Monotone F := fun _ _ h _ he ↦ Set.Subset.trans he (sm h)
  rw [layers_eq]
  apply Shared.Flag.chain_le _ F n mono
  intro i hi
  have same : Flag.grade (spanningCliques_aux_rows A) (F i) (F (i+1)) =
      Flag.grade (spanningCliques_aux_rows D) (F i) (F (i+1)) := by
    ext y
    rw [Flag.mem_grade, Flag.mem_grade]
    constructor
    · rintro ⟨x, hx, hz, hxy⟩
      refine ⟨x, (pin x).mpr ⟨hx, fun a ha ↦ hz a ?_⟩, hz, hxy⟩
      change support (D.col a) ⊆ _
      simp [ha]
    rintro ⟨x, hx, hz, hxy⟩
    exact ⟨x, ((pin x).mp hx).1, hz, hxy⟩
  rw [same]
  let a : Fin n := ⟨i, hi⟩
  have supp : support (D.col (e a)) = {j | j.1 = a} := by
    ext j
    change (∑ u ∈ B j, A.col (e a) u) ≠ 0 ↔ j.1 = a
    rw [eq]
    simp [eq_comm]
  have fresh : 3 ≤ (support (D.col (e a)) \ S i).ncard := by
    have sub : Set.range (fun v : Fin 3 ↦ (a, v)) ⊆ support (D.col (e a)) \ S i := by
      rw [supp]
      rintro _ ⟨v, rfl⟩
      exact ⟨rfl, lt_irrefl i⟩
    have := Set.ncard_le_ncard sub
    rwa [Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_fin] at this
  have step : S i ∪ support (D.col (e a)) = S (i+1) := by
    rw [supp]
    ext j
    change j.1.val < i ∨ j.1 = a ↔ j.1.val < i+1
    rw [Fin.ext_iff]
    dsimp only [a]
    omega
  have bad := fanoGrade _ D (spanningCliques_aux_shows D) hd (S i) (e a) fresh
  rw [step] at bad
  exact bad

/-- Select columns greedily until every remaining support is small
modulo their span. No nonzero combination of the selected columns
has small support, so they admit simultaneous parity readings. -/
private theorem spanningCliques_aux_approx (A : Matrix M E 𝔽₂) (full : Complete A)
    (k : ℕ) (hk : layers (spanningCliques_aux_rows A) ≤ k) :
    ∃ W : BinarySpace M, finrank 𝔽₂ W ≤ k ∧ ∀ e, ∃ u ∈ W,
      (support (A.col e + u)).ncard ≤ 3 * (k+1) * (k+1) := by
  by_contra! fail
  let h := 3 * (k+1) * (k+1)
  have build (n : ℕ) (hn : n ≤ k+1) :
      ∃ e : Fin n → E, ∀ a : Fin n → 𝔽₂, a ≠ 0 →
        h < (support (∑ i, a i • A.col (e i))).ncard := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun a ha ↦ (ha (funext fun i ↦ Fin.elim0 i)).elim⟩
    | succ n ih =>
      obtain ⟨e, heavy⟩ := ih (by omega)
      let W := Submodule.span 𝔽₂ (Set.range (fun i ↦ A.col (e i)))
      have size : finrank 𝔽₂ W ≤ k := by
        apply (finrank_range_le_card (R := 𝔽₂) (fun i ↦ A.col (e i))).trans
        rw [Fintype.card_fin]
        omega
      obtain ⟨x, hx⟩ := fail W size
      refine ⟨Fin.cons x e, ?_⟩
      intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rcases (by decide : ∀ v : 𝔽₂, v = 0 ∨ v = 1) (a 0) with hz | ho
      · rw [hz, zero_smul, zero_add]
        apply heavy (fun i ↦ a i.succ)
        intro he
        apply ha
        funext i
        refine Fin.cases hz (fun j ↦ ?_) i
        exact congrFun he j
      · rw [ho, one_smul]
        exact hx _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨e, he⟩ := build (k+1) le_rfl
  exact (Nat.not_succ_le_self k) ((spanningCliques_aux_many A full e he).trans hk)

private def spanningCliques_aux_bound (k : ℕ) : ℕ :=
  if k ≤ 1 then 5 * k else k + (3*k) * (3 * (k+1) * (k+1))

private theorem spanningCliques_aux_small (A : Matrix M E 𝔽₂) (full : Complete A)
    (k : ℕ) (hk : layers (spanningCliques_aux_rows A) ≤ k) (low : k ≤ 1) :
    ∃ (W : BinarySpace M) (T : Set M), finrank 𝔽₂ W + T.ncard ≤ spanningCliques_aux_bound k ∧
      ∀ e, ∃ u ∈ W, (support (A.col e + u) \ T).ncard ≤ 2 := by
  let F := {e | 3 ≤ (support (A.col e)).ncard}
  have start (a : E) (ha : a ∈ F) :=
    fanoGrade _ A (spanningCliques_aux_shows A) full ∅ a
      (by rw [Set.sdiff_empty]; exact ha)
  have sub {X Y : Set M} (h : X ⊆ Y) : labelsOn A X ⊆ labelsOn A Y :=
    fun _ he ↦ Set.Subset.trans he h
  rcases Set.eq_empty_or_nonempty F with empty | ⟨a, ha⟩
  · refine ⟨⊥, ∅, by simp, fun e ↦ ⟨0, Submodule.zero_mem _, ?_⟩⟩
    have : e ∉ F := by simp [empty]
    simp only [F, Set.mem_ofPred_eq] at this
    rw [add_zero, Set.sdiff_empty]
    omega
  have nz : k = 1 := by
    have bad := start a ha
    have pos := Shared.Flag.chain_le (spanningCliques_aux_rows A)
      (fun i ↦ if i = 0 then labelsOn A ∅ else labelsOn A (∅ ∪ support (A.col a))) 1
      (by
        intro i j hij
        dsimp only
        split_ifs <;> first | exact Set.Subset.rfl | exact sub (Set.empty_subset _) | omega)
      (by
        intro i hi
        have : i = 0 := by omega
        subst i
        exact bad)
    rw [layers_eq] at hk
    omega
  have diff (x y : E) (hx : x ∈ F) : (support (A.col y) \ support (A.col x)).ncard ≤ 2 := by
    by_contra! big
    have h₁ := start x hx
    rw [Set.empty_union] at h₁
    have h₂ := fanoGrade _ A (spanningCliques_aux_shows A) full _ y big
    let L (i : ℕ) := if i = 0 then (∅ : Set M) else if i = 1 then support (A.col x)
      else support (A.col x) ∪ support (A.col y)
    have mono : Monotone L := by
      intro i j hij
      unfold L
      split_ifs <;> first | exact Set.Subset.rfl | exact Set.empty_subset _ |
        exact Set.subset_union_left | omega
    have count := Shared.Flag.chain_le (spanningCliques_aux_rows A)
      (fun i ↦ labelsOn A (L i)) 2 (fun _ _ h ↦ sub (mono h)) (by
        intro i hi
        interval_cases i
        · exact h₁
        · exact h₂)
    rw [layers_eq] at hk
    omega
  have binary (x y : M → 𝔽₂) :
      support (x + y) = (support x \ support y) ∪ (support y \ support x) := by
    ext i
    exact (by decide : ∀ a b : 𝔽₂, a + b ≠ 0 ↔ (a ≠ 0 ∧ ¬ b ≠ 0) ∨ (b ≠ 0 ∧ ¬ a ≠ 0))
      (x i) (y i)
  have four (x y) (hx : x ∈ F) (hy : y ∈ F) : (support (A.col x + A.col y)).ncard ≤ 4 := by
    rw [binary]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (diff y x hy) (diff x y hx))
  let T (e : E) := support (A.col e + A.col a)
  obtain ⟨b, hb, best⟩ := F.toFinset.exists_max_image (fun e ↦ (T e).ncard)
    ⟨a, Set.mem_toFinset.mpr ha⟩
  have hb' := Set.mem_toFinset.mp hb
  refine ⟨Submodule.span 𝔽₂ {A.col a}, T b, ?_, ?_⟩
  · have rank := finrank_span_le_ncard (R := 𝔽₂) {A.col a} (Set.finite_singleton _)
    rw [Set.ncard_singleton] at rank
    rw [nz, spanningCliques_aux_bound]
    exact (Nat.add_le_add rank (four b a hb' ha)).trans (by decide)
  intro e
  by_cases he : e ∈ F
  · refine ⟨A.col a, Submodule.mem_span_singleton_self _, ?_⟩
    change (T e \ T b).ncard ≤ 2
    have le : (T e).ncard ≤ (T b).ncard := best e (Set.mem_toFinset.mpr he)
    have size := four e b he hb'
    have eq : A.col e + A.col b = A.col e + A.col a + (A.col b + A.col a) := by
      funext i
      simp only [Pi.add_apply, add_add_add_comm (A.col e i) (A.col a i) (A.col b i),
        CharTwo.add_self_eq_zero, add_zero]
    rw [eq, binary] at size
    have dis : Disjoint (T e \ T b) (T b \ T e) :=
      Set.disjoint_left.mpr fun _ x y ↦ x.2 y.1
    have bound : (T e \ T b).ncard + (T b \ T e).ncard ≤ 4 :=
      (Set.ncard_union_eq dis).symm.trans_le size
    have h₁ := Set.ncard_inter_add_ncard_sdiff_eq_ncard (T e) (T b)
    have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard (T b) (T e)
    rw [Set.inter_comm] at h₂
    omega
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [add_zero]
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans (Nat.le_of_not_lt he)

private theorem spanningCliques_aux_remainders (A : Matrix M E 𝔽₂) (full : Complete A)
    (k : ℕ) (hk : layers (spanningCliques_aux_rows A) ≤ k) :
    ∃ (W : BinarySpace M) (T : Set M), finrank 𝔽₂ W + T.ncard ≤ spanningCliques_aux_bound k ∧
      ∀ e, ∃ u ∈ W, (support (A.col e + u) \ T).ncard ≤ 2 := by
  by_cases low : k ≤ 1
  · exact spanningCliques_aux_small A full k hk low
  let h := 3 * (k+1) * (k+1)
  obtain ⟨W, dim, cover⟩ := spanningCliques_aux_approx A full k hk
  have step (e : E) : ∃ u ∈ W, (support (A.col e + u)).ncard ≤ h ∧
      ((support (A.col e)).ncard ≤ 2 → u = 0) := by
    by_cases light : (support (A.col e)).ncard ≤ 2
    · have bound : 2 ≤ h := by
        unfold h
        nlinarith
      exact ⟨0, Submodule.zero_mem _, by rw [add_zero]; exact light.trans bound, fun _ ↦ rfl⟩
    obtain ⟨u, hu, le⟩ := cover e
    exact ⟨u, hu, le, fun h ↦ (light h).elim⟩
  choose u hu weight keep using step
  let B : Matrix M E 𝔽₂ := Matrix.of fun i e ↦ (A.col e + u e) i
  have col (e) : B.col e = A.col e + u e := rfl
  have complete : Complete B := by
    constructor
    · intro i
      obtain ⟨e, he⟩ := full.units i
      have light : (support (A.col e)).ncard ≤ 2 := by
        have sub : support (A.col e) ⊆ ({i} : Set M) := by
          intro j hj
          by_contra ne
          exact hj (by rw [he, Pi.single_eq_of_ne (show j ≠ i from ne)])
        exact (Set.ncard_le_ncard sub).trans (by simp)
      exact ⟨e, by rw [col, keep e light, add_zero, he]⟩
    intro i j ne
    obtain ⟨e, he⟩ := full.pairs i j ne
    have light : (support (A.col e)).ncard ≤ 2 := by
      rw [he]
      exact (congrArg Set.ncard (Relations.support_pair ne)).trans_le (Set.ncard_pair ne).le
    exact ⟨e, by rw [col, keep e light, add_zero, he]⟩
  have close := spanningCliques_aux_distance A B W (fun e ↦ by
    rw [col, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact W.neg_mem (hu e))
  have layersB : layers (spanningCliques_aux_rows B) ≤ 3*k := by
    obtain ⟨h₁, h₂⟩ := layerNumberLipschitz (spanningCliques_aux_rows A) (spanningCliques_aux_rows B)
    omega
  obtain ⟨T, len, rem⟩ := greedy _ B (3*k) h (spanningCliques_aux_shows B) complete layersB weight
  exact ⟨W, T, by rw [spanningCliques_aux_bound, ite_eq_right low]; exact Nat.add_le_add dim len,
    fun e ↦ ⟨u e, hu e, rem e⟩⟩

private theorem spanningCliques_aux_correct (A : Matrix M E 𝔽₂) (full : Complete A)
    (k : ℕ) (hk : layers (spanningCliques_aux_rows A) ≤ k) :
    ∃ (Y : BinarySpace M) (B : Matrix M E 𝔽₂), finrank 𝔽₂ Y ≤ spanningCliques_aux_bound k ∧
      (∀ e, A.col e - B.col e ∈ Y) ∧ ∀ e, (support (B.col e)).ncard ≤ 2 := by
  obtain ⟨W, T, size, cover⟩ := spanningCliques_aux_remainders A full k hk
  choose u hu small using cover
  let B : Matrix M E 𝔽₂ := Matrix.of fun i e ↦ Tᶜ.indicator (A.col e + u e) i
  have col (e) : B.col e = Tᶜ.indicator (A.col e + u e) := rfl
  have dim : finrank 𝔽₂ (Terminal.only T) ≤ T.ncard := by
    rw [Terminal.only_span]
    exact (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
  refine ⟨W ⊔ Terminal.only T, B, ?_, ?_, ?_⟩
  · exact ((Nat.le_add_right _ _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq W (Terminal.only T))).trans
        ((Nat.add_le_add_left dim _).trans size)
  · intro e
    refine Submodule.mem_sup.mpr ⟨-u e, W.neg_mem (hu e), A.col e + u e - B.col e,
      Terminal.mem_only.mpr ?_, by abel⟩
    intro i hi
    by_contra out
    exact hi (by rw [col, Pi.sub_apply, Set.indicator_of_mem (Set.mem_compl out), sub_self])
  · intro e
    apply le_trans _ (small e)
    refine Set.ncard_le_ncard ?_
    rw [col, Set.support_indicator]
    intro i hi
    exact ⟨hi.2, hi.1⟩

private theorem spanningCliques_aux_merge {Θ : Type} (i j o : Θ) :
    Cliques.pair i o + Cliques.pair j o = Cliques.pair i j := by
  unfold Cliques.pair
  rw [add_add_add_comm]
  have h : (Pi.single o (1 : 𝔽₂) : Θ → 𝔽₂) + Pi.single o 1 = 0 := Relations.self_pair o
  rw [h, add_zero]

private theorem spanningCliques_aux_lift {Θ : Type} (o : Θ) (g : M → Θ) (x : M → 𝔽₂)
    (h : (support x).ncard ≤ 2) :
    ZeroOrPair (Terminal.combination (fun i ↦ Cliques.pair (g i) o) x) := by
  interval_cases n : (support x).ncard
  · have hx : x = 0 := Relations.bits_equal (by
      rw [(Set.ncard_eq_zero (Set.toFinite _)).mp n, support_zero])
    exact .inl (by rw [hx, map_zero])
  · obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp n
    have hx : x = Pi.single i 1 := Relations.bits_equal (by
      rw [hi]
      ext j
      by_cases eq : j = i
      · subst j
        simp
      · simp [eq])
    exact .inr ⟨g i, o, by rw [hx, Terminal.combination_single]⟩
  · obtain ⟨i, j, ne, eq⟩ := Set.ncard_eq_two.mp n
    have hx : x = Pi.single i 1 + Pi.single j 1 :=
      Relations.bits_equal (eq.trans (Relations.support_pair ne).symm)
    exact .inr ⟨g i, g j, by rw [hx, map_add, Terminal.combination_single,
      Terminal.combination_single, spanningCliques_aux_merge]⟩

omit [Fintype E] in
private theorem spanningCliques_aux_read {Θ : Type} (S : E → Θ → 𝔽₂)
    (V : BinarySpace E) (rep : Represents S V) (A : Matrix M E 𝔽₂)
    (r : (Θ → 𝔽₂) →ₗ[𝔽₂] (M → 𝔽₂)) (a : M → Θ → 𝔽₂)
    (col : ∀ e, A.col e = r (S e))
    (undo : ∀ e, Terminal.combination a (A.col e) = S e) :
    V = spanningCliques_aux_rows A := by
  ext y
  rw [rep, spanningCliques_aux_shows A]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun i ↦ α (a i), fun e ↦ ?_⟩
    rw [hα, ← undo e, dotProduct_comm]
    simp only [Terminal.combination, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, map_sum, map_smul, smul_eq_mul, dotProduct]
  rintro ⟨u, hu⟩
  exact ⟨(dotProductBilin 𝔽₂ 𝔽₂ u).comp r, fun e ↦ by rw [hu, col]; rfl⟩

end

/-- Theorem 7.4 (Spanning cliques). A single subspace of bounded dimension
corrects every other column to zero or a pair, and the same bound controls
the distance to regularity. -/
theorem spanningCliques (k : ℕ) :
    let b := f k
    ∀ (E Θ : Type) [Fintype E] [Fintype Θ] (V : BinarySpace E)
      (Q : Set E) (S : E → Θ → 𝔽₂), layers V ≤ k → SpanningClique V Q S →
      (∃ Y : BinarySpace Θ, finrank 𝔽₂ Y ≤ b ∧
        ∀ e ∉ Q, ∃ u ∈ Y, ∃ p, ZeroOrPair p ∧ S e = u + p) ∧ dreg V ≤ b := by
  intro b E Θ instE instΘ V Q S hk data
  obtain ⟨rep, rank, even, bij⟩ := data
  have ne : Nonempty Θ := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card, ← rank]
    omega)
  let o := Classical.choice ne
  let M := {i : Θ // i ≠ o}
  let _ : DecidableEq M := Classical.typeDecidableEq _
  let r := read 𝔽₂ (Subtype.val : M → Θ)
  let l := Terminal.combination (fun i : M ↦ Cliques.pair i.val o)
  let A : Matrix M E 𝔽₂ := Matrix.of fun i e ↦ S e i.val
  have col (e : E) : A.col e = r (S e) := rfl
  have r0 : r (Pi.single o 1) = 0 := funext fun i ↦ Pi.single_eq_of_ne i.property _
  have ri (i : M) : r (Pi.single i.val 1) = Pi.single i 1 := by
    funext j
    change (Pi.single i.val 1 : Θ → 𝔽₂) j.val = _
    by_cases eq : j = i
    · subst j
      simp
    rw [Pi.single_eq_of_ne (Subtype.val_injective.ne eq), Pi.single_eq_of_ne eq]
  have single (v : Θ) : l (r (Pi.single v 1)) = Cliques.pair v o := by
    by_cases h : v = o
    · subst v
      rw [r0, map_zero]
      exact (Relations.self_pair o).symm
    change l (r (Pi.single (⟨v, h⟩ : M).val 1)) = _
    rw [ri]
    exact Terminal.combination_single _ _
  have span : Terminal.even Θ ≤ LinearMap.ker (l.comp r - LinearMap.id) := by
    apply Terminal.even_le_of_pairs
    intro i j
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply, LinearMap.id_apply]
    change l (r (Cliques.pair i j)) = Cliques.pair i j
    unfold Cliques.pair
    rw [map_add, map_add, single, single]
    exact spanningCliques_aux_merge _ _ _
  have undo (e : E) : l (A.col e) = S e := by
    have ev_eq : ev Θ = Terminal.even Θ := by
      ext z
      simp [ev, evenSpace, Terminal.even, Relations.parity, LinearMap.sum_apply]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (span (ev_eq.le (even e))))
  have edge (i j : Θ) (ne : i ≠ j) : ∃ e, S e = Cliques.pair i j := by
    have mem : (support (Cliques.pair i j)).ncard = 2 :=
      (congrArg Set.ncard (Relations.support_pair ne)).trans (Set.ncard_pair ne)
    obtain ⟨e, _, he⟩ := bij.surjOn (show Cliques.pair i j ∈ {x : Θ → 𝔽₂ | (support x).ncard = 2} from mem)
    exact ⟨e, he⟩
  have complete : Clique.Complete A := by
    constructor
    · intro i
      obtain ⟨e, he⟩ := edge i.val o i.property
      exact ⟨e, by rw [col, he, Cliques.pair, map_add, ri, r0, add_zero]⟩
    intro i j hij
    obtain ⟨e, he⟩ := edge i.val j.val (Subtype.val_injective.ne hij)
    exact ⟨e, by rw [col, he, Cliques.pair, map_add, ri, ri]⟩
  have rows := spanningCliques_aux_read S V rep A r (fun i ↦ Cliques.pair i.val o) col undo
  rw [rows] at hk ⊢
  obtain ⟨Y, B, size, diff, small⟩ := spanningCliques_aux_correct A complete k hk
  have dim : finrank 𝔽₂ Y ≤ b := size.trans_eq (by
    unfold b f spanningCliques_aux_bound
    split <;> ring)
  constructor
  · refine ⟨Y.map l, (Submodule.finrank_map_le _ _).trans dim, fun e _ ↦
      ⟨_, ⟨_, diff e, rfl⟩, l (B.col e), spanningCliques_aux_lift o Subtype.val _ (small e), ?_⟩⟩
    rw [← map_add, sub_add_cancel, undo]
  · have reg := (regular_iff _).mp (spanningCliques_aux_regular B small)
    rw [dreg_eq]
    exact (reg.bound _).trans ((spanningCliques_aux_distance A B Y diff).trans dim)

end GroupOptimization.DeltaModularIP
end
