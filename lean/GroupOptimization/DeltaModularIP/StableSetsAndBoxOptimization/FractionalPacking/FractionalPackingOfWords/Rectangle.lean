import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SidesOfSumTree
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

private theorem fractionalPackingOfWords_aux_circuit [AddCommGroup G]
    {T : Matrix (Fin m) (Fin n) ℤ} (tu : TU T)
    {γ : Fin n → G} {A : AddSubgroup G} {x : Fin n → ℤ}
    (hx : Word T x) (bad : IP.evaluate γ x ∉ A) :
    ∃ y, PositiveCircuit T y ∧ IP.evaluate γ y ∉ A ∧ y ≤ x := by
  obtain ⟨r,f,full,span⟩ := Shared.Cap.exists_presentation_submatrix T
  let U := T.submatrix f id
  have ht : TU U := tu.submatrix _ _
  have pos : Shared.Gain.PositiveWord U Finset.univ x :=
    ⟨fun i h ↦ (h (Finset.mem_univ _)).elim,hx.1,
      funext fun i ↦ congrFun hx.2.1 (f i),hx.2.2⟩
  obtain ⟨y,⟨⟨_,bits,ker,nz⟩,minimal⟩,le⟩ :=
    Shared.Gain.positive_subcircuit ht full pos
  have kerT : T *ᵥ y = 0 := Shared.Gain.int_combined_kernel_mono
    (span.ge.trans le_sup_left) ker ker
  by_cases mark : IP.evaluate γ y ∈ A
  · have ne : IP.evaluate γ (x-y) ∉ A := by
      have sub : IP.evaluate γ (x-y) = IP.evaluate γ x - IP.evaluate γ y := by
        simp [IP.evaluate,sub_smul,Finset.sum_sub_distrib]
      rw [sub]
      exact fun h ↦ bad (by simpa using A.add_mem h mark)
    have word : Word T (x-y) := by
      refine ⟨fun i ↦ ?_,by rw [mulVec_sub,hx.2.1,kerT,sub_self],?_⟩
      · rw [Pi.sub_apply]
        have hi : y i ≤ x i := le i
        rcases hx.1 i with a|a <;> rcases bits i with b|b <;> simp [a,b] at hi ⊢
      · intro eq
        exact ne (by rw [eq]; simp [IP.evaluate])
    have short : ∑ i, ((x-y) i).toNat < ∑ i, (x i).toNat := by
      apply Finset.sum_lt_sum
      · intro i _
        rw [Pi.sub_apply]
        have := bits i
        omega
      obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
      refine ⟨i,Finset.mem_univ _,?_⟩
      rw [Pi.sub_apply]
      change y i ≠ 0 at hi
      have hli : y i ≤ x i := le i
      have hy : y i = 1 := (bits i).resolve_left hi
      rw [hy] at hli ⊢
      omega
    obtain ⟨v,cv,bv,lv⟩ := fractionalPackingOfWords_aux_circuit tu word ne
    refine ⟨v,cv,bv,lv.trans ?_⟩
    intro i
    rw [Pi.sub_apply]
    exact sub_le_self _ (by rcases bits i with h|h <;> simp [h])
  exact ⟨y,⟨⟨bits,kerT,nz⟩,fun v p nv h ↦
    minimal v p nv (Shared.Gain.real_kernel_mono span.le h)⟩,mark,le⟩
termination_by ∑ i, (x i).toNat
decreasing_by exact short

open Positive.Local Finset in
private theorem fractionalPackingOfWords_aux_period [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (A : AddSubgroup G)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ wordLabels T γ → H ≤ A) :
    let P := periods (wordLabels T γ).toFinset
    let f := QuotientAddGroup.mk' P
    let τ := f ∘ γ
    (∀ z ∈ periods (wordLabels T τ).toFinset, z = 0) ∧
    (∀ H : AddSubgroup (G ⧸ P), (H : Set _) ⊆ wordLabels T τ → H ≤ A.map f) ∧
    (∀ x, IP.evaluate γ x ∉ A → IP.evaluate τ x ∉ A.map f) ∧
    wordLabels T τ = f '' wordLabels T γ := by
  intro P f τ
  have ev (x) : IP.evaluate τ x = f (IP.evaluate γ x) := by
    simp [τ,IP.evaluate,map_sum,map_zsmul]
  have image : wordLabels T τ = f '' wordLabels T γ := by
    unfold wordLabels
    rw [Set.image_insert_eq,Set.image_image,map_zero]
    simp only [funext ev]
  have lift (x : G) : f x ∈ wordLabels T τ ↔ x ∈ wordLabels T γ := by
    rw [image]
    refine ⟨?_,fun h ↦ ⟨_,h,rfl⟩⟩
    rintro ⟨y,hy,eq⟩
    exact Set.mem_toFinset.mp (period_preimage
      (mem_image.mpr ⟨_,Set.mem_toFinset.mpr hy,eq⟩))
  have incl : P ≤ A := by
    apply closed
    intro z hz
    have zero : (0:G) ∈ (wordLabels T γ).toFinset := Set.mem_toFinset.mpr (Set.mem_insert ..)
    exact Set.mem_toFinset.mp (by simpa using mem_periods.mp hz zero)
  refine ⟨?_,?_,?_,image⟩
  · intro z hz
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P z
    apply (QuotientAddGroup.eq_zero_iff y).mpr
    apply mem_periods.mpr
    intro x hx
    apply Set.mem_toFinset.mpr
    apply (lift _).mp
    rw [map_add]
    exact Set.mem_toFinset.mp (mem_periods.mp hz
      (Set.mem_toFinset.mpr ((lift _).mpr (Set.mem_toFinset.mp hx))))
  · intro H h z hz
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P z
    have incl' : H.comap f ≤ A := closed _ (fun x hx ↦ (lift _).mp (h hx))
    exact ⟨y,incl' hz,rfl⟩
  intro x hx key
  rw [ev] at key
  obtain ⟨y,hy,eq⟩ := key
  have diff : IP.evaluate γ x - y ∈ P := QuotientAddGroup.eq_iff_sub_mem.mp eq.symm
  exact hx (by simpa using A.add_mem (incl diff) hy)

open Finset in
theorem fractionalPackingOfWords_aux_disjoint [AddCommGroup G] [Fintype G]
    {labels : Set G} {A : AddSubgroup G} (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ labels → H ≤ A)
    {I : Type} (S : Finset I) (a : I → G) (marked : ∀ i ∈ S, a i ∉ A)
    (add : ∀ U ⊆ S, U.card ≤ Fintype.card G → ∑ i ∈ U, a i ∈ labels) :
    S.card < Fintype.card G * Fintype.card G := by
  by_contra! big
  let g := Fintype.card G
  obtain ⟨b,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := S) (t := univ) (f := a) (n := g) (fun _ _ ↦ mem_univ _) univ_nonempty
    (by rw [card_univ]; exact big)
  obtain ⟨j,hj⟩ := card_pos.mp (Fintype.card_pos.trans_le many)
  obtain ⟨mem,eq⟩ := mem_filter.mp hj
  apply marked j mem
  rw [eq]
  refine closed (AddSubgroup.zmultiples b) ?_ (AddSubgroup.mem_zmultiples b)
  intro z hz
  obtain ⟨k,rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp
    (mem_multiples_iff_mem_zmultiples.mpr hz)
  have le : k % g ≤ g := (Nat.mod_lt k Fintype.card_pos).le
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq (le.trans many)
  have sum : ∑ i ∈ U, a i = k • b := calc
    _ = ∑ _i ∈ U, b := sum_congr rfl fun _ hi ↦ (mem_filter.mp (sub hi)).2
    _ = (k % g) • b := by rw [sum_const,size]
    _ = k • b := by
      conv_rhs => rw [← Nat.mod_add_div k g]
      rw [add_smul,mul_comm g,mul_smul,show g • b = 0 from card_nsmul_eq_zero,smul_zero,add_zero]
  rw [← sum]
  exact add U (sub.trans (filter_subset ..)) (size.le.trans le)

open Finset in
private theorem fractionalPackingOfWords_aux_small [AddCommGroup G] [Fintype G]
    {T : Matrix (Fin m) (Fin n) ℤ} {γ : Fin n → G} {A : AddSubgroup G}
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ wordLabels T γ → H ≤ A)
    {I : Type} [Fintype I] (x : I → Fin n → ℤ) (w : I → ℝ)
    (hx : ∀ j, Word T (x j) ∧ IP.evaluate γ (x j) ∉ A) (nn : ∀ j, 0 ≤ w j)
    (load : ∀ i, ∑ j, w j * (x j i : ℝ) ≤ 1)
    (J : Finset I) (short : ∀ j ∈ J, (univ.filter fun i ↦ x j i ≠ 0).card ≤ 11) :
    ∑ j ∈ J, w j ≤ (Fintype.card G : ℝ) * Fintype.card G * 11 := by
  let L := fun j ↦ univ.filter fun i ↦ x j i ≠ 0
  have supp (j i) : i ∈ L j ↔ x j i ≠ 0 := by simp [L]
  let D := J.powerset.filter fun S : Finset I ↦ (S : Set I).PairwiseDisjoint L
  obtain ⟨S,hS,maximal⟩ := D.exists_max_image card ⟨∅,by simp [D]⟩
  obtain ⟨sub,disj⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp sub
  have small : S.card < Fintype.card G * Fintype.card G := by
    refine fractionalPackingOfWords_aux_disjoint closed S (fun j ↦ IP.evaluate γ (x j))
      (fun j _ ↦ (hx j).2) ?_
    intro U hU _
    let y := ∑ j ∈ U, x j
    have bits : Binary y := by
      intro i
      unfold y
      rw [Finset.sum_apply]
      by_cases hit : ∃ j ∈ U, x j i ≠ 0
      · obtain ⟨j,hj,h⟩ := hit
        rw [sum_eq_single_of_mem j hj]
        · exact (hx j).1.1 i
        intro k hk ne
        by_contra miss
        exact disjoint_left.mp (disj (hU hk) (hU hj) ne)
          ((supp k i).mpr miss) ((supp j i).mpr h)
      exact Or.inl (sum_eq_zero fun j hj ↦ Classical.byContradiction fun hn ↦ hit ⟨j,hj,hn⟩)
    have ker : T *ᵥ y = 0 := by
      change T.mulVecLin (∑ j ∈ U, x j) = 0
      rw [map_sum]
      exact sum_eq_zero fun j _ ↦ (hx j).1.2.1
    have ev : IP.evaluate γ y = ∑ j ∈ U, IP.evaluate γ (x j) := by
      simp only [y,IP.evaluate,Finset.sum_apply,Finset.sum_smul]
      rw [sum_comm]
    rw [← ev]
    by_cases h : y = 0
    · exact Or.inl (by simp [h,IP.evaluate])
    exact Or.inr ⟨y,⟨bits,ker,h⟩,rfl⟩
  let F := S.biUnion L
  have hit (j) (hj : j ∈ J) : ∃ i ∈ F, x j i ≠ 0 := by
    by_cases h : j ∈ S
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp (hx j).1.2.2
      exact ⟨i,mem_biUnion.mpr ⟨j,h,(supp j i).mpr hi⟩, hi⟩
    by_contra miss
    have sep (k) (hk : k ∈ S) : Disjoint (L j) (L k) :=
      disjoint_left.mpr fun i hi he ↦ miss ⟨i,mem_biUnion.mpr ⟨k,hk,he⟩,(supp j i).mp hi⟩
    have disj' : (↑(insert j S) : Set I).PairwiseDisjoint L := by
      intro a ha b hb ne
      rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
      · exact (ne (ea.trans eb.symm)).elim
      · rw [ea]; exact sep _ hb'
      · rw [eb]; exact (sep _ ha').symm
      · exact disj ha' hb' ne
    have le := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj sub),disj'⟩)
    rw [card_insert_of_notMem h] at le
    omega
  have nonneg (j i) : 0 ≤ w j * (x j i : ℝ) := mul_nonneg (nn j)
    (by rcases (hx j).1.1 i with h|h <;> simp [h])
  have size : F.card ≤ Fintype.card G * Fintype.card G * 11 := calc
    _ ≤ ∑ j ∈ S, (L j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ S, 11 := sum_le_sum fun j hj ↦ short j (sub hj)
    _ = S.card * 11 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ small.le
  calc
    _ ≤ ∑ j ∈ J, ∑ i ∈ F, w j * (x j i : ℝ) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨i,hi,h⟩ := hit j hj
      have le := single_le_sum (s := F) (f := fun i ↦ w j * (x j i : ℝ))
        (fun i _ ↦ nonneg j i) hi
      simpa only [((hx j).1.1 i).resolve_left h,Int.cast_one,mul_one] using le
    _ ≤ ∑ i ∈ F, (1 : ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun i _ ↦ (sum_le_sum_of_subset_of_nonneg (subset_univ J)
        (fun j _ _ ↦ nonneg j i)).trans (load i)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast size

def fractionalPackingOfWords_aux_bounded (G : Type) [AddCommGroup G] [Fintype G]
    (s : ℕ) : Prop :=
  ∃ c : ℝ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G)
      (A : AddSubgroup G), TU T →
    (∀ H : AddSubgroup G, (H : Set G) ⊆ wordLabels T γ → H ≤ A) →
    (wordLabels T γ).ncard ≤ s →
    PackingBound (fun x ↦ Word T x ∧ IP.evaluate γ x ∉ A) c

open Finset in
private theorem fractionalPackingOfWords_aux_long [AddCommGroup G] [Fintype G]
    {T : Matrix (Fin m) (Fin n) ℤ} {γ : Fin n → G} {A : AddSubgroup G}
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ wordLabels T γ → H ≤ A)
    {c : ℝ}
    (long : PackingBound (fun x ↦ PositiveCircuit T x ∧ IP.evaluate γ x ∉ A ∧
      11 < (univ.filter fun i ↦ x i ≠ 0).card) c) :
    PackingBound (fun x ↦ PositiveCircuit T x ∧ IP.evaluate γ x ∉ A)
      ((Fintype.card G : ℝ) * Fintype.card G * 11 + c) := by
  intro I _ x w hx hw load
  let small := fun j ↦ (univ.filter fun i ↦ x j i ≠ 0).card ≤ 11
  let L := univ.filter fun j ↦ ¬ small j
  rw [← sum_filter_add_sum_filter_not univ small]
  refine add_le_add (fractionalPackingOfWords_aux_small closed x w
    (fun j ↦ ⟨(hx j).1.1,(hx j).2⟩) hw load _ (fun _ h ↦ (mem_filter.mp h).2)) ?_
  have sum (u : I → ℝ) : ∑ j : L, u j.val = ∑ j ∈ L, u j := sum_attach L u
  rw [← sum w]
  refine long (fun j : L ↦ x j.val) (fun j ↦ w j.val)
    (fun j ↦ ⟨(hx j).1,(hx j).2,lt_of_not_ge (mem_filter.mp j.property).2⟩) (fun j ↦ hw _) ?_
  intro i
  rw [sum (fun j ↦ w j * (x j i : ℝ))]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans (load i)
  intro j _ _
  exact mul_nonneg (hw j) (by rcases (hx j).1.1.1 i with e|e <;> simp [e])

private def fractionalPackingOfWords_aux_aperiodic (G : Type) [AddCommGroup G] [Fintype G]
    (s : ℕ) : Prop :=
  ∃ c : ℝ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G)
      (A : AddSubgroup G), TU T →
    (∀ H : AddSubgroup G, (H : Set G) ⊆ wordLabels T γ → H ≤ A) →
    (∀ z ∈ Positive.Local.periods (wordLabels T γ).toFinset, z = 0) →
    (wordLabels T γ).ncard ≤ s →
    PackingBound (fun x ↦ PositiveCircuit T x ∧ IP.evaluate γ x ∉ A) c

private theorem fractionalPackingOfWords_aux_reduce (G : Type) [AddCommGroup G] [Fintype G]
    (s : ℕ) (bound : ∀ P : AddSubgroup G, fractionalPackingOfWords_aux_aperiodic (G ⧸ P) s) :
    fractionalPackingOfWords_aux_bounded G s := by
  unfold fractionalPackingOfWords_aux_aperiodic at bound
  choose c hc using bound
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  refine ⟨d,?_⟩
  intro n m T γ A tu closed size I _ x w hx hw load
  let P := Positive.Local.periods (wordLabels T γ).toFinset
  let f := QuotientAddGroup.mk' P
  obtain ⟨aper,sub,marks,image⟩ := fractionalPackingOfWords_aux_period T γ A closed
  have card : (wordLabels T (f ∘ γ)).ncard ≤ s := by
    rw [image]
    exact (Set.ncard_image_le (Set.toFinite _)).trans size
  choose y cy my le using fun i ↦ fractionalPackingOfWords_aux_circuit tu (hx i).1 (hx i).2
  refine le_trans (hc P T (f ∘ γ) (A.map f) tu sub aper card y w
    (fun i ↦ ⟨cy i,marks _ (my i)⟩) hw ?_) (hd (Set.mem_range_self P))
  exact fun i ↦ (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (Int.cast_mono (le j i)) (hw j)).trans (load i)

/-- A minimal instance for the signed tree argument. Smaller label sets admit
uniform bounds on all words, including the words obtained by projecting a side. -/
def fractionalPackingOfWords_aux_core (G : Type) [AddCommGroup G] [Fintype G]
    (A : AddSubgroup G) (D : Set G) : Prop :=
  ∃ c : ℝ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G),
    TU T → wordLabels T γ = D →
    PackingBound (fun x ↦ PositiveCircuit T x ∧ IP.evaluate γ x ∉ A ∧
      11 < (Finset.univ.filter fun i ↦ x i ≠ 0).card) c

theorem fractionalPackingOfWords_aux_minimal
    (step : ∀ (K : Type) [AddCommGroup K] [Fintype K] (A : AddSubgroup K) (D : Set K),
      0 ∈ D → (∃ a ∈ D, a ∉ A) →
      (∀ H : AddSubgroup K, (H : Set K) ⊆ D → H ≤ A) →
      (∀ z ∈ Positive.Local.periods D.toFinset, z = 0) →
      (∀ k < D.ncard, fractionalPackingOfWords_aux_bounded K k) →
      fractionalPackingOfWords_aux_core K A D)
    (s : ℕ) (G : Type) [AddCommGroup G] [Fintype G] :
    fractionalPackingOfWords_aux_bounded G s := by
  induction s using Nat.strong_induction_on generalizing G with
  | ind s ih =>
    apply fractionalPackingOfWords_aux_reduce
    intro P
    let K := G ⧸ P
    have fixed (u : AddSubgroup K × Set K) :
        ∃ c : ℝ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → K),
          TU T → wordLabels T γ = u.2 →
          (∀ H : AddSubgroup K, (H : Set K) ⊆ u.2 → H ≤ u.1) →
          (∀ z ∈ Positive.Local.periods u.2.toFinset, z = 0) →
          u.2.ncard ≤ s →
          PackingBound (fun x ↦ PositiveCircuit T x ∧ IP.evaluate γ x ∉ u.1) c := by
      by_cases key : 0 ∈ u.2 ∧ (∃ a ∈ u.2, a ∉ u.1) ∧
          (∀ H : AddSubgroup K, (H : Set K) ⊆ u.2 → H ≤ u.1) ∧
          (∀ z ∈ Positive.Local.periods u.2.toFinset, z = 0) ∧ u.2.ncard ≤ s
      · obtain ⟨zero,marked,closed,aper,le⟩ := key
        obtain ⟨c,bound⟩ := step K _ _ zero marked closed aper
          (fun k hk ↦ ih k (hk.trans_le le) K)
        refine ⟨(Fintype.card K : ℝ) * Fintype.card K * 11 + c,?_⟩
        intro n m T γ tu eq _ _ _
        exact fractionalPackingOfWords_aux_long (by rw [eq]; exact closed) (bound T γ tu eq)
      refine ⟨0,?_⟩
      intro n m T γ tu eq closed aper le I _ x w hx hw load
      have empty (i : I) : False := by
        apply key
        refine ⟨by rw [← eq]; exact Set.mem_insert ..,
          ⟨_,?_,(hx i).2⟩,closed,aper,le⟩
        rw [← eq]
        exact Or.inr ⟨x i,(hx i).1.1,rfl⟩
      exact le_of_eq (Finset.sum_eq_zero fun i _ ↦ (empty i).elim)
    choose c hc using fixed
    obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
    refine ⟨d,?_⟩
    intro n m T γ A tu closed aper le I _ x w hx hw load
    exact (hc (A,wordLabels T γ) T γ tu rfl closed aper le x w hx hw load).trans
      (hd (Set.mem_range_self _))

section SideLabels

open Positive.Local Finset

variable {G H I : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]
  {A : AddSubgroup G} {D : Set G} {P Q : H → Set G}

/-- On a side of a separator the residue of the trace is the argument of
the fibre. Both endpoints can be shifted by the same homomorphism. -/
def fractionalPackingOfWords_aux_shifts (P : H → Set G) :=
  (0 : G) ∈ P 0 ∧ ∀ s x y, x ∈ P s → y ∈ P s →
    ∃ c : H →+ G, ∀ d, x + c d ∈ P (s+d) ∧ y + c d ∈ P (s+d)

def fractionalPackingOfWords_aux_linear (P : H → Set G) :=
  ∃ c : H →+ G, ∀ s x, x ∈ P s → x = c s

private def fractionalPackingOfWords_aux_corrected (P : H → Set G) (c : H →+ G) : Set G :=
  {z | ∃ s x, x ∈ P s ∧ x + c s = z}

/-- If a side is nonlinear then its zero fibre has a nonzero label t.
A common shift of 0 and t forces the corrected opposite labels into a
proper subset of D, since t is not a period. -/
private theorem fractionalPackingOfWords_aux_drop
    (aper : ∀ z ∈ periods D.toFinset, z = 0)
    (glue : ∀ s x y, x ∈ P s → y ∈ Q s → x + y ∈ D)
    (shift : fractionalPackingOfWords_aux_shifts Q)
    (nonlinear : ¬ fractionalPackingOfWords_aux_linear Q) :
    ∃ c : H →+ G, (∀ s, c s ∈ Q s) ∧ fractionalPackingOfWords_aux_corrected P c ⊂ D := by
  have ne : ∃ t ∈ Q 0, t ≠ 0 := by
    by_contra! unique
    apply nonlinear
    obtain ⟨c,hc⟩ := shift.2 0 0 0 shift.1 shift.1
    refine ⟨c,?_⟩
    intro s x hx
    have mem : c s ∈ Q s := by simpa using (hc s).1
    obtain ⟨d,hd⟩ := shift.2 s x (c s) hx mem
    obtain ⟨u,v⟩ := hd (-s)
    rw [add_neg_cancel] at u v
    exact add_right_cancel ((unique _ u).trans (unique _ v).symm)
  obtain ⟨t,ht,nonzero⟩ := ne
  obtain ⟨c,hc⟩ := shift.2 0 0 t shift.1 ht
  have graph (s) : c s ∈ Q s := by simpa using (hc s).1
  refine ⟨c,graph,?_,?_⟩
  · rintro _ ⟨s,x,hx,rfl⟩
    exact glue s x _ hx (graph s)
  · intro all
    apply nonzero
    apply aper
    apply mem_periods.mpr
    intro z hz
    obtain ⟨s,x,hx,rfl⟩ := all (Set.mem_toFinset.mp hz)
    apply Set.mem_toFinset.mpr
    rw [add_left_comm]
    exact glue s _ _ hx (by simpa using (hc s).2)

/-- The projected TU system records the corrected label. A projected
circuit may be zero, but then its corrected label cannot be marked. -/
def fractionalPackingOfWords_aux_projection [Fintype I]
    (P : H → Set G) (s : I → H) (x : I → G) (w : I → ℝ) (c : H →+ G) :=
  ∃ (n m : ℕ) (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (y : I → Fin n → ℤ),
    TU T ∧ wordLabels T γ ⊆ fractionalPackingOfWords_aux_corrected P c ∧
    (∀ i, (Word T (y i) ∨ y i = 0) ∧ IP.evaluate γ (y i) = x i + c (s i)) ∧
    ∀ j, ∑ i, w i * (y i j : ℝ) ≤ 1

omit [Fintype G] in
private theorem fractionalPackingOfWords_aux_side [Fintype I]
    {s : I → H} {x : I → G} {w : I → ℝ} {c : H →+ G} {C : ℝ}
    (bound : ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G),
      TU T → wordLabels T γ ⊂ D →
      PackingBound (fun y ↦ Word T y ∧ IP.evaluate γ y ∉ A) C)
    (small : fractionalPackingOfWords_aux_corrected P c ⊂ D)
    (proj : fractionalPackingOfWords_aux_projection P s x w c)
    (pos : ∀ i, 0 ≤ w i) (S : Finset I) (mark : ∀ i ∈ S, x i + c (s i) ∉ A) :
    ∑ i ∈ S, w i ≤ C := by
  obtain ⟨n,m,T,γ,y,tu,incl,labels,load⟩ := proj
  have strict : wordLabels T γ ⊂ D := Set.ssubset_of_subset_of_ssubset incl small
  have total (f : I → ℝ) : ∑ i : S, f i.val = ∑ i ∈ S, f i := sum_attach S f
  rw [← total w]
  refine bound T γ tu strict (fun i : S ↦ y i.val) (fun i ↦ w i.val) ?_ (fun i ↦ pos _) ?_
  · intro i
    have bad : IP.evaluate γ (y i.val) ∉ A := (labels i.val).2.symm ▸ mark i.val i.property
    refine ⟨(labels i.val).1.resolve_right ?_,bad⟩
    intro eq
    apply bad
    simp [eq,IP.evaluate]
  intro j
  rw [total (fun i ↦ w i * (y i j : ℝ))]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans (load j)
  intro i _ _
  apply mul_nonneg (pos i)
  rcases (labels i).1 with word|eq
  · rcases word.1 j with e|e <;> simp [e]
  · simp [eq]

/-- Quantitative edge orientation. Among choices of sufficiently large
total weight one side has linear labels on all its restricted traces. -/
theorem fractionalPackingOfWords_aux_edge
    (zero : (0 : G) ∈ D)
    (closed : ∀ B : AddSubgroup G, (B : Set G) ⊆ D → B ≤ A)
    (aper : ∀ z ∈ periods D.toFinset, z = 0)
    (smaller : ∀ k < D.ncard, fractionalPackingOfWords_aux_bounded G k) :
    ∃ W : ℝ, ∀ {H I : Type} [AddCommGroup H] [Fintype I]
      (P Q : H → Set G) (s : I → H) (x y : I → G) (w : I → ℝ),
      fractionalPackingOfWords_aux_shifts P → fractionalPackingOfWords_aux_shifts Q →
      (∀ h a b, a ∈ P h → b ∈ Q h → a + b ∈ D) →
      (∀ c : H →+ G, (∀ h, c h ∈ Q h) → fractionalPackingOfWords_aux_projection P s x w c) →
      (∀ c : H →+ G, (∀ h, c h ∈ P h) → fractionalPackingOfWords_aux_projection Q s y w c) →
      (∀ i, x i + y i ∉ A) → (∀ i, 0 ≤ w i) → W < ∑ i, w i →
      fractionalPackingOfWords_aux_linear P ∨ fractionalPackingOfWords_aux_linear Q := by
  have pos : 0 < D.ncard := (Set.ncard_pos (Set.toFinite D)).mpr ⟨0,zero⟩
  obtain ⟨C,lim⟩ := smaller (D.ncard - 1) (by omega)
  have bound {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (tu : TU T)
      (lt : wordLabels T γ ⊂ D) :
      PackingBound (fun y ↦ Word T y ∧ IP.evaluate γ y ∉ A) C :=
    lim T γ A tu (fun B inc ↦ closed B (inc.trans lt.1))
      (by have := Set.ncard_lt_ncard lt; omega)
  refine ⟨C+C,?_⟩
  intro H I _ _ P Q s x y w left right glue projectP projectQ marked hw large
  by_contra! nonlinear
  obtain ⟨c,hc,dropP⟩ := fractionalPackingOfWords_aux_drop aper glue right nonlinear.2
  have swap (h a b) (ha : a ∈ Q h) (hb : b ∈ P h) : a + b ∈ D := by
    rw [add_comm]; exact glue h _ _ hb ha
  obtain ⟨d,hd,dropQ⟩ := fractionalPackingOfWords_aux_drop aper swap left nonlinear.1
  have cancel : (d+c).range ≤ A := by
    apply closed
    rintro _ ⟨t,rfl⟩
    exact glue t _ _ (hd t) (hc t)
  apply large.not_ge
  rw [← sum_filter_add_sum_filter_not univ (fun i ↦ x i + c (s i) ∉ A)]
  refine add_le_add (fractionalPackingOfWords_aux_side bound dropP (projectP c hc)
    hw _ (fun i hi ↦ (mem_filter.mp hi).2))
    (fractionalPackingOfWords_aux_side bound dropQ (projectQ d hd) hw _ ?_)
  intro i hi bad
  have mem := not_not.mp (mem_filter.mp hi).2
  have sub := A.sub_mem (A.add_mem mem bad) (cancel (show (d+c) (s i) ∈ (d+c).range from ⟨s i,rfl⟩))
  apply marked i
  simp only [AddMonoidHom.add_apply] at sub
  rw [show x i + c (s i) + (y i + d (s i)) - (d (s i) + c (s i)) = x i + y i by abel] at sub
  exact sub

end SideLabels

section TraceFibres

open Finset

variable {ι : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {R : (ι → ℤ) → G → Prop}

/-- Record only the independent trace coordinates, signed so that a large
diagonal witness has positive entries. On an increasing displacement every
conformal summand then changes at most one of these coordinates. -/
private def fractionalPackingOfWords_aux_moves (R : (ι → ℤ) → G → Prop) : Prop :=
  R 0 0 ∧ ∀ u x v y, R u x → R v y →
    ∃ (r : ℕ) (t : Fin r → ι → ℤ) (a : Fin r → G),
      (∑ j, t j) = v - u ∧ (∑ j, a j) = y - x ∧
      (∀ j i, |t j i| ≤ 1) ∧
      (u ≤ v → ∀ j i k, t j i = 1 → t j k = 1 → i = k) ∧
      (u ≤ v → ∀ j i, 0 ≤ t j i) ∧
      ∀ S : Finset (Fin r), R (u + ∑ j ∈ S, t j) (x + ∑ j ∈ S, a j) ∧
        R (v - ∑ j ∈ S, t j) (y - ∑ j ∈ S, a j)

private def fractionalPackingOfWords_aux_pairs (R : (ι → ℤ) → G → Prop)
    (s : ι → ℤ) : Set G :=
  {x | ∃ u, R u x ∧ ∀ i, (u i : ZMod (Fintype.card G)) = s i}

private theorem fractionalPackingOfWords_aux_shortSum {J K : Type} [AddCommGroup K] [Fintype K]
    (a : J → K) (S : Finset J) :
    ∃ T ⊆ S, T.card < Fintype.card K ∧ ∑ i ∈ T, a i = ∑ i ∈ S, a i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card < Fintype.card K
    · exact ⟨S,subset_rfl,h,rfl⟩
    obtain ⟨U,sub,ne,_,hz⟩ := Positive.Local.short_zero_sum a (le_of_not_gt h)
    obtain ⟨T,st,small,eq⟩ := ih _ (sdiff_ssubset sub ne)
    exact ⟨T,st.trans sdiff_subset,small,by rw [eq,sum_sdiff_eq_sub sub,hz,sub_zero]⟩

/-- Delete zero-sum blocks of the trace-label pairs. -/
private theorem fractionalPackingOfWords_aux_representative
    (moves : fractionalPackingOfWords_aux_moves R) (dim : Fintype.card ι ≤ 3)
    {s : ι → ℤ} {x : G} (hx : x ∈ fractionalPackingOfWords_aux_pairs R s) :
    ∃ u, R u x ∧ (∀ i, (u i : ZMod (Fintype.card G)) = s i) ∧
      ∀ i, |u i| ≤ (Fintype.card G : ℤ)^4 := by
  obtain ⟨v,hv,res⟩ := hx
  obtain ⟨r,t,a,ht,ha,unit,_,_,move⟩ := moves.2 _ _ _ _ moves.1 hv
  rw [sub_zero] at ht ha
  let _ : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
  let f := fun j ↦ ((fun i ↦ (t j i : ZMod (Fintype.card G))), a j)
  obtain ⟨S,_,small,eq⟩ := fractionalPackingOfWords_aux_shortSum f univ
  have size : S.card ≤ Fintype.card G ^ 4 := by
    rw [Fintype.card_prod,Fintype.card_fun,ZMod.card] at small
    rw [show 4 = 3 + 1 from rfl,pow_succ]
    exact small.le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos dim))
  have lab : ∑ j ∈ S, a j = x := by
    simpa only [Prod.snd_sum,f,ha] using congrArg Prod.snd eq
  refine ⟨∑ j ∈ S, t j, by simpa only [zero_add,lab] using (move S).1, ?_, ?_⟩
  · intro i
    rw [← res, ← ht]
    simpa only [Prod.fst_sum,f,Finset.sum_apply,Int.cast_sum] using
      congrFun (congrArg Prod.fst eq) i
  intro i
  rw [Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ unit j i).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast size

/-- On the rectangle of increasing coordinates, reserve q steps with a
common label in each direction. The same linear map prices arbitrary
subsets of these steps at both endpoints of the displacement. -/
private theorem fractionalPackingOfWords_aux_rectangle
    (moves : fractionalPackingOfWords_aux_moves R)
    {u v : ι → ℤ} {x y : G} (hu : R u x) (hv : R v y) (q : ℕ)
    (wide : ∀ i, (Fintype.card G : ℤ) * q ≤ v i - u i) :
    ∃ c : (ι → ℤ) →+ G, ∀ d : ι → ℤ, (∀ i, 0 ≤ d i ∧ d i ≤ q) →
      R (u + d) (x + c d) ∧ R (v - d) (y - c d) := by
  have le : u ≤ v := fun i ↦ sub_nonneg.mp ((wide i).trans' (by positivity))
  obtain ⟨r,t,a,ht,_,unit,sep,pos,move⟩ := moves.2 _ _ _ _ hu hv
  let B := fun i ↦ univ.filter fun j ↦ t j i = 1
  have size (i) : Fintype.card G * q ≤ (B i).card := by
    have e : ∑ j, t j i = v i - u i := by rw [← Finset.sum_apply, ht, Pi.sub_apply]
    have h : (Fintype.card G : ℤ) * q ≤ ∑ j, if t j i = 1 then (1 : ℤ) else 0 := by
      refine (wide i).trans ?_
      rw [← e]
      apply sum_le_sum
      intro j _
      have := abs_le.mp (unit j i)
      split <;> omega
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
    unfold B
    exact_mod_cast h
  choose b _ many using fun i ↦ exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := B i) (t := univ) (f := a) (n := q) (fun _ _ ↦ mem_univ _) univ_nonempty
    (by rw [card_univ]; exact size i)
  let c : (ι → ℤ) →+ G := {
    toFun := fun d ↦ ∑ i, d i • b i
    map_zero' := by simp
    map_add' := by simp [add_smul,sum_add_distrib] }
  refine ⟨c,fun d hd ↦ ?_⟩
  choose S sub card using fun i ↦ exists_subset_card_eq
    ((show (d i).toNat ≤ q by have := hd i; omega).trans (many i))
  have hit (i) (j) (h : j ∈ S i) : t j i = 1 :=
    (mem_filter.mp (mem_filter.mp (sub i h)).1).2
  have disj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint S := fun i _ k _ ne ↦
    disjoint_left.mpr fun j hj h ↦ ne (sep le j i k (hit i j hj) (hit k j h))
  have count (i) : ((S i).card : ℤ) = d i := by rw [card, Int.toNat_of_nonneg (hd i).1]
  have trace : ∑ j ∈ univ.biUnion S, t j = d := by
    rw [sum_biUnion disj]
    funext i
    rw [Finset.sum_apply, sum_eq_single_of_mem i (mem_univ _)]
    · rw [Finset.sum_apply, sum_congr rfl (fun j hj ↦ hit i j hj), sum_const, nsmul_eq_mul,
        mul_one, count]
    intro k _ ne
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro j hj
    have h := pos le j i
    have h' := abs_le.mp (unit j i)
    have : t j i ≠ 1 := fun hi ↦ ne (sep le j k i (hit k j hj) hi)
    omega
  have lab : ∑ j ∈ univ.biUnion S, a j = c d := by
    rw [sum_biUnion disj]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (fun j hj ↦ (mem_filter.mp (sub i hj)).2), sum_const,
      ← Nat.cast_smul_eq_nsmul ℤ, count]
  simpa only [trace,lab] using move (univ.biUnion S)

omit [Fintype ι] in
private theorem fractionalPackingOfWords_aux_congr (c : (ι → ℤ) →+ G)
    {u v : ι → ℤ} (eq : ∀ i, (u i : ZMod (Fintype.card G)) = v i) : c u = c v := by
  choose d hd using fun i ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (eq i)
  have h : v - u = Fintype.card G • d := by
    ext i
    rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,hd]
  apply Eq.symm
  rw [← sub_eq_zero, ← map_sub,h,map_nsmul,card_nsmul_eq_zero]

def fractionalPackingOfWords_aux_distance (g : ℕ) := g^4 + g * (2*g^4 + g + g*g)

private def fractionalPackingOfWords_aux_ready (R : (ι → ℤ) → G → Prop) : Prop :=
  fractionalPackingOfWords_aux_moves R ∧ Fintype.card ι ≤ 3 ∧
  ∃ v y, R v y ∧ ∀ i, (fractionalPackingOfWords_aux_distance (Fintype.card G) : ℤ) ≤ v i

/-- In the central box each residue class admits all its labels at every
trace in that class. Thus equal residues on two sides can be glued. -/
private theorem fractionalPackingOfWords_aux_raise
    (ready : fractionalPackingOfWords_aux_ready R)
    {s : ι → ℤ} {x : G} (hx : x ∈ fractionalPackingOfWords_aux_pairs R s)
    (z : ι → ℤ) (eq : ∀ i, (z i : ZMod (Fintype.card G)) = s i)
    (box : ∀ i, let g := (Fintype.card G : ℤ)
                g^4 ≤ z i ∧ z i ≤ g^4 + g + g*g) : R z x := by
  let g := Fintype.card G
  obtain ⟨moves,dim,v,y,hv,far⟩ := ready
  obtain ⟨u,hu,res,small⟩ := fractionalPackingOfWords_aux_representative moves dim hx
  obtain ⟨c,hc⟩ := fractionalPackingOfWords_aux_rectangle moves hu hv (2*g^4 + g + g*g)
    (fun i ↦ by
      have hi := far i
      simp only [fractionalPackingOfWords_aux_distance, Nat.cast_add, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat] at hi
      have := abs_le.mp (small i)
      unfold g
      push_cast
      omega)
  have same : c u = c z := fractionalPackingOfWords_aux_congr c
    (fun i ↦ (res i).trans (eq i).symm)
  have h := (hc (z-u) fun i ↦ by
    rw [Pi.sub_apply]
    have := abs_le.mp (small i)
    have h := box i
    dsimp at h
    unfold g
    push_cast
    omega).1
  rwa [add_sub_cancel, map_sub, same, sub_self, add_zero] at h

private def fractionalPackingOfWords_aux_middle (g : ℕ) (s : ι → ℤ) : ι → ℤ :=
  fun i ↦ (g : ℤ)^4 + s i % g

private theorem fractionalPackingOfWords_aux_middle_mem
    (ready : fractionalPackingOfWords_aux_ready R)
    {s : ι → ℤ} {x : G} (hx : x ∈ fractionalPackingOfWords_aux_pairs R s) :
    let g := Fintype.card G
    let u := fractionalPackingOfWords_aux_middle g s
    let v : ι → ℤ := fun i ↦ u i + (g : ℤ)*g
    R u x ∧ R v x ∧ (∀ i, (u i : ZMod g) = s i) ∧ ∀ i, (v i : ZMod g) = s i := by
  intro g u v
  have pos : 0 < (g : ℤ) := by exact_mod_cast (Fintype.card_pos (α := G))
  have eq (i) : (u i : ZMod g) = s i := by
    simp [u,fractionalPackingOfWords_aux_middle,ZMod.intCast_mod]
  have eq' (i) : (v i : ZMod g) = s i := by simp [v,eq]
  have lo (i) : (g : ℤ)^4 ≤ u i ∧ u i ≤ (g : ℤ)^4 + g := by
    simp only [u,fractionalPackingOfWords_aux_middle]
    have := Int.emod_nonneg (s i) pos.ne'
    have := Int.emod_lt_of_pos (s i) pos
    omega
  refine ⟨fractionalPackingOfWords_aux_raise ready hx u eq ?_,
    fractionalPackingOfWords_aux_raise ready hx v eq' ?_,eq,eq'⟩
  · intro i
    exact ⟨(lo i).1, (lo i).2.trans (le_add_of_nonneg_right (by positivity))⟩
  intro i
  exact ⟨(lo i).1.trans (le_add_of_nonneg_right (by positivity)),
    add_le_add_left (lo i).2 _⟩

/-- Apply the common rectangle at two traces differing by g². A choice
of d steps at the first end and g-d at the other has the same label change. -/
private theorem fractionalPackingOfWords_aux_common
    (ready : fractionalPackingOfWords_aux_ready R) :
    fractionalPackingOfWords_aux_shifts (fractionalPackingOfWords_aux_pairs R) := by
  refine ⟨⟨0,ready.1.1,fun _ ↦ rfl⟩,?_⟩
  intro s x y hx hy
  let g := Fintype.card G
  let u := fractionalPackingOfWords_aux_middle g s
  let v : ι → ℤ := fun i ↦ u i + (g : ℤ)*g
  obtain ⟨hu,_,eu,_⟩ := fractionalPackingOfWords_aux_middle_mem ready hx
  obtain ⟨_,hv,_,ev⟩ := fractionalPackingOfWords_aux_middle_mem ready hy
  obtain ⟨c,hc⟩ := fractionalPackingOfWords_aux_rectangle ready.1 hu hv g
    (by intro i; change (g : ℤ)*g ≤ u i + (g : ℤ)*g - u i; omega)
  refine ⟨c, fun d ↦ ?_⟩
  let p : ι → ℤ := fun i ↦ d i % g
  let q : ι → ℤ := fun i ↦ (g : ℤ) - p i
  have pos : 0 < (g : ℤ) := by exact_mod_cast (Fintype.card_pos (α := G))
  have hp (i) : 0 ≤ p i ∧ p i ≤ g :=
    ⟨Int.emod_nonneg _ pos.ne',(Int.emod_lt_of_pos _ pos).le⟩
  have ep (i) : (p i : ZMod g) = d i := ZMod.intCast_mod _ _
  have eq (i) : (q i : ZMod g) = (-d) i := by simp [q,ep]
  have left := (hc p hp).1
  have right := (hc q fun i ↦ by have := hp i; dsimp [q]; omega).2
  rw [fractionalPackingOfWords_aux_congr c ep] at left
  rw [fractionalPackingOfWords_aux_congr c eq,map_neg,sub_neg_eq_add] at right
  refine ⟨⟨_,left,fun i ↦ ?_⟩,⟨_,right,fun i ↦ ?_⟩⟩
  · simp only [Pi.add_apply,Int.cast_add,eu,ep,g]
  simp only [Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,ev,eq,Pi.neg_apply,
    Int.cast_neg,sub_neg_eq_add,g]

end TraceFibres

section ProjectSide

variable {U V J : Type} [Fintype U] [Fintype V] [Fintype J] [AddCommGroup G]

omit [Fintype J] in
/-- Projecting a TU kernel to the first set of coordinates preserves the
integral kernel description, even if the remaining coordinates are unbounded. -/
private theorem fractionalPackingOfWords_aux_projectKernel
    {A : Matrix J (U ⊕ V) ℤ} (tu : TU A) :
    ∃ B : Matrix J U ℤ, TU B ∧ ∀ x, B *ᵥ x = 0 ↔
      ∃ z, A *ᵥ z = 0 ∧ z ∘ Sum.inl = x := by
  let M := A.submatrix id Sum.inr
  let N := A.submatrix id Sum.inl
  have e : A = N.fromCols M := by ext i (j|j) <;> rfl
  have ht : TU (M.fromCols N) := by
    have : M.fromCols N = A.submatrix id (Equiv.sumComm V U) := by ext i (j|j) <;> rfl
    rw [this]
    exact tu.submatrix _ _
  obtain ⟨B,hB,lift⟩ := GroupConstrainedIP.Traces.project M N ht
  refine ⟨B,hB,fun x ↦ ?_⟩
  have eq := lift ℤ x
  simp only [GroupConstrainedIP.Traces.cast_int] at eq
  rw [eq,e]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨Sum.elim x (-y),by rw [fromCols_mulVec_sumElim,mulVec_neg,hy,add_neg_cancel],rfl⟩
  rintro ⟨z,hz,rfl⟩
  rw [fromCols_mulVec] at hz
  exact ⟨-(z ∘ Sum.inr), by rw [mulVec_neg]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩

omit [Fintype J] in
/-- The image of an integral matrix is free. Splitting the two surjections
gives a linear choice of lifts on the projected kernel, defined on all columns. -/
private theorem fractionalPackingOfWords_aux_section
    {A : Matrix J (U ⊕ V) ℤ} {B : Matrix J U ℤ}
    (spec : ∀ x, B *ᵥ x = 0 ↔ ∃ z, A *ᵥ z = 0 ∧ z ∘ Sum.inl = x) :
    ∃ L : (U → ℤ) →ₗ[ℤ] (U ⊕ V → ℤ), ∀ x, B *ᵥ x = 0 →
      A *ᵥ L x = 0 ∧ L x ∘ Sum.inl = x := by
  let F := B.mulVecLin
  let K := LinearMap.ker F
  let P := LinearMap.ker A.mulVecLin
  let f : P →ₗ[ℤ] K := {
    toFun := fun z ↦ ⟨z.val ∘ Sum.inl, (spec _).mpr ⟨_,z.property,rfl⟩⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨z,hz,eq⟩ := (spec x.val).mp x.property
    exact ⟨⟨z,hz⟩,Subtype.ext eq⟩
  obtain ⟨lift,hl⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  obtain ⟨g,hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let h := LinearMap.id - g.comp F.rangeRestrict
  have land (x) : h x ∈ K := by
    have he : F (g (F.rangeRestrict x)) = F x :=
      congrArg Subtype.val (DFunLike.congr_fun hg (F.rangeRestrict x))
    change F (x - g (F.rangeRestrict x)) = 0
    rw [map_sub,he,sub_self]
  let r := h.codRestrict K land
  refine ⟨P.subtype.comp (lift.comp r),fun x hx ↦ ⟨(lift (r x)).property,?_⟩⟩
  have eq : (lift (r x)).val ∘ Sum.inl = h x :=
    congrArg Subtype.val (DFunLike.congr_fun hl (r x))
  refine eq.trans ?_
  have hz : F.rangeRestrict x = 0 := Subtype.ext hx
  change x - g (F.rangeRestrict x) = x
  rw [hz,map_zero,sub_zero]

private theorem fractionalPackingOfWords_aux_columns (f : (U → ℤ) →+ G)
    (e : Fin n ≃ U) (x : U → ℤ) :
    IP.evaluate (fun i ↦ f (Pi.single (e i) 1)) (x ∘ e) = f x := by
  have eq : ∑ i, x (e i) • Pi.single (e i) (1 : ℤ) = x := by
    rw [Equiv.sum_comp e (fun i ↦ x i • Pi.single i (1 : ℤ))]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [IP.evaluate,Function.comp_apply,← map_zsmul,← map_sum,eq]

private theorem fractionalPackingOfWords_aux_project
    {I H : Type} [Fintype I] [AddCommGroup H]
    {A : Matrix J (U ⊕ V) ℤ} (tu : TU A)
    (label : (U ⊕ V → ℤ) →+ G) (read : (U ⊕ V → ℤ) →+ H)
    (P : H → Set G)
    (labels : ∀ z, A *ᵥ z = 0 → Binary (z ∘ Sum.inl) → label z ∈ P (read z))
    (faithful : ∀ z, A *ᵥ z = 0 → z ∘ Sum.inl = 0 → label z = 0 ∧ read z = 0)
    (Z : I → U ⊕ V → ℤ) (w : I → ℝ)
    (hz : ∀ i, A *ᵥ Z i = 0 ∧ Binary (Z i ∘ Sum.inl))
    (load : ∀ j, ∑ i, w i * (Z i (.inl j) : ℝ) ≤ 1) (c : H →+ G) :
    fractionalPackingOfWords_aux_projection P (fun i ↦ read (Z i)) (fun i ↦ label (Z i)) w c := by
  obtain ⟨B,ht,spec⟩ := fractionalPackingOfWords_aux_projectKernel tu
  obtain ⟨L,hl⟩ := fractionalPackingOfWords_aux_section spec
  let e := (Fintype.equivFin U).symm
  let r := (Fintype.equivFin J).symm
  let F := label + c.comp read
  let f := F.comp L.toAddMonoidHom
  let γ := fun i ↦ f (Pi.single (e i) 1)
  let T := B.submatrix r e
  have ker (x) : T *ᵥ x = 0 ↔ B *ᵥ (x ∘ e.symm) = 0 := by
    unfold T
    rw [submatrix_mulVec_equiv]
    exact ⟨fun h ↦ funext fun j ↦ by simpa using congrFun h (r.symm j),
      fun h ↦ by rw [h]; rfl⟩
  have ev (x : U → ℤ) : IP.evaluate γ (x ∘ e) = F (L x) :=
    fractionalPackingOfWords_aux_columns f e x
  refine ⟨_,_,T,γ,fun i ↦ (Z i ∘ Sum.inl) ∘ e,ht.submatrix _ _,?_,?_,fun j ↦ load (e j)⟩
  · rintro a (ha|⟨x,hx,rfl⟩)
    · exact ⟨_,_,labels 0 (mulVec_zero _) (fun _ ↦ Or.inl rfl), by simp [ha]⟩
    obtain ⟨h1,h2⟩ := hl _ ((ker _).mp hx.2.1)
    refine ⟨_,_,labels _ h1 (by rw [h2]; exact fun i ↦ hx.1 _),?_⟩
    simpa [Function.comp_def] using! (ev (x ∘ e.symm)).symm
  intro i
  let x := Z i ∘ Sum.inl
  have k : B *ᵥ x = 0 := (spec _).mpr ⟨_,(hz i).1,rfl⟩
  have aux := hl x k
  refine ⟨?_,?_⟩
  · by_cases h : x ∘ e = 0
    · exact Or.inr h
    exact Or.inl ⟨fun j ↦ (hz i).2 (e j), (ker _).mpr (by simpa [Function.comp_def] using! k), h⟩
  rw [ev]
  have diff := faithful (L x - Z i) (by rw [mulVec_sub,aux.1,(hz i).1,sub_self])
    (by change L x ∘ Sum.inl - x = 0; rw [aux.2,sub_self])
  change F (L x) = F (Z i)
  rw [← sub_eq_zero, ← map_sub]
  simp [F,diff]

end ProjectSide

section TraceSide

open Finset
open private coupleArmMenus_aux_split from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

variable {U V J ι : Type} [Fintype U] [Fintype V] [Fintype J] [AddCommGroup G]

private theorem fractionalPackingOfWords_aux_pin
    {A : Matrix (Fin m) (U ⊕ V) ℤ} (tu : TU A) (F : Set V) :
    ∃ (r : ℕ) (B : Matrix (Fin r) (U ⊕ V) ℤ), TU B ∧ ∀ x, B *ᵥ x = 0 ↔
      A *ᵥ x = 0 ∧ ∀ j ∈ F, x (.inr j) = 0 := by
  let M : Matrix F (U ⊕ V) ℤ := Matrix.of fun i ↦ Pi.single (.inr i.val) 1
  have ht : TU (A.fromRows M) := tu.fromRows_unitlike (fun _ i ↦ ⟨.inr i.val,1,rfl⟩)
  let e := Fintype.equivFin (Fin m ⊕ F)
  refine ⟨_,(A.fromRows M).submatrix e.symm id,ht.submatrix _ _,fun x ↦ ?_⟩
  have eq : (A.fromRows M).submatrix e.symm id *ᵥ x = 0 ↔ A.fromRows M *ᵥ x = 0 :=
    ⟨fun h ↦ funext fun i ↦ by
      have h' : ((A.fromRows M) *ᵥ x) (e.symm (e i)) = 0 := congrFun h (e i)
      simpa using h', fun h ↦ funext fun i ↦ congrFun h (e.symm i)⟩
  rw [eq]
  have read (i : F) : ((A.fromRows M) *ᵥ x) (.inr i) = x (.inr i.val) := by
    change Pi.single (.inr i.val) (1 : ℤ) ⬝ᵥ x = _
    simp
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (.inl i),
      fun j hj ↦ (read ⟨j,hj⟩).symm.trans (congrFun h _)⟩
  rintro ⟨h,z⟩
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr i => exact (read i).trans (z _ i.property)

private def fractionalPackingOfWords_aux_relation (A : Matrix (Fin m) (U ⊕ V) ℤ)
    (label : (U ⊕ V → ℤ) →+ G) (read : (U ⊕ V → ℤ) →+ (ι → ℤ))
    (s : ι → ℤ) (a : G) : Prop :=
  ∃ z, A *ᵥ z = 0 ∧ Binary (z ∘ Sum.inl) ∧ read z = s ∧ label z = a

private theorem fractionalPackingOfWords_aux_motion
    {A : Matrix (Fin m) (U ⊕ V) ℤ} (tu : TU A)
    (label : (U ⊕ V → ℤ) →+ G) (read : (U ⊕ V → ℤ) →+ (ι → ℤ))
    (coord : ∀ i, ∃ j, ∀ z, |read z i| = |z j|)
    (unique : ∀ z, A *ᵥ z = 0 → (∀ j, |z j| ≤ 1) → 0 ≤ read z →
      ∀ i k, read z i = 1 → read z k = 1 → i = k) :
    fractionalPackingOfWords_aux_moves (fractionalPackingOfWords_aux_relation A label read) := by
  refine ⟨⟨0,mulVec_zero _,fun _ ↦ Or.inl rfl,map_zero _,map_zero _⟩,?_⟩
  rintro _ _ _ _ ⟨x,hx,bx,rfl,rfl⟩ ⟨y,hy,by',rfl,rfl⟩
  obtain ⟨r,v,ker,unit,total,mass,_⟩ := coupleArmMenus_aux_split tu
    (x := y-x) (by rw [mulVec_sub,hx,hy,sub_zero])
  have nn (le : read x ≤ read y) (j) (i) : 0 ≤ read (v j) i := by
    obtain ⟨a,ha⟩ := coord i
    have eq : ∑ k, read (v k) i = ∑ k, |read (v k) i| := by
      rw [← Finset.sum_apply,← map_sum,total]
      simp_rw [ha, mass]
      rw [← ha, map_sub, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (le i))]
    have h := (sum_eq_sum_iff_of_le (s := univ) (fun k _ ↦ le_abs_self (read (v k) i))).mp eq
    exact le_trans (abs_nonneg _) (h j (mem_univ _)).ge
  refine ⟨r,fun j ↦ read (v j),fun j ↦ label (v j),
    by rw [← map_sum,total,map_sub],by rw [← map_sum,total,map_sub],
    fun j i ↦ ?_,fun le j ↦ unique _ (ker j) (unit j) (nn le j),nn,?_⟩
  · obtain ⟨a,ha⟩ := coord i
    exact (ha _).trans_le (unit j a)
  intro S
  have k : A *ᵥ (∑ j ∈ S, v j) = 0 := by rw [mulVec_sum]; exact sum_eq_zero fun j _ ↦ ker j
  have bit (i : U) :
      ((x + ∑ j ∈ S, v j) (.inl i) = 0 ∨ (x + ∑ j ∈ S, v j) (.inl i) = 1) ∧
      ((y - ∑ j ∈ S, v j) (.inl i) = 0 ∨ (y - ∑ j ∈ S, v j) (.inl i) = 1) := by
    let a : U ⊕ V := .inl i
    have e := sum_add_sum_compl S (fun j ↦ v j a)
    have ve : ∑ j, v j a = (y-x) a := by rw [← Finset.sum_apply,total]
    rw [ve] at e
    have h := (add_le_add (abs_sum_le_sum_abs (fun j ↦ v j a) S)
      (abs_sum_le_sum_abs (fun j ↦ v j a) Sᶜ)).trans_eq
      ((sum_add_sum_compl S _).trans (mass a))
    have hx : x a = 0 ∨ x a = 1 := bx i
    have hy : y a = 0 ∨ y a = 1 := by' i
    simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply,abs_eq_max_neg,a] at e h hx hy ⊢
    omega
  rw [← map_sum,← map_sum,← map_add,← map_add,← map_sub,← map_sub]
  exact ⟨⟨_,by rw [mulVec_add,hx,k,add_zero],fun i ↦ (bit i).1,rfl,rfl⟩,
    ⟨_,by rw [mulVec_sub,hy,k,sub_zero],fun i ↦ (bit i).2,rfl,rfl⟩⟩

end TraceSide

section Axes

open Finset StableBoxApp

variable {d : ℕ}

/-- All nonzero entries of a separator root are units and no two have
the same sign. -/
private theorem fractionalPackingOfWords_aux_distinct
    (arity : d = 0 ∨ d = 1 ∨ d = 3) {t : Fin d → ℤ}
    (small : ∀ i, |t i| ≤ 1) (balanced : d = 3 → ∑ i, t i = 0)
    {i j : Fin d} (ne : i ≠ j) (same : t i = t j) : t i = 0 := by
  rcases arity with rfl|rfl|rfl
  · exact Fin.elim0 i
  · exact (ne (Subsingleton.elim _ _)).elim
  have a := abs_le.mp (small 0)
  have b := abs_le.mp (small 1)
  have c := abs_le.mp (small 2)
  have h := balanced rfl
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> fin_cases j <;> simp at ne same ⊢ <;> omega

/-- Delete one redundant coordinate in rank two. The remaining nonzero
entries of a diagonal trace can all be read with the same sign. -/
private theorem fractionalPackingOfWords_aux_axes
    (arity : d = 0 ∨ d = 1 ∨ d = 3) (v : Fin d → ℤ) :
    ∃ (B : Finset (Fin d)) (ε : ℤˣ),
      (∀ i ∈ B, (ε : ℤ) * v i = |v i| ∧ v i ≠ 0) ∧
      (∀ t : Fin d → ℤ, (d = 3 → ∑ i, t i = 0) → (∀ i, v i = 0 → t i = 0) →
        (∀ i ∈ B, t i = 0) → t = 0) := by
  have chooseSign : ∃ ε : ℤˣ, d ≠ 3 → ∀ i, 0 ≤ (ε : ℤ) * v i := by
    rcases arity with rfl|rfl|rfl
    · exact ⟨1,fun _ i ↦ Fin.elim0 i⟩
    · by_cases h : 0 ≤ v 0
      · exact ⟨1,fun _ i ↦ by rw [Subsingleton.elim i 0]; simpa⟩
      exact ⟨-1,fun _ i ↦ by rw [Subsingleton.elim i 0]; simp; omega⟩
    exact ⟨1,fun h ↦ (h rfl).elim⟩
  obtain ⟨ε,he⟩ : ∃ ε : ℤˣ, ∀ i j, (ε : ℤ) * v i < 0 → (ε : ℤ) * v j < 0 →
      i = j ∧ d = 3 := by
    by_cases h : d = 3
    · subst d
      by_cases neg : ∃ i j, i ≠ j ∧ v i < 0 ∧ v j < 0
      · obtain ⟨i,j,ne,hi,hj⟩ := neg
        refine ⟨-1,fun a b ha hb ↦ ⟨?_,rfl⟩⟩
        simp at ha hb
        have ai : a ≠ i := fun e ↦ (by rw [e] at ha; omega)
        have aj : a ≠ j := fun e ↦ (by rw [e] at ha; omega)
        have bi : b ≠ i := fun e ↦ (by rw [e] at hb; omega)
        have bj : b ≠ j := fun e ↦ (by rw [e] at hb; omega)
        omega
      exact ⟨1,fun i j hi hj ↦ ⟨Classical.byContradiction fun hn ↦
        neg ⟨i,j,hn,by simpa using hi,by simpa using hj⟩,rfl⟩⟩
    obtain ⟨ε,hε⟩ := chooseSign
    exact ⟨ε,fun i _ hi _ ↦ (hi.not_ge (hε h i)).elim⟩
  refine ⟨univ.filter (fun i ↦ 0 < (ε : ℤ) * v i), ε, fun i hi ↦ ?_, ?_⟩
  · have pos := (mem_filter.mp hi).2
    rcases Int.units_eq_one_or ε with rfl|rfl <;> simp [abs_eq_max_neg] at pos ⊢ <;> omega
  intro t bal off zero
  have neg (i) (h : t i ≠ 0) : (ε : ℤ) * v i < 0 := by
    have nz : v i ≠ 0 := fun a ↦ h (off i a)
    exact lt_of_le_of_ne (le_of_not_gt fun p ↦ h (zero _ (mem_filter.mpr ⟨mem_univ _,p⟩)))
      (mul_ne_zero ε.ne_zero nz)
  funext i
  by_contra nz
  obtain ⟨_,hd⟩ := he i i (neg _ nz) (neg _ nz)
  have h := bal hd
  rw [sum_eq_single_of_mem i (mem_univ _)] at h
  · exact nz h
  intro j _ ne
  by_contra h
  exact ne (he _ _ (neg _ h) (neg _ nz)).1

private def fractionalPackingOfWords_aux_readAxes (B : Finset (Fin d)) (ε : ℤˣ) :
    (Fin d → ℤ) →+ (B → ℤ) where
  toFun t i := (ε : ℤ) * t i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

end Axes

section FixedTrace

open Finset StableBoxApp
open private coupleHighRequests_aux_bound from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

variable {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
  {d : ℕ} {A : Matrix (Fin m) (U ⊕ V) ℤ}

open Shared.Gain in
/-- Fixed-trace rounding, with no bound required on the other traces. -/
private theorem fractionalPackingOfWords_aux_round
    (tu : TU A) (z : I → U ⊕ V → ℤ) (w : I → ℝ) (ker : ∀ i, A *ᵥ z i = 0)
    (box : ∀ e : U, (∑ i, w i * (z i (.inl e) : ℝ)) ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin d → V) (t : Fin d → ℤ)
    (exactTrace : ∀ j, ∑ i, w i * (z i (.inr (σ j)) : ℝ) = (t j : ℝ)) :
    ∃ y, A *ᵥ y = 0 ∧ Binary (y ∘ Sum.inl) ∧ (fun i ↦ y (.inr (σ i))) = t := by
  let e := Fintype.equivFin (U ⊕ V)
  let M := A.submatrix id e.symm
  obtain ⟨r,f,full,span⟩ := Shared.Cap.exists_presentation_submatrix M
  let B := M.submatrix f id
  have k (i) : B *ᵥ (z i ∘ e.symm) = 0 := by
    have hz : M *ᵥ (z i ∘ e.symm) = 0 := by
      unfold M
      rw [submatrix_mulVec_equiv]
      simpa [Function.comp_def] using ker i
    exact funext fun j ↦ congrFun hz (f j)
  let x := ∑ i, w i • realGain (z i ∘ e.symm)
  have entry (j) : x (e j) = ∑ i, w i * (z i j : ℝ) := by simp [x,realGain]
  have hx : realMatrix B *ᵥ x = 0 := by
    unfold x
    rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ by
      rw [mulVec_smul,real_image,k]
      ext
      simp [realGain]
  have ht : TU B := (tu.submatrix id e.symm).submatrix f id
  obtain ⟨y,hy,close⟩ := round_kernel ht full x hx
  have hM : M *ᵥ y = 0 := int_combined_kernel_mono (span.ge.trans le_sup_left) hy hy
  unfold M at hM
  rw [submatrix_mulVec_equiv] at hM
  refine ⟨y ∘ e,hM,fun i ↦ ?_,?_⟩
  · have h := close (e (.inl i))
    rw [entry,abs_lt] at h
    have hi := box i
    have one : -1 < (y (e (.inl i)) : ℝ) ∧ (y (e (.inl i)) : ℝ) < 2 := by
      constructor <;> linarith [hi.1,hi.2]
    have one : -1 < y (e (.inl i)) ∧ y (e (.inl i)) < 2 := by exact_mod_cast one
    change y (e (.inl i)) = 0 ∨ y (e (.inl i)) = 1
    omega
  funext i
  have h := close (e (.inr (σ i)))
  rw [entry,exactTrace] at h
  have h : |t i - y (e (.inr (σ i)))| < 1 := by exact_mod_cast h
  change y (e (.inr (σ i))) = t i
  have := abs_lt.mp h
  omega

/-- Two high roots suffice to cover the active coordinates. Weighting
one twice as heavily prevents cancellation on their common support. -/
private theorem fractionalPackingOfWords_aux_diagonal
    (tu : TU A) (σ : Fin d → V) (arity : d = 0 ∨ d = 1 ∨ d = 3)
    (H : (Fin d → ℤ) → Prop) (k : ℕ) (pos : 0 < k)
    (high : ∀ t, H t → IsRoot t ∧ ∃ x, A *ᵥ x = 0 ∧ Binary (x ∘ Sum.inl) ∧
      (fun i ↦ x (.inr (σ i))) = (3*k) • t) :
    ∃ y, A *ᵥ y = 0 ∧ Binary (y ∘ Sum.inl) ∧
      (∀ i, y (.inr (σ i)) ≠ 0 → (k : ℤ) ≤ |y (.inr (σ i))|) ∧
      ∀ t, H t → ∀ i, y (.inr (σ i)) = 0 → t i = 0 := by
  by_cases any : ∃ t, H t
  case neg =>
    exact ⟨0,mulVec_zero _,fun _ ↦ Or.inl rfl,fun _ h ↦ (h rfl).elim,
      fun t h ↦ (any ⟨t,h⟩).elim⟩
  obtain ⟨t,ht⟩ := any
  obtain ⟨root,x,hx,bx,tx⟩ := high t ht
  have support (i j) (ne : i ≠ j) (hi : t i = 0) (hj : t j = 0) : False := by
    rcases root with ⟨rfl,_,_,_⟩|⟨hd,a,b,ab,rfl⟩
    · exact ne (Subsingleton.elim _ _)
    have off (s) (hs : (signedUnit a 1 - signedUnit b 1) s = 0) : s ≠ a ∧ s ≠ b := by
      constructor <;> rintro rfl <;> simp [signedUnit,ab,ab.symm] at hs
    have := off i hi
    have := off j hj
    omega
  obtain ⟨s,hs,covers⟩ : ∃ s, H s ∧ ∀ u, H u → ∀ i, t i = 0 → s i = 0 → u i = 0 := by
    by_cases h : ∀ u, H u → ∀ i, t i = 0 → u i = 0
    · exact ⟨t,ht,fun u hu i hi _ ↦ h u hu i hi⟩
    push Not at h
    obtain ⟨s,hs,i,hi,nz⟩ := h
    exact ⟨s,hs,fun _ _ j hj he ↦
      (nz ((show i = j from Classical.byContradiction fun h ↦ support i j h hi hj).symm ▸ he)).elim⟩
  obtain ⟨rs,z,hz,bz,tz⟩ := high s hs
  let v := fun i ↦ (k : ℤ) * (2 * t i + s i)
  obtain ⟨y,hy,by',ty⟩ := fractionalPackingOfWords_aux_round tu
    (fun a : Bool ↦ if a then x else z) (fun a ↦ if a then 2/3 else 1/3)
    (by intro a; cases a <;> assumption) (fun i ↦ by
      have hx : x (.inl i) = 0 ∨ x (.inl i) = 1 := bx i
      have hz : z (.inl i) = 0 ∨ z (.inl i) = 1 := bz i
      rcases hx with hx|hx <;> rcases hz with hz|hz <;>
        norm_num [Fintype.sum_bool,hx,hz,Set.mem_Icc]) σ v (fun i ↦ by
      simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
        show x (.inr (σ i)) = _ from congrFun tx i,
        show z (.inr (σ i)) = _ from congrFun tz i,v,Pi.smul_apply,nsmul_eq_mul]
      push_cast
      ring)
  refine ⟨y,hy,by',?_,?_⟩
  · intro i
    rw [show y (.inr (σ i)) = v i from congrFun ty i]
    unfold v
    intro nz
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs (right_ne_zero_of_mul nz))
  intro u hu i h
  have he := (congrFun ty i).symm.trans h
  have zero := (mul_eq_zero.mp he).resolve_left (by exact_mod_cast pos.ne')
  have b := abs_le.mp (coupleHighRequests_aux_bound (Or.inr rs) i)
  exact covers u hu i (by omega) (by omega)

end FixedTrace

section Matching

open Finset tuSystemsOnSubtrees_aux_data
open private tuSystemsOnSubtrees_aux_pt tuSystemsOnSubtrees_aux_D
  tuSystemsOnSubtrees_aux_sep tuSystemsOnSubtrees_aux_take tuSystemsOnSubtrees_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

variable {b l : ℕ} {T : Matrix (Fin m) (Fin n) ℤ} {S : SignedSumTree n b l}

private theorem fractionalPackingOfWords_aux_constant {d : ℕ}
    (arity : d = 0 ∨ d = 1 ∨ d = 3) (x y : Fin d → ℤ) (ε : ℤ)
    (h : ∀ i, (if d = 1 then x i else x (SignedGraph.next (SignedGraph.next i)) - x i) =
      ε * (if d = 1 then y i else y (SignedGraph.next (SignedGraph.next i)) - y i)) :
    ∃ a : ℤ, (d ≠ 3 → a = 0) ∧ ∀ i, x i - a = ε * y i := by
  rcases arity with rfl|rfl|rfl
  · exact ⟨0,fun _ ↦ rfl,fun i ↦ Fin.elim0 i⟩
  · exact ⟨0,fun _ ↦ rfl,fun i ↦ by simpa using h i⟩
  refine ⟨x 0 - ε * y 0,fun ne ↦ (ne rfl).elim,?_⟩
  have h₁ : x 0 - x 1 = ε * (y 0 - y 1) := h 1
  have h₂ : x 2 - x 0 = ε * (y 2 - y 0) := h 0
  rw [mul_sub] at h₁ h₂
  intro i
  fin_cases i <;> simp <;> omega

/-- Matching traces give matching values after subtracting an independent
constant on each internal virtual triangle. Real entries and all boundary
copies are unchanged. -/
private theorem fractionalPackingOfWords_aux_adjust (hs : S.Valid T) (B : Set (Fin b))
    (y : ∀ u, Fin (S.cols u) → ℤ) (ker : ∀ u ∈ B, S.A u *ᵥ y u = 0)
    (agree : ∀ j, S.tree.parent j ∈ B → S.tree.child j ∈ B → ∀ i,
      S.edgeTrace y j false i = S.sign j i * S.edgeTrace y j true i) :
    ∃ z : ∀ u, Fin (S.cols u) → ℤ, (∀ u ∈ B, S.A u *ᵥ z u = 0) ∧
      (∀ e, z (S.real e).1 (S.real e).2 = y (S.real e).1 (S.real e).2) ∧
      (∀ j, S.tree.parent j ∈ B → S.tree.child j ∈ B → ∀ i,
        S.trace z j false i = S.sign j i * S.trace z j true i) ∧
      ∀ j, ¬ (S.tree.parent j ∈ B ∧ S.tree.child j ∈ B) → ∀ s, S.trace z j s = S.trace y j s := by
  have fixEdge (j) : ∃ a : ℤ, (S.size j ≠ 3 → a = 0) ∧
      (¬ (S.tree.parent j ∈ B ∧ S.tree.child j ∈ B) → a = 0) ∧
      (S.tree.parent j ∈ B → S.tree.child j ∈ B → ∀ i,
        S.trace y j false i - a = S.sign j i * S.trace y j true i) := by
    by_cases h : S.tree.parent j ∈ B ∧ S.tree.child j ∈ B
    · obtain ⟨ε,_,e⟩ := hs.2.2.2.2.1 j
      obtain ⟨a,h₁,h₂⟩ := fractionalPackingOfWords_aux_constant (S.arity j)
        (S.trace y j false) (S.trace y j true) ε (fun i ↦ by
          rw [← e i]
          exact agree j h.1 h.2 i)
      exact ⟨a,h₁,fun hn ↦ (hn h).elim,fun _ _ i ↦ by rw [e]; exact h₂ i⟩
    exact ⟨0,fun _ ↦ rfl,fun _ ↦ rfl,fun p q ↦ (h ⟨p,q⟩).elim⟩
  choose a small off valid using fixEdge
  let W (j : Fin l) := fun i ↦ if i ∈ tuSystemsOnSubtrees_aux_D S (j,false) then a j else 0
  let z := fun u ↦ y u - ∑ j, tuSystemsOnSubtrees_aux_take (S := S) (W j) u
  have kr (j u) : S.A u *ᵥ tuSystemsOnSubtrees_aux_take (W j) u = 0 := by
    by_cases h : S.size j = 3
    · exact tuSystemsOnSubtrees_aux_kernel hs (j,false) h (a j) u
    have zero : tuSystemsOnSubtrees_aux_take (W j) u = 0 := by
      ext; simp [tuSystemsOnSubtrees_aux_take,W,small j h]
    rw [zero,mulVec_zero]
  have aux (j s i k) (ne : (j,s) ≠ (k,false)) :
      W k (tuSystemsOnSubtrees_aux_pt S (j,s) i) = 0 :=
    ite_eq_right fun h ↦ Set.disjoint_left.mp (tuSystemsOnSubtrees_aux_sep ne)
      (Set.mem_range_self i) h
  have first (j i) : S.trace z j false i = S.trace y j false i - a j := by
    change z _ (S.copy j false i) = y _ (S.copy j false i) - a j
    simp only [z, Pi.sub_apply,Finset.sum_apply]
    congr 1
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact ite_eq_left (Set.mem_range_self i)
    exact fun k _ ne ↦ aux j false i k (by simp [Ne.symm ne])
  have second (j i) : S.trace z j true i = S.trace y j true i := by
    change z _ (S.copy j true i) = y _ (S.copy j true i)
    simp only [z, Pi.sub_apply,Finset.sum_apply]
    exact sub_eq_self.mpr (sum_eq_zero fun k _ ↦ aux j true i k (by simp))
  refine ⟨z,fun u hu ↦ ?_,fun e ↦ ?_,fun j hp hc i ↦ ?_,fun j h s ↦ ?_⟩
  · unfold z
    rw [mulVec_sub,ker u hu,mulVec_sum,sum_eq_zero (fun j _ ↦ kr j u),sub_zero]
  · simp only [z,Pi.sub_apply,Finset.sum_apply]
    apply sub_eq_self.mpr
    apply sum_eq_zero
    intro j _
    change W j (S.real e) = 0
    apply ite_eq_right
    rintro ⟨i,hi⟩
    cases S.placement.1 (a₁ := Sum.inr ⟨j,false,i⟩) (a₂ := Sum.inl e) hi
  · rw [first,second,valid j hp hc]
  funext i
  cases s
  · rw [first,off j h,sub_zero]
  exact second j i

theorem fractionalPackingOfWords_aux_matched
    {B : Set (Fin b)} {x : S.Coordinates B → ℤ} (hx : S.Coupled B x) :
    ∃ y : ∀ u, Fin (S.cols u) → ℤ, (∀ u ∈ B, S.A u *ᵥ y u = 0) ∧
      (∀ e : {e // (S.real e).1 ∈ B}, y (S.real e).1 (S.real e).2 = x (.inl e)) ∧
      (∀ j, S.tree.parent j ∈ B → S.tree.child j ∈ B → ∀ i,
        S.edgeTrace y j false i = S.sign j i * S.edgeTrace y j true i) ∧
      (∀ j : {j // S.tree.parent j ∈ B ∨ S.tree.child j ∈ B}, ∀ i,
        x (.inr ⟨j,i⟩) = if S.tree.parent j.val ∈ B then S.edgeTrace y j.val false i
          else S.edgeTrace y j.val true i) := by
  obtain ⟨y,ker,real,tr⟩ := hx
  refine ⟨y,ker,real,fun j p q i ↦ ?_,fun j i ↦ ?_⟩
  · obtain ⟨a,b⟩ := tr ⟨j,Or.inl p⟩ i
    simpa [p] using (a p).symm.trans (b q)
  by_cases hp : S.tree.parent j.val ∈ B
  · rw [ite_eq_left hp]; exact (tr j i).1 hp
  simpa [hp] using (tr j i).2 (j.property.resolve_left hp)

theorem fractionalPackingOfWords_aux_whole (hs : S.Valid T)
    {x : S.Coordinates Set.univ → ℤ} (hx : S.Coupled Set.univ x) :
    T *ᵥ (fun i ↦ x (.inl ⟨i,Set.mem_univ _⟩)) = 0 := by
  obtain ⟨y,ker,real,agree,_⟩ := fractionalPackingOfWords_aux_matched hx
  obtain ⟨z,k,e,a,_⟩ := fractionalPackingOfWords_aux_adjust hs _ y ker agree
  refine (hs.2.2.2.2.2.1 _).mpr ⟨z,fun u ↦ k _ (Set.mem_univ _),
    fun i ↦ (e i).trans (real ⟨i,Set.mem_univ _⟩),
    fun j ↦ a _ (Set.mem_univ _) (Set.mem_univ _)⟩

end Matching

section Boundary

open Finset StableBoxApp
open private coupleArmMenus_aux_split from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

variable {b l : ℕ} {T : Matrix (Fin m) (Fin n) ℤ} {S : SignedSumTree n b l}
    {j : Fin l} {s : Bool}

abbrev fractionalPackingOfWords_aux_vector (S : SignedSumTree n b l)
    (j : Fin l) (s : Bool) := S.Coordinates (S.subtree j s) → ℤ

private def fractionalPackingOfWords_aux_boundary (S : SignedSumTree n b l)
    (j : Fin l) (s : Bool) (i : Fin (S.size j)) :
    Σ e : {e // S.tree.parent e ∈ S.subtree j s ∨ S.tree.child e ∈ S.subtree j s},
      Fin (S.size e.val) :=
  ⟨⟨j,by cases s
         · exact Or.inl (S.tree.outside j)
         · exact Or.inr (S.tree.inside j)⟩,i⟩

def fractionalPackingOfWords_aux_trace (S : SignedSumTree n b l) (j : Fin l)
    (s : Bool) : fractionalPackingOfWords_aux_vector S j s →+ (Fin (S.size j) → ℤ) where
  toFun x i := (if s then S.sign j i else 1) * x (.inr (fractionalPackingOfWords_aux_boundary S j s i))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

def fractionalPackingOfWords_aux_label [AddCommGroup G]
    (S : SignedSumTree n b l) (j : Fin l) (s : Bool) (γ : Fin n → G) :
    fractionalPackingOfWords_aux_vector S j s →+ G where
  toFun x := ∑ e : S.shore j s, x (.inl e) • γ e.val
  map_zero' := by simp
  map_add' := by intros; simp [add_smul,sum_add_distrib]

private theorem fractionalPackingOfWords_aux_abs (hs : S.Valid T) (s : Bool)
    (x : fractionalPackingOfWords_aux_vector S j s) (i) :
    |fractionalPackingOfWords_aux_trace S j s x i| =
      |x (.inr (fractionalPackingOfWords_aux_boundary S j s i))| := by
  obtain ⟨ε,hε,sign⟩ := hs.2.2.2.2.1 j
  rcases hε with rfl|rfl <;> cases s <;> simp [fractionalPackingOfWords_aux_trace,sign]

private theorem fractionalPackingOfWords_aux_local
    {x : fractionalPackingOfWords_aux_vector S j s} (hx : S.Coupled (S.subtree j s) x) :
    ∃ y : ∀ u, Fin (S.cols u) → ℤ,
      (∀ u ∈ S.subtree j s, S.A u *ᵥ y u = 0) ∧
      (∀ e : S.shore j s, y (S.real e).1 (S.real e).2 = x (.inl e)) ∧
      (∀ k, S.tree.parent k ∈ S.subtree j s → S.tree.child k ∈ S.subtree j s → ∀ i,
        S.edgeTrace y k false i = S.sign k i * S.edgeTrace y k true i) ∧
      ∀ i, x (.inr (fractionalPackingOfWords_aux_boundary S j s i)) = S.edgeTrace y j s i := by
  obtain ⟨y,k,r,a,e⟩ := fractionalPackingOfWords_aux_matched hx
  refine ⟨y,k,r,a,fun i ↦ ?_⟩
  unfold fractionalPackingOfWords_aux_boundary
  rw [e]
  cases s <;> simp [SumTree.subtree,S.tree.outside]

/-- A side supported on its separators has even boundary trace. Reduce
matching values modulo two and apply Corollary 6.5 at the boundary. -/
private theorem fractionalPackingOfWords_aux_even (hs : S.Valid T)
    {x : fractionalPackingOfWords_aux_vector S j s} (hx : S.Coupled (S.subtree j s) x)
    (empty : x ∘ Sum.inl = 0) (i : Fin (S.size j)) :
    (2 : ℤ) ∣ x (.inr (fractionalPackingOfWords_aux_boundary S j s i)) := by
  obtain ⟨y,k,r,a,e⟩ := fractionalPackingOfWords_aux_local hx
  obtain ⟨z,kz,rz,az,bz⟩ := fractionalPackingOfWords_aux_adjust hs _ y k a
  let w : ∀ u, Fin (S.cols u) → ZMod 2 := fun u i ↦ z u i
  have side : S.SideCycle j s 0 (S.trace w j s) := by
    refine ⟨w,⟨fun u hu ↦ ?_,fun e he ↦ ?_,fun m p q ↦ ?_⟩,rfl⟩
    · rw [← (hs.2.2.2.2.2.2 u).2.1]
      change (S.A u).map (Int.castRingHom (ZMod 2)) *ᵥ w u = 0
      have h := (Int.castRingHom (ZMod 2)).map_mulVec (S.A u) (z u)
      funext a
      simpa [kz u hu] using! (h a).symm
    · change (z (S.real e).1 (S.real e).2 : ZMod 2) = 0
      have h₀ : z (S.real e).1 (S.real e).2 = 0 :=
        (rz e).trans ((r ⟨e,he⟩).trans (congrFun empty _))
      rw [h₀,Int.cast_zero]
    funext t
    change ((S.trace z m false t : ℤ) : ZMod 2) = ((S.trace z m true t : ℤ) : ZMod 2)
    obtain ⟨ε,hε,sign⟩ := hs.2.2.2.2.1 m
    rw [az m p q t,sign]
    rcases hε with rfl|rfl <;> simp [ZMod.neg_eq_self_mod_two]
  have line := ((sidesOfSumTree S.toSumTree _ hs.2.1 hs.1.1 j).2.1 s).2 _ |>.mp side
  have notBoth : ¬ (S.tree.parent j ∈ S.subtree j s ∧ S.tree.child j ∈ S.subtree j s) := by
    cases s <;> simp [SumTree.subtree,S.tree.outside,S.tree.inside]
  rw [e, SignedSumTree.edgeTrace, ← bz j notBoth s]
  suffices h : ((if S.size j = 1 then S.trace z j s i else
      S.trace z j s (SignedGraph.next (SignedGraph.next i)) - S.trace z j s i : ℤ) : ZMod 2) = 0 by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  have cast (i) : ((S.trace z j s i : ℤ) : ZMod 2) = S.trace w j s i := rfl
  unfold SumTree.separatorLine at line
  by_cases h : S.size j = 3
  · rw [ite_eq_left h,Submodule.mem_span_singleton] at line
    obtain ⟨a,ha⟩ := line
    rw [ite_eq_right (by omega : S.size j ≠ 1),Int.cast_sub,cast,cast,← ha]
    simp
  rw [ite_eq_right h,Submodule.mem_bot] at line
  split <;> simp only [Int.cast_sub,cast,line,Pi.zero_apply,sub_zero]

private theorem fractionalPackingOfWords_aux_faithful (tu : TU T) (hs : S.Valid T)
    {x : fractionalPackingOfWords_aux_vector S j s} (hx : S.Coupled (S.subtree j s) x)
    (empty : x ∘ Sum.inl = 0) : fractionalPackingOfWords_aux_trace S j s x = 0 := by
  obtain ⟨_,_,ht,ker⟩ := tuSystemsOnSubtrees T tu S hs _ (Or.inr ⟨j,s,rfl⟩)
  obtain ⟨r,z,k,unit,total,_,box⟩ := coupleArmMenus_aux_split ht ((ker _).mpr hx)
  rw [← total,map_sum]
  apply sum_eq_zero
  intro a _
  have zero : z a ∘ Sum.inl = 0 := by
    funext e
    have h := box a (.inl e)
    rw [show x (.inl e) = 0 from congrFun empty _,min_self,max_self] at h
    exact le_antisymm h.2 h.1
  funext i
  have even := fractionalPackingOfWords_aux_even hs ((ker _).mp (k a)) zero i
  have bound := abs_le.mp (unit a (.inr (fractionalPackingOfWords_aux_boundary S j s i)))
  have eq : z a (.inr (fractionalPackingOfWords_aux_boundary S j s i)) = 0 := by omega
  simp [fractionalPackingOfWords_aux_trace,eq]

end Boundary

section WholeTree

open Finset StableBoxApp
open private coupleArmMenus_aux_split from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

variable {b l : ℕ} {T : Matrix (Fin m) (Fin n) ℤ} {S : SignedSumTree n b l}

abbrev fractionalPackingOfWords_aux_full (S : SignedSumTree n b l) :=
  S.Coordinates Set.univ → ℤ

def fractionalPackingOfWords_aux_real (S : SignedSumTree n b l)
    (x : fractionalPackingOfWords_aux_full S) : Fin n → ℤ :=
  fun i ↦ x (.inl ⟨i,Set.mem_univ _⟩)

def fractionalPackingOfWords_aux_at (S : SignedSumTree n b l) (j : Fin l)
    (x : fractionalPackingOfWords_aux_full S) : Fin (S.size j) → ℤ :=
  fun i ↦ x (.inr ⟨⟨j,Or.inl (Set.mem_univ _)⟩,i⟩)

private theorem fractionalPackingOfWords_aux_assemble
    (y : ∀ u, Fin (S.cols u) → ℤ) (ker : ∀ u, S.A u *ᵥ y u = 0)
    (agree : ∀ j i, S.edgeTrace y j false i = S.sign j i * S.edgeTrace y j true i) :
    ∃ x : fractionalPackingOfWords_aux_full S, S.Coupled Set.univ x ∧
      (∀ e, fractionalPackingOfWords_aux_real S x e = y (S.real e).1 (S.real e).2) ∧
      ∀ j, fractionalPackingOfWords_aux_at S j x = S.edgeTrace y j false := by
  refine ⟨Sum.elim (fun e ↦ y (S.real e).1 (S.real e).2)
    (fun a ↦ S.edgeTrace y a.1.val false a.2),
    ⟨y,fun u _ ↦ ker u,fun _ ↦ rfl,fun j i ↦ ⟨fun _ ↦ rfl,fun _ ↦ ?_⟩⟩,
    fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [ite_eq_left (Set.mem_univ _)]
  exact agree _ _

private theorem fractionalPackingOfWords_aux_lift (hs : S.Valid T) {x : Fin n → ℤ}
    (hx : T *ᵥ x = 0) :
    ∃ y : fractionalPackingOfWords_aux_full S, S.Coupled Set.univ y ∧
      fractionalPackingOfWords_aux_real S y = x := by
  obtain ⟨z,k,e,a⟩ := (hs.2.2.2.2.2.1 x).mp hx
  have matchEdge (j i) : S.edgeTrace z j false i = S.sign j i * S.edgeTrace z j true i := by
    obtain ⟨ε,_,sign⟩ := hs.2.2.2.2.1 j
    simp only [SignedSumTree.edgeTrace,a,sign]
    split <;> ring
  obtain ⟨y,hy,he,_⟩ := fractionalPackingOfWords_aux_assemble z k matchEdge
  exact ⟨_,hy,funext fun i ↦ (he i).trans (e i)⟩

private theorem fractionalPackingOfWords_aux_fullSystem (tu : TU T) (hs : S.Valid T) :
    ∃ r : ℕ, ∃ A : Matrix (Fin r) (S.Coordinates Set.univ) ℤ, TU A ∧
      ∀ x, A *ᵥ x = 0 ↔ S.Coupled Set.univ x := by
  have h := tuSystemsOnSubtrees T tu S hs _ (Or.inl rfl)
  have eq : (fun e : Fin n ↦ Classical.propDecidable ((S.real e).1 ∈ (Set.univ : Set (Fin b)))) =
      (fun e : Fin n ↦ Set.decidableUniv (S.real e).1) := Subsingleton.elim _ _
  rw [eq] at h
  obtain ⟨r,A,t,k⟩ := h
  refine ⟨r,A,t,fun i ↦ ?_⟩
  convert! k i using 3

/-- With every trace retained, take a conformal unit summand meeting a
real coordinate. Circuit minimality forces its full real projection. -/
theorem fractionalPackingOfWords_aux_unitLift (tu : TU T) (hs : S.Valid T)
    {x : Fin n → ℤ} (hx : PositiveCircuit T x) :
    ∃ y : fractionalPackingOfWords_aux_full S, S.Coupled Set.univ y ∧
      fractionalPackingOfWords_aux_real S y = x ∧ ∀ a, |y a| ≤ 1 := by
  obtain ⟨z,hz,real⟩ := fractionalPackingOfWords_aux_lift hs hx.1.2.1
  obtain ⟨_,_,ht,ker⟩ := fractionalPackingOfWords_aux_fullSystem tu hs
  obtain ⟨r,v,k,unit,total,_,box⟩ := coupleArmMenus_aux_split ht ((ker _).mpr hz)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.1.2.2
  have nz : ∑ j, fractionalPackingOfWords_aux_real S (v j) i ≠ 0 := by
    unfold fractionalPackingOfWords_aux_real
    rw [← Finset.sum_apply,total]
    exact (congrFun real i).trans_ne hi
  obtain ⟨j,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  let y := fractionalPackingOfWords_aux_real S (v j)
  have fit (a) : 0 ≤ y a ∧ y a ≤ x a := by
    have h := box j (.inl ⟨a,Set.mem_univ _⟩)
    rw [show z (.inl ⟨a,Set.mem_univ _⟩) = x a from congrFun real _] at h
    change 0 ≤ v j (.inl ⟨a,Set.mem_univ _⟩) ∧ v j (.inl ⟨a,Set.mem_univ _⟩) ≤ x a
    rcases hx.1.1 a with ha|ha <;> simp [ha] at h ⊢ <;> omega
  have coup := (ker _).mp (k j)
  have ky : T *ᵥ y = 0 := fractionalPackingOfWords_aux_whole hs coup
  have kr : realMat T *ᵥ intVec ℝ y = 0 := by
    rw [show realMat T *ᵥ intVec ℝ y = intVec ℝ (T *ᵥ y) from
      Shared.Gain.real_image T y,ky]
    ext; simp [intVec]
  have min := hx.2 (intVec ℝ y) (fun a ↦ by change 0 ≤ (y a : ℝ); exact_mod_cast (fit a).1)
    (fun he ↦ ne (Int.cast_eq_zero.mp (show (y i : ℝ) = 0 from congrFun he i))) kr
    (fun a ha ↦ Int.cast_eq_zero.mpr (by have := fit a; omega))
  refine ⟨_,coup,?_,unit j⟩
  change y = x
  funext a
  have := fit a
  have h := hx.1.1 a
  have h' : y a = 0 → x a = 0 := fun e ↦ min a (Int.cast_eq_zero.mpr e)
  omega

theorem fractionalPackingOfWords_aux_restrict {x : fractionalPackingOfWords_aux_full S}
    (hx : S.Coupled Set.univ x) (j : Fin l) (s : Bool) :
    ∃ y : fractionalPackingOfWords_aux_vector S j s, S.Coupled (S.subtree j s) y ∧
      (∀ e : S.shore j s, y (.inl e) = fractionalPackingOfWords_aux_real S x e) ∧
      fractionalPackingOfWords_aux_trace S j s y = fractionalPackingOfWords_aux_at S j x := by
  obtain ⟨z,k,r,a,e⟩ := fractionalPackingOfWords_aux_matched hx
  let B := S.subtree j s
  let y : fractionalPackingOfWords_aux_vector S j s := Sum.elim
    (fun u ↦ fractionalPackingOfWords_aux_real S x u)
    (fun p ↦ if S.tree.parent p.1.val ∈ B then S.edgeTrace z p.1.val false p.2
      else S.edgeTrace z p.1.val true p.2)
  have matchEdge (m i) := a m (Set.mem_univ _) (Set.mem_univ _) i
  refine ⟨y,⟨z,fun u _ ↦ k _ (Set.mem_univ _),fun u ↦ r ⟨u.val,Set.mem_univ _⟩,?_⟩,
    fun _ ↦ rfl,?_⟩
  · intro m i
    by_cases hp : S.tree.parent m.val ∈ S.subtree j s <;> simp [y,B,hp,matchEdge]
  funext i
  have h : fractionalPackingOfWords_aux_at S j x i = S.edgeTrace z j false i := by
    simpa [fractionalPackingOfWords_aux_at] using e ⟨j,Or.inl (Set.mem_univ _)⟩ i
  rw [h]
  cases s <;> simp [y,fractionalPackingOfWords_aux_trace,fractionalPackingOfWords_aux_boundary,
    B,SumTree.subtree,S.tree.outside,matchEdge]

private theorem fractionalPackingOfWords_aux_sumSides [AddCommGroup G] (γ : Fin n → G)
    {j : Fin l} (x : fractionalPackingOfWords_aux_vector S j false)
    (y : fractionalPackingOfWords_aux_vector S j true) (z : Fin n → ℤ)
    (left : ∀ e : S.shore j false, x (.inl e) = z e)
    (right : ∀ e : S.shore j true, y (.inl e) = z e) :
    fractionalPackingOfWords_aux_label S j false γ x +
      fractionalPackingOfWords_aux_label S j true γ y = IP.evaluate γ z := by
  rw [add_comm,IP.evaluate,← Fintype.sum_subtype_add_sum_subtype
    (fun i ↦ (S.real i).1 ∈ S.tree.branch j)]
  convert! congrArg₂ (· + ·)
    (show (∑ e : S.shore j true, y (.inl e) • γ e.val) =
      ∑ e : S.shore j true, z e • γ e.val from
        sum_congr rfl fun e _ ↦ by rw [right])
    (show (∑ e : S.shore j false, x (.inl e) • γ e.val) =
      ∑ e : S.shore j false, z e • γ e.val from
        sum_congr rfl fun e _ ↦ by rw [left]) using 2 <;> congr 2 <;> exact Subsingleton.elim _ _

private theorem fractionalPackingOfWords_aux_glue [AddCommGroup G] (hs : S.Valid T)
    (γ : Fin n → G) {j : Fin l}
    {x : fractionalPackingOfWords_aux_vector S j false}
    {y : fractionalPackingOfWords_aux_vector S j true}
    (hx : S.Coupled (S.subtree j false) x) (bx : Binary (x ∘ Sum.inl))
    (hy : S.Coupled (S.subtree j true) y) (by' : Binary (y ∘ Sum.inl))
    (eq : fractionalPackingOfWords_aux_trace S j false x =
      fractionalPackingOfWords_aux_trace S j true y) :
    fractionalPackingOfWords_aux_label S j false γ x +
      fractionalPackingOfWords_aux_label S j true γ y ∈ wordLabels T γ := by
  obtain ⟨u,ku,ru,au,eu⟩ := fractionalPackingOfWords_aux_local hx
  obtain ⟨v,kv,rv,av,ev⟩ := fractionalPackingOfWords_aux_local hy
  let z := fun a ↦ if a ∈ S.tree.branch j then v a else u a
  have ker (a) : S.A a *ᵥ z a = 0 := by
    unfold z
    split
    · exact kv _ ‹_›
    exact ku _ ‹_›
  have choose (k s) : S.edgeTrace z k s =
      if endpoint S.tree k s ∈ S.tree.branch j then S.edgeTrace v k s else S.edgeTrace u k s := by
    split <;> funext i <;> simp [SignedSumTree.edgeTrace,SumTree.trace, z, *]
  have agree (k i) : S.edgeTrace z k false i = S.sign k i * S.edgeTrace z k true i := by
    rw [choose,choose]
    simp only [endpoint,Bool.false_eq_true,ite_false,ite_true]
    by_cases e : j = k
    · subst k
      rw [ite_eq_right (S.tree.outside j),ite_eq_left (S.tree.inside j)]
      simpa only [fractionalPackingOfWords_aux_trace,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        Bool.false_eq_true,ite_false,ite_true,one_mul,eu,ev] using congrFun eq i
    by_cases h : S.tree.parent k ∈ S.tree.branch j
    · have h' := (S.tree.cut j k e).mp h
      rw [ite_eq_left h,ite_eq_left h']
      exact av k h h' i
    have h' := mt (S.tree.cut j k e).mpr h
    rw [ite_eq_right h,ite_eq_right h']
    exact au k h h' i
  obtain ⟨f,hf,read,_⟩ := fractionalPackingOfWords_aux_assemble z ker agree
  let R := fractionalPackingOfWords_aux_real S f
  have left (e : S.shore j false) : x (.inl e) = R e := by
    rw [← ru]
    change _ = fractionalPackingOfWords_aux_real S f e
    rw [read]
    simp [z,show (S.real e.val).1 ∉ S.tree.branch j from e.property]
  have right (e : S.shore j true) : y (.inl e) = R e := by
    rw [← rv]
    change _ = fractionalPackingOfWords_aux_real S f e
    rw [read]
    simp [z,show (S.real e.val).1 ∈ S.tree.branch j from e.property]
  rw [fractionalPackingOfWords_aux_sumSides γ x y R left right]
  by_cases zero : R = 0
  · exact Or.inl (by simp [zero,IP.evaluate])
  refine Or.inr ⟨R,⟨fun e ↦ ?_,fractionalPackingOfWords_aux_whole hs hf,zero⟩,rfl⟩
  by_cases h : (S.real e).1 ∈ S.tree.branch j
  · rw [← right ⟨e,h⟩]
    exact by' _
  rw [← left ⟨e,h⟩]
  exact bx _

end WholeTree

section Growing

open Finset StableBoxApp

variable {b l : ℕ} {T : Matrix (Fin m) (Fin n) ℤ} {S : SignedSumTree n b l}
  {j : Fin l} {s : Bool}

private theorem fractionalPackingOfWords_aux_balance (hs : S.Valid T)
    {x : fractionalPackingOfWords_aux_vector S j s} (hx : S.Coupled (S.subtree j s) x)
    (hd : S.size j = 3) : ∑ i, fractionalPackingOfWords_aux_trace S j s x i = 0 := by
  obtain ⟨y,_,_,_,eq⟩ := fractionalPackingOfWords_aux_local hx
  have cyclic {d : ℕ} (h : d = 3) (v : Fin d → ℤ) :
      ∑ i, (v (SignedGraph.next (SignedGraph.next i)) - v i) = 0 := by
    subst d
    rw [Fin.sum_univ_three]
    change (v 2 - v 0) + (v 0 - v 1) + (v 1 - v 2) = 0
    abel
  have bal : ∑ i, S.edgeTrace y j s i = 0 := by
    simpa only [SignedSumTree.edgeTrace, ite_eq_right (show S.size j ≠ 1 by omega)] using
      cyclic hd (S.trace y j s)
  obtain ⟨ε,_,sign⟩ := hs.2.2.2.2.1 j
  simp only [fractionalPackingOfWords_aux_trace,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    eq,sign,← mul_sum,bal,mul_zero]

theorem fractionalPackingOfWords_aux_root {d : ℕ}
    (arity : d = 0 ∨ d = 1 ∨ d = 3) {t : Fin d → ℤ}
    (tiny : ∀ i, |t i| ≤ 1) (bal : d = 3 → ∑ i, t i = 0)
    (nz : t ≠ 0) : IsRoot t := by
  have same := @fractionalPackingOfWords_aux_distinct d arity t tiny bal
  rcases arity with rfl|rfl|rfl
  · exact (nz (funext fun i ↦ Fin.elim0 i)).elim
  · have ne : t 0 ≠ 0 := fun h ↦ nz (funext fun i ↦ (congrArg t (Subsingleton.elim i 0)).trans h)
    have := abs_le.mp (tiny 0)
    refine Or.inl ⟨rfl,0,if t 0 = 1 then 1 else -1,?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    split <;> simp [signedUnit] <;> omega
  have findSign (ε : ℤ) (he : ε = 1 ∨ ε = -1) : ∃ i, t i = ε := by
    by_contra! h
    have z := bal rfl
    rw [Fin.sum_univ_three] at z
    apply nz
    funext i
    have := abs_le.mp (tiny 0)
    have := abs_le.mp (tiny 1)
    have := abs_le.mp (tiny 2)
    have := h 0
    have := h 1
    have := h 2
    fin_cases i <;> simp <;> omega
  obtain ⟨i,hi⟩ := findSign 1 (Or.inl rfl)
  obtain ⟨j,hj⟩ := findSign (-1) (Or.inr rfl)
  have ne : i ≠ j := fun e ↦ by rw [e,hj] at hi; contradiction
  refine Or.inr ⟨rfl,i,j,ne,?_⟩
  funext k
  by_cases a : k = i
  · subst k; simp [signedUnit,hi,ne]
  by_cases c : k = j
  · subst k; simp [signedUnit,hj,ne.symm]
  simp [signedUnit,a,c]
  have := abs_le.mp (tiny k)
  by_cases h : t k = 1
  · exact same a (h.trans hi.symm)
  by_cases h' : t k = -1
  · exact same c (h'.trans hj.symm)
  omega

private def fractionalPackingOfWords_aux_high (S : SignedSumTree n b l) (N : ℕ)
    (j : Fin l) (t : Fin (S.size j) → ℤ) : Prop :=
  IsRoot t ∧ ∃ x : fractionalPackingOfWords_aux_full S, S.Coupled Set.univ x ∧
    Binary (x ∘ Sum.inl) ∧ x ∘ Sum.inl ≠ 0 ∧ fractionalPackingOfWords_aux_at S j x = N • t

theorem fractionalPackingOfWords_aux_wholeRoot (hs : S.Valid T)
    {x : fractionalPackingOfWords_aux_full S} (hx : S.Coupled Set.univ x)
    (tiny : ∀ e, |x e| ≤ 1) (j : Fin l) :
    fractionalPackingOfWords_aux_at S j x = 0 ∨ IsRoot (fractionalPackingOfWords_aux_at S j x) := by
  refine or_iff_not_imp_left.mpr (fractionalPackingOfWords_aux_root (S.arity j)
    (fun _ ↦ tiny _) ?_)
  obtain ⟨y,hy,_,eq⟩ := fractionalPackingOfWords_aux_restrict hx j false
  rw [← eq]
  exact fractionalPackingOfWords_aux_balance hs hy

variable {I : Type} [Fintype I]

structure fractionalPackingOfWords_aux_packing (S : SignedSumTree n b l)
    (x : I → fractionalPackingOfWords_aux_full S) (w : I → ℝ) : Prop where
  coupled : ∀ i, S.Coupled Set.univ (x i)
  bit : ∀ i, Binary (fractionalPackingOfWords_aux_real S (x i))
  tiny : ∀ i e, |x i e| ≤ 1
  nn : ∀ i, 0 ≤ w i
  load : ∀ e, ∑ i, w i * (fractionalPackingOfWords_aux_real S (x i) e : ℝ) ≤ 1

variable {x : I → fractionalPackingOfWords_aux_full S} {w : I → ℝ}

private theorem fractionalPackingOfWords_aux_subpack
    (pack : fractionalPackingOfWords_aux_packing S x w) (J : Finset I) :
    fractionalPackingOfWords_aux_packing S (fun i : J ↦ x i) (fun i : J ↦ w i) := by
  refine ⟨fun i ↦ pack.coupled i,fun i ↦ pack.bit i,fun i ↦ pack.tiny i,fun i ↦ pack.nn i,
    fun e ↦ ?_⟩
  have total (f : I → ℝ) : ∑ i : J, f i.val = ∑ i ∈ J, f i := sum_attach J f
  rw [total (fun i ↦ w i * (fractionalPackingOfWords_aux_real S (x i) e : ℝ))]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) (pack.load e)
  intro i _ _
  rcases pack.bit i e with h|h <;> simp [h,pack.nn]

/-- Rescale a fibre of the packing to total weight N and round it on
the whole tree. A nonzero fixed trace certifies a nonzero real part. -/
private theorem fractionalPackingOfWords_aux_attain (tu : TU T) (hs : S.Valid T)
    (pack : fractionalPackingOfWords_aux_packing S x w) {N : ℕ} (pos : 0 < N)
    {t : Fin (S.size j) → ℤ} (nz : t ≠ 0) (root : IsRoot t)
    (fix : ∀ i, fractionalPackingOfWords_aux_at S j (x i) = t)
    (heavy : (N : ℝ) ≤ ∑ i, w i) : fractionalPackingOfWords_aux_high S N j t := by
  obtain ⟨_,A,ht,ker⟩ := fractionalPackingOfWords_aux_fullSystem tu hs
  let a : ℝ := N / ∑ i, w i
  have tot : 0 < ∑ i, w i := lt_of_lt_of_le (by exact_mod_cast pos) heavy
  have ha : 0 ≤ a := div_nonneg (by positivity) tot.le
  have le : a ≤ 1 := (div_le_one tot).mpr heavy
  have box (e : {e // (S.real e).1 ∈ (Set.univ : Set (Fin b))}) :
      (∑ i, a * w i * (x i (.inl e) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    simp_rw [mul_assoc,← mul_sum]
    have nn : 0 ≤ ∑ i, w i * (x i (.inl e) : ℝ) := by
      refine sum_nonneg fun i _ ↦ mul_nonneg (pack.nn _) ?_
      have h : x i (.inl e) = 0 ∨ x i (.inl e) = 1 := pack.bit i e
      rcases h with h|h <;> simp [h]
    exact ⟨mul_nonneg ha nn,(mul_le_of_le_one_left nn le).trans (pack.load _)⟩
  obtain ⟨y,ky,by',ty⟩ := fractionalPackingOfWords_aux_round ht x (fun i ↦ a * w i)
    (fun i ↦ (ker _).mpr (pack.coupled i)) box (fun i ↦ ⟨⟨j,Or.inl (Set.mem_univ _)⟩,i⟩)
    (N • t) (by
      intro q
      change ∑ i, a * w i * (fractionalPackingOfWords_aux_at S j (x i) q : ℝ) = _
      simp_rw [fix,← sum_mul,← mul_sum]
      simp [a,div_mul_cancel₀ _ tot.ne'])
  have cy := (ker _).mp ky
  refine ⟨root,y,cy,by',?_,ty⟩
  intro empty
  obtain ⟨u,hu,real,trace⟩ := fractionalPackingOfWords_aux_restrict cy j false
  have zero := fractionalPackingOfWords_aux_faithful tu hs hu
    (funext fun e ↦ (real e).trans (congrFun empty ⟨e,Set.mem_univ _⟩))
  have eq : N • t = 0 := ty.symm.trans (trace.symm.trans zero)
  exact nz (funext fun i ↦ by
    have h := congrFun eq i
    simpa [nsmul_eq_mul,pos.ne'] using h)

theorem fractionalPackingOfWords_aux_light (tu : TU T) (hs : S.Valid T)
    (pack : fractionalPackingOfWords_aux_packing S x w) (N : ℕ) (pos : 0 < N) (j : Fin l)
    (J : Finset I) (low : ∀ i ∈ J, fractionalPackingOfWords_aux_at S j (x i) ≠ 0 ∧
      ¬ fractionalPackingOfWords_aux_high S N j (fractionalPackingOfWords_aux_at S j (x i))) :
    ∑ i ∈ J, w i ≤ 27 * (N : ℝ) := by
  let t := fun i ↦ fractionalPackingOfWords_aux_at S j (x i)
  have bound (i q) : -1 ≤ t i q ∧ t i q ≤ 1 := abs_le.mp (pack.tiny i _)
  let tag : I → Fin (S.size j) → Fin 3 :=
    fun i q ↦ ⟨(t i q + 1).toNat,by have := bound i q; omega⟩
  have fibre (a : Fin (S.size j) → Fin 3) :
      ∑ i ∈ J.filter (fun i ↦ tag i = a), w i ≤ N := by
    let F := J.filter (fun i ↦ tag i = a)
    by_contra! h
    obtain ⟨i,hi⟩ : F.Nonempty := by
      by_contra e
      have f := not_nonempty_iff_eq_empty.mp e
      change (N : ℝ) < ∑ i ∈ F, w i at h
      simp [f] at h
      exact h.not_ge (by positivity)
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    obtain ⟨nz,notHigh⟩ := low i mem
    apply notHigh
    have root := (fractionalPackingOfWords_aux_wholeRoot hs (pack.coupled i) (pack.tiny i) j).resolve_left nz
    refine fractionalPackingOfWords_aux_attain tu hs (fractionalPackingOfWords_aux_subpack pack F)
      pos nz root ?_ ((sum_attach F w).symm ▸ h.le)
    intro k
    funext q
    have e := congrArg Fin.val (congrFun ((mem_filter.mp k.property).2.trans eq.symm) q)
    change (t k.val q + 1).toNat = (t i q + 1).toNat at e
    change t k.val q = t i q
    have := bound k.val q
    have := bound i q
    omega
  rw [← sum_fiberwise J tag w]
  refine (sum_le_sum (fun a _ ↦ fibre a)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases S.arity j with h|h|h <;> rw [h] <;> norm_num

end Growing

section RestrictedSides

open Finset StableBoxApp

variable {b l : ℕ} {T : Matrix (Fin m) (Fin n) ℤ} {S : SignedSumTree n b l}
    {j : Fin l} {s : Bool}

private def fractionalPackingOfWords_aux_support {d : ℕ} (v : Fin d → ℤ) :
    AddSubgroup (Fin d → ℤ) where
  carrier := {t | ∀ i, v i = 0 → t i = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro a b ha hb i hi
    rw [Pi.add_apply,ha i hi,hb i hi,zero_add]
  neg_mem' := by
    intro a ha i hi
    rw [Pi.neg_apply,ha i hi,neg_zero]

private theorem fractionalPackingOfWords_aux_pinned (tu : TU T) (hs : S.Valid T)
    {j : Fin l} (v : Fin (S.size j) → ℤ) (s : Bool) :
    ∃ r : ℕ, ∃ A : Matrix (Fin r) (S.Coordinates (S.subtree j s)) ℤ, TU A ∧
      ∀ x, A *ᵥ x = 0 ↔ S.Coupled (S.subtree j s) x ∧
        fractionalPackingOfWords_aux_trace S j s x ∈ fractionalPackingOfWords_aux_support v := by
  obtain ⟨r,A,ht,ker⟩ := tuSystemsOnSubtrees T tu S hs _ (Or.inr ⟨j,s,rfl⟩)
  obtain ⟨r,B,hb,pin⟩ := fractionalPackingOfWords_aux_pin ht
    (fractionalPackingOfWords_aux_boundary S j s '' {i | v i = 0})
  refine ⟨r,B,hb,fun x ↦ ?_⟩
  rw [pin,ker]
  have eq (i) : fractionalPackingOfWords_aux_trace S j s x i = 0 ↔
      x (.inr (fractionalPackingOfWords_aux_boundary S j s i)) = 0 := by
    rw [← abs_eq_zero, fractionalPackingOfWords_aux_abs hs,abs_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ (eq i).mpr (h _ ⟨i,hi,rfl⟩),?_⟩
  rintro h _ ⟨i,hi,rfl⟩
  exact (eq i).mp (h i hi)

variable [AddCommGroup G] [Fintype G]

private def fractionalPackingOfWords_aux_fibre (S : SignedSumTree n b l) (γ : Fin n → G)
    (j : Fin l) (v : Fin (S.size j) → ℤ) (B : Finset (Fin (S.size j))) (ε : ℤˣ)
    (s : Bool) (u : B → ℤ) (a : G) : Prop :=
  ∃ x : fractionalPackingOfWords_aux_vector S j s, S.Coupled (S.subtree j s) x ∧
    fractionalPackingOfWords_aux_trace S j s x ∈ fractionalPackingOfWords_aux_support v ∧
    Binary (x ∘ Sum.inl) ∧
    fractionalPackingOfWords_aux_readAxes B ε (fractionalPackingOfWords_aux_trace S j s x) = u ∧
    fractionalPackingOfWords_aux_label S j s γ x = a

private theorem fractionalPackingOfWords_aux_fibreReady (tu : TU T) (hs : S.Valid T)
    (γ : Fin n → G) {z : fractionalPackingOfWords_aux_full S} (hz : S.Coupled Set.univ z) (bz : Binary (z ∘ Sum.inl))
    (B : Finset (Fin (S.size j))) (ε : ℤˣ)
    (far : ∀ i ∈ B, (fractionalPackingOfWords_aux_distance (Fintype.card G) : ℤ) ≤ (ε : ℤ) * fractionalPackingOfWords_aux_at S j z i)
    (s : Bool) : fractionalPackingOfWords_aux_ready (fractionalPackingOfWords_aux_fibre S γ j (fractionalPackingOfWords_aux_at S j z) B ε s) := by
  let v := fractionalPackingOfWords_aux_at S j z
  obtain ⟨r,A,ht,ker⟩ := fractionalPackingOfWords_aux_pinned tu hs v s
  let read := (fractionalPackingOfWords_aux_readAxes B ε).comp (fractionalPackingOfWords_aux_trace S j s)
  let label := fractionalPackingOfWords_aux_label S j s γ
  have eq : fractionalPackingOfWords_aux_fibre S γ j v B ε s = fractionalPackingOfWords_aux_relation A label read := by
    funext u a
    simp only [fractionalPackingOfWords_aux_fibre,fractionalPackingOfWords_aux_relation,ker,and_assoc]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [show fractionalPackingOfWords_aux_at S j z = v from rfl,eq]
    apply fractionalPackingOfWords_aux_motion ht
    · intro i
      refine ⟨.inr (fractionalPackingOfWords_aux_boundary S j s i.val),fun x ↦ ?_⟩
      change |(ε : ℤ) * fractionalPackingOfWords_aux_trace S j s x i.val| = _
      rw [abs_mul,fractionalPackingOfWords_aux_abs hs]
      rcases Int.units_eq_one_or ε with rfl|rfl <;> simp
    intro x hx tiny _ i k ei ek
    by_contra ne
    have same : (ε : ℤ) * fractionalPackingOfWords_aux_trace S j s x i.val =
        (ε : ℤ) * fractionalPackingOfWords_aux_trace S j s x k.val := ei.trans ek.symm
    have zero := fractionalPackingOfWords_aux_distinct (S.arity j)
      (t := fractionalPackingOfWords_aux_trace S j s x) (fun q ↦ by rw [fractionalPackingOfWords_aux_abs hs]; apply tiny)
      (fractionalPackingOfWords_aux_balance hs ((ker _).mp hx).1)
      (show i.val ≠ k.val from fun h ↦ ne (Subtype.ext h))
      (mul_left_cancel₀ ε.ne_zero same)
    change (ε : ℤ) * fractionalPackingOfWords_aux_trace S j s x i.val = 1 at ei
    simp [zero] at ei
  · have h := S.arity j
    rw [Fintype.card_coe]
    exact (card_le_univ B).trans (by rw [Fintype.card_fin]; omega)
  obtain ⟨y,hy,r,t⟩ := fractionalPackingOfWords_aux_restrict hz j s
  refine ⟨fractionalPackingOfWords_aux_readAxes B ε v,label y,⟨y,hy,?_,?_,?_,rfl⟩,fun i ↦ far _ i.property⟩
  · rw [t]; exact fun _ h ↦ h
  · intro e
    have eq : y (.inl e) = fractionalPackingOfWords_aux_real S z e.val := r e
    rw [Function.comp_apply,eq]
    exact bz ⟨e,Set.mem_univ _⟩
  rw [t]

private theorem fractionalPackingOfWords_aux_projectFibre (tu : TU T) (hs : S.Valid T)
    (γ : Fin n → G) (v : Fin (S.size j) → ℤ) (B : Finset (Fin (S.size j))) (ε : ℤˣ)
    {I : Type} [Fintype I] {x : I → fractionalPackingOfWords_aux_full S} {w : I → ℝ} (pack : fractionalPackingOfWords_aux_packing S x w)
    (off : ∀ i, fractionalPackingOfWords_aux_at S j (x i) ∈ fractionalPackingOfWords_aux_support v)
    (y : I → fractionalPackingOfWords_aux_vector S j s)
    (cy : ∀ i, S.Coupled (S.subtree j s) (y i))
    (real : ∀ i e, y i (.inl e) = fractionalPackingOfWords_aux_real S (x i) e.val)
    (trace : ∀ i, fractionalPackingOfWords_aux_trace S j s (y i) = fractionalPackingOfWords_aux_at S j (x i))
    (c : (B → ℤ) →+ G) :
    fractionalPackingOfWords_aux_projection (fractionalPackingOfWords_aux_pairs (fractionalPackingOfWords_aux_fibre S γ j v B ε s))
      (fun i ↦ fractionalPackingOfWords_aux_readAxes B ε (fractionalPackingOfWords_aux_at S j (x i))) (fun i ↦ fractionalPackingOfWords_aux_label S j s γ (y i)) w c := by
  obtain ⟨_,A,ht,ker⟩ := fractionalPackingOfWords_aux_pinned tu hs v s
  have eq : (fun i ↦ fractionalPackingOfWords_aux_readAxes B ε (fractionalPackingOfWords_aux_at S j (x i))) =
      (fun i ↦ ((fractionalPackingOfWords_aux_readAxes B ε).comp (fractionalPackingOfWords_aux_trace S j s)) (y i)) :=
    funext fun i ↦ congrArg _ (trace i).symm
  rw [eq]
  refine fractionalPackingOfWords_aux_project ht (fractionalPackingOfWords_aux_label S j s γ) ((fractionalPackingOfWords_aux_readAxes B ε).comp (fractionalPackingOfWords_aux_trace S j s))
    _ ?_ ?_ y w ?_ ?_ c
  · intro z kz bz
    obtain ⟨hz,oz⟩ := (ker _).mp kz
    exact ⟨_,⟨z,hz,oz,bz,rfl,rfl⟩,fun _ ↦ rfl⟩
  · intro z kz emp
    refine ⟨?_,?_⟩
    · change ∑ e : S.shore j s, z (.inl e) • γ e.val = 0
      exact sum_eq_zero fun e _ ↦ by rw [show z (.inl e) = 0 from congrFun emp e,zero_smul]
    rw [AddMonoidHom.comp_apply,fractionalPackingOfWords_aux_faithful tu hs ((ker _).mp kz).1 emp,map_zero]
  · intro i
    refine ⟨(ker _).mpr ⟨cy _,by rw [trace]; exact off i⟩,fun e ↦ ?_⟩
    rw [Function.comp_apply,real]
    exact pack.bit _ _
  intro e
  simp_rw [real]
  exact pack.load _

def fractionalPackingOfWords_aux_orientation (D : Set G) (A : AddSubgroup G) (W : ℝ) :=
  ∀ {H I : Type} [AddCommGroup H] [Fintype I]
    (P Q : H → Set G) (s : I → H) (x y : I → G) (w : I → ℝ),
    fractionalPackingOfWords_aux_shifts P → fractionalPackingOfWords_aux_shifts Q →
    (∀ h a b, a ∈ P h → b ∈ Q h → a + b ∈ D) →
    (∀ c : H →+ G, (∀ h, c h ∈ Q h) → fractionalPackingOfWords_aux_projection P s x w c) →
    (∀ c : H →+ G, (∀ h, c h ∈ P h) → fractionalPackingOfWords_aux_projection Q s y w c) →
    (∀ i, x i + y i ∉ A) → (∀ i, 0 ≤ w i) → W < ∑ i, w i →
    fractionalPackingOfWords_aux_linear P ∨ fractionalPackingOfWords_aux_linear Q

private def fractionalPackingOfWords_aux_linearOn (S : SignedSumTree n b l) (γ : Fin n → G)
    (j : Fin l) (s : Bool) (H : AddSubgroup (Fin (S.size j) → ℤ)) :=
  ∃ f : (Fin (S.size j) → ℤ) →+ G, ∀ x : fractionalPackingOfWords_aux_vector S j s, S.Coupled (S.subtree j s) x →
    Binary (x ∘ Sum.inl) → fractionalPackingOfWords_aux_trace S j s x ∈ H →
    fractionalPackingOfWords_aux_label S j s γ x = f (fractionalPackingOfWords_aux_trace S j s x)

private theorem fractionalPackingOfWords_aux_fromLinear (γ : Fin n → G) {v : Fin (S.size j) → ℤ}
    {B : Finset (Fin (S.size j))} {ε : ℤˣ}
    (linear : fractionalPackingOfWords_aux_linear (fractionalPackingOfWords_aux_pairs (fractionalPackingOfWords_aux_fibre S γ j v B ε s))) :
    fractionalPackingOfWords_aux_linearOn S γ j s (fractionalPackingOfWords_aux_support v) := by
  obtain ⟨c,hc⟩ := linear
  refine ⟨c.comp (fractionalPackingOfWords_aux_readAxes B ε),fun x cx bx off ↦ ?_⟩
  exact hc _ _ ⟨_,⟨x,cx,off,bx,rfl,rfl⟩,fun _ ↦ rfl⟩

variable {D : Set G} {A : AddSubgroup G} {W : ℝ}
  {I : Type} [Fintype I] {x : I → fractionalPackingOfWords_aux_full S} {w : I → ℝ}

private theorem fractionalPackingOfWords_aux_chooseSide (tu : TU T) (hs : S.Valid T)
    (γ : Fin n → G) (lab : wordLabels T γ = D) (orient : fractionalPackingOfWords_aux_orientation D A W)
    (pack : fractionalPackingOfWords_aux_packing S x w) (mark : ∀ i, IP.evaluate γ (fractionalPackingOfWords_aux_real S (x i)) ∉ A)
    (heavy : W < ∑ i, w i) {z : fractionalPackingOfWords_aux_full S} (hz : S.Coupled Set.univ z) (bz : Binary (z ∘ Sum.inl))
    (far : ∀ i, fractionalPackingOfWords_aux_at S j z i ≠ 0 → (fractionalPackingOfWords_aux_distance (Fintype.card G) : ℤ) ≤ |fractionalPackingOfWords_aux_at S j z i|)
    (off : ∀ i, fractionalPackingOfWords_aux_at S j (x i) ∈ fractionalPackingOfWords_aux_support (fractionalPackingOfWords_aux_at S j z)) :
    ∃ s, fractionalPackingOfWords_aux_linearOn S γ j s (fractionalPackingOfWords_aux_support (fractionalPackingOfWords_aux_at S j z)) := by
  let v := fractionalPackingOfWords_aux_at S j z
  obtain ⟨B,ε,pos,det⟩ := fractionalPackingOfWords_aux_axes (S.arity j) v
  let P := fun s ↦ fractionalPackingOfWords_aux_pairs (fractionalPackingOfWords_aux_fibre S γ j v B ε s)
  have ready := fractionalPackingOfWords_aux_fibreReady tu hs γ hz bz B ε
    (fun i hi ↦ (far i (pos i hi).2).trans_eq (pos i hi).1.symm)
  have glue (u a b) (ha : a ∈ P false u) (hb : b ∈ P true u) : a + b ∈ D := by
    obtain ⟨p,hp,op,bp,rp,lp⟩ := (fractionalPackingOfWords_aux_middle_mem (ready false) ha).1
    obtain ⟨q,hq,oq,bq,rq,lq⟩ := (fractionalPackingOfWords_aux_middle_mem (ready true) hb).1
    rw [← lab,← lp,← lq]
    apply fractionalPackingOfWords_aux_glue hs γ hp bp hq bq
    apply sub_eq_zero.mp
    apply det
    · intro hd
      simp only [Pi.sub_apply,sum_sub_distrib,fractionalPackingOfWords_aux_balance hs hp hd,fractionalPackingOfWords_aux_balance hs hq hd,sub_zero]
    · exact (fractionalPackingOfWords_aux_support v).sub_mem op oq
    intro i hi
    rw [Pi.sub_apply]
    exact sub_eq_zero.mpr (mul_left_cancel₀ ε.ne_zero
      (congrFun (rp.trans rq.symm) (⟨i,hi⟩ : B)))
  choose y cy ry ty using fun (s : Bool) (i : I) ↦ fractionalPackingOfWords_aux_restrict (pack.coupled i) j s
  have project (s : Bool) := fractionalPackingOfWords_aux_projectFibre tu hs γ v B ε pack off (y s) (cy s) (ry s) (ty s)
  have side := orient (P false) (P true) _ _ _ w
    (fractionalPackingOfWords_aux_common (ready false)) (fractionalPackingOfWords_aux_common (ready true)) glue
    (fun c _ ↦ project false c) (fun c _ ↦ project true c)
    (fun i ↦ by
      rw [fractionalPackingOfWords_aux_sumSides γ _ _ _ (ry false i) (ry true i)]
      exact mark i) pack.nn heavy
  rcases side with h|h
  · exact ⟨false,fractionalPackingOfWords_aux_fromLinear γ h⟩
  exact ⟨true,fractionalPackingOfWords_aux_fromLinear γ h⟩

private theorem fractionalPackingOfWords_aux_direction (tu : TU T) (hs : S.Valid T)
    (γ : Fin n → G) (lab : wordLabels T γ = D) (orient : fractionalPackingOfWords_aux_orientation D A W)
    (pack : fractionalPackingOfWords_aux_packing S x w) (mark : ∀ i, IP.evaluate γ (fractionalPackingOfWords_aux_real S (x i)) ∉ A)
    (k : ℕ) (pos : 0 < k) (big : fractionalPackingOfWords_aux_distance (Fintype.card G) ≤ k)
    (heavy : W + 27 * ((3*k : ℕ) : ℝ) < ∑ i, w i) (j : Fin l) :
    ∃ s, fractionalPackingOfWords_aux_linearOn S γ j s (AddSubgroup.closure {t | fractionalPackingOfWords_aux_high S (3*k) j t}) := by
  obtain ⟨_,M,ht,ker⟩ := fractionalPackingOfWords_aux_fullSystem tu hs
  let H := fractionalPackingOfWords_aux_high S (3*k) j
  obtain ⟨y,ky,by',far,off⟩ := fractionalPackingOfWords_aux_diagonal ht
    (fun i ↦ ⟨⟨j,Or.inl (Set.mem_univ _)⟩,i⟩) (S.arity j) H k pos (by
      rintro t ⟨root,z,hz,bz,_,tz⟩
      exact ⟨root,z,(ker _).mpr hz,bz,tz⟩)
  let v := fractionalPackingOfWords_aux_at S j y
  have sub : AddSubgroup.closure {t | H t} ≤ fractionalPackingOfWords_aux_support v :=
    (AddSubgroup.closure_le _).mpr (fun t h ↦ off t h)
  let keep (i : I) := fractionalPackingOfWords_aux_at S j (x i) ∈ fractionalPackingOfWords_aux_support v
  let J := univ.filter keep
  have wt : W < ∑ i : J, w i := by
    have le := fractionalPackingOfWords_aux_light tu hs pack (3*k) (by omega) j (univ.filter (fun i ↦ ¬keep i)) (by
      intro i hi
      have bad := (mem_filter.mp hi).2
      exact ⟨fun zero ↦ bad (by unfold keep; rw [zero]; exact (fractionalPackingOfWords_aux_support v).zero_mem),
        fun h ↦ bad (off _ h)⟩)
    have split := sum_filter_add_sum_filter_not univ keep w
    have total : ∑ i : J, w i = ∑ i ∈ J, w i := sum_attach J w
    rw [total]
    unfold J
    linarith
  obtain ⟨s,f,hf⟩ := fractionalPackingOfWords_aux_chooseSide tu hs γ lab orient (fractionalPackingOfWords_aux_subpack pack J)
    (fun i ↦ mark i) wt ((ker _).mp ky) by'
    (j := j) (fun i h ↦ (Int.ofNat_le.mpr big).trans (far i h))
    (fun i ↦ (mem_filter.mp i.property).2)
  exact ⟨s,f,fun x cx bx hx ↦ hf x cx bx (sub hx)⟩

private theorem fractionalPackingOfWords_aux_sink (S : SignedSumTree n b l) (side : Fin l → Bool) :
    ∃ u : Fin b, ∀ j, endpoint S.tree j (side j) ≠ u := by
  let good (u : Fin b) := ∀ j, S.tree.child j = u → side j = false
  let choices := univ.filter good
  have init : S.tree.root ∈ choices := mem_filter.mpr
    ⟨mem_univ _,fun j e ↦ (S.tree.not_root j e).elim⟩
  obtain ⟨u,hu,best⟩ := choices.exists_min_image (fun v ↦ (S.tree.down v).card) ⟨_,init⟩
  refine ⟨u,fun j ↦ ?_⟩
  cases h : side j
  · intro eq
    have ok : good (S.tree.child j) := fun i e ↦ (congrArg side (S.tree.injective e)).trans h
    have le := best _ (mem_filter.mpr ⟨mem_univ _,ok⟩)
    rw [← eq] at le
    exact (S.tree.smaller j).not_ge le
  intro eq
  exact Bool.noConfusion (h.symm.trans ((mem_filter.mp hu).2 j eq))

theorem fractionalPackingOfWords_aux_central (tu : TU T) (hs : S.Valid T)
    (γ : Fin n → G) (lab : wordLabels T γ = D) (orient : fractionalPackingOfWords_aux_orientation D A W)
    (pack : fractionalPackingOfWords_aux_packing S x w) (mark : ∀ i, IP.evaluate γ (fractionalPackingOfWords_aux_real S (x i)) ∉ A)
    {m₀ : ℕ} (order : 2 ≤ Fintype.card G) (del : PackingDeletionBound (Fintype.card G) m₀)
    (k : ℕ) (large : 4 * (requestBound (Fintype.card G) m₀ + 2) < 3*k)
    (big : fractionalPackingOfWords_aux_distance (Fintype.card G) ≤ k)
    (heavy : W + 27 * ((3*k : ℕ) : ℝ) < ∑ i, w i) :
    ∃ C : CentralBag n b l, C.S = S ∧ C.Valid T γ m₀ (3*k) := by
  choose side h using fractionalPackingOfWords_aux_direction tu hs γ lab orient pack mark k (by omega) big heavy
  obtain ⟨u,hu⟩ := fractionalPackingOfWords_aux_sink S side
  let C : CentralBag n b l := ⟨S,side,u,hu⟩
  refine ⟨C,rfl,tu,hs,order,del,large,fun j ↦ ?_⟩
  obtain ⟨f,hf⟩ := h j
  exact ⟨f.comp (C.highLattice (3*k) j).subtype,fun z hz ht ↦ hf _ hz.1 hz.2 ht⟩

end RestrictedSides

section Branches

open Finset StableBoxApp

variable {b l : ℕ} (C : CentralBag n b l)

abbrev fractionalPackingOfWords_aux_arm := {j : Fin l // C.IsArm j}

abbrev fractionalPackingOfWords_aux_home := {e : Fin n // (C.S.real e).1 = C.sink}

def fractionalPackingOfWords_aux_branch (j : fractionalPackingOfWords_aux_arm C) :=
  C.S.subtree j.val (C.side j.val)

private theorem fractionalPackingOfWords_aux_outside (j : fractionalPackingOfWords_aux_arm C) : C.sink ∉ fractionalPackingOfWords_aux_branch C j := by
  have eq : endpoint C.S.tree j.val (!C.side j.val) = C.sink := j.property
  unfold fractionalPackingOfWords_aux_branch
  rw [← eq,signedSumTrees_aux_across]
  simp

private theorem fractionalPackingOfWords_aux_between (j : fractionalPackingOfWords_aux_arm C) (i : Fin l) (ne : j.val ≠ i) (s t : Bool) :
    endpoint C.S.tree i s ∈ fractionalPackingOfWords_aux_branch C j ↔ endpoint C.S.tree i t ∈ fractionalPackingOfWords_aux_branch C j := by
  have h := signedSumTrees_aux_equal C.S.toSumTree j.val (C.side j.val) ne
  cases s <;> cases t <;> first | rfl | exact h | exact h.symm

private theorem fractionalPackingOfWords_aux_atArm (j : fractionalPackingOfWords_aux_arm C) (k : fractionalPackingOfWords_aux_arm C) :
    endpoint C.S.tree j.val (C.side j.val) ∈ fractionalPackingOfWords_aux_branch C k ↔ k = j := by
  constructor
  · intro h
    by_contra ne
    have e := (fractionalPackingOfWords_aux_between C k j.val (fun he ↦ ne (Subtype.ext he)) (C.side j.val)
      (!C.side j.val)).mp h
    rw [show endpoint C.S.tree j.val (!C.side j.val) = C.sink from j.property] at e
    exact fractionalPackingOfWords_aux_outside C k e
  rintro rfl
  exact (signedSumTrees_aux_across _ _ _ _).mpr rfl

theorem fractionalPackingOfWords_aux_partition (v : Fin b) (out : v ≠ C.sink) :
    ∃! j : fractionalPackingOfWords_aux_arm C, v ∈ fractionalPackingOfWords_aux_branch C j := by
  let P (u : Fin b) := u ≠ C.sink → ∃! j : fractionalPackingOfWords_aux_arm C, u ∈ fractionalPackingOfWords_aux_branch C j
  have step (i : Fin l) (s t : Bool) :
      P (endpoint C.S.tree i s) → P (endpoint C.S.tree i t) := by
    intro h ne
    by_cases a : C.IsArm i
    · let j : fractionalPackingOfWords_aux_arm C := ⟨i,a⟩
      have eq : t = C.side i := by
        by_contra no
        have : t = !C.side i := by cases t <;> cases e : C.side i <;> simp_all
        exact ne (this.symm ▸ (show endpoint C.S.tree i (!C.side i) = C.sink from a))
      subst t
      exact ⟨j,(fractionalPackingOfWords_aux_atArm C j j).mpr rfl,fun k hk ↦ (fractionalPackingOfWords_aux_atArm C j k).mp hk⟩
    have neq : endpoint C.S.tree i s ≠ C.sink := by
      intro eq
      by_cases e : s = C.side i
      · exact C.inward i (e ▸ eq)
      have : s = !C.side i := by cases s <;> cases d : C.side i <;> simp_all
      exact a (show endpoint C.S.tree i (!C.side i) = C.sink from this ▸ eq)
    have diff (j : fractionalPackingOfWords_aux_arm C) : j.val ≠ i := fun e ↦ a (e ▸ j.property)
    obtain ⟨j,hj,only⟩ := h neq
    exact ⟨j,(fractionalPackingOfWords_aux_between C j i (diff j) s t).mp hj,fun k hk ↦
      only k ((fractionalPackingOfWords_aux_between C k i (diff k) t s).mp hk)⟩
  have edge (i) : P (C.S.tree.parent i) ↔ P (C.S.tree.child i) :=
    ⟨step i false true,step i true false⟩
  by_cases root : P C.S.tree.root
  · exact C.S.tree.connected P root edge v out
  exact (C.S.tree.connected (fun u ↦ ¬P u) root (fun i ↦ not_congr (edge i)) C.sink
    (fun h ↦ (h rfl).elim)).elim

abbrev fractionalPackingOfWords_aux_bags := ∀ u, Fin (C.S.cols u) → ℤ

def fractionalPackingOfWords_aux_ends (z : fractionalPackingOfWords_aux_bags C) (j : Fin l) (s : Bool) : C.Trace j :=
  fun i ↦ (if s then C.S.sign j i else 1) * C.S.edgeTrace z j s i

private theorem fractionalPackingOfWords_aux_ends_congr {y z : fractionalPackingOfWords_aux_bags C} {j s}
    (h : y (endpoint C.S.tree j s) = z (endpoint C.S.tree j s)) :
    fractionalPackingOfWords_aux_ends C y j s = fractionalPackingOfWords_aux_ends C z j s := by
  funext i
  simp [fractionalPackingOfWords_aux_ends,SignedSumTree.edgeTrace,SumTree.trace,h]

theorem fractionalPackingOfWords_aux_partitionSum [AddCommGroup G] (f : Fin n → G) :
    ∑ e, f e = (∑ e : fractionalPackingOfWords_aux_home C, f e) +
      ∑ j : fractionalPackingOfWords_aux_arm C, ∑ e : C.S.shore j.val (C.side j.val), f e := by
  let Z := Σ j : fractionalPackingOfWords_aux_arm C, C.S.shore j.val (C.side j.val)
  let p : fractionalPackingOfWords_aux_home C ⊕ Z → Fin n := Sum.elim Subtype.val (fun u ↦ u.2.val)
  have bij : Function.Bijective p := by
    have ne (u : Z) : (C.S.real u.2.val).1 ≠ C.sink :=
      fun h ↦ fractionalPackingOfWords_aux_outside C u.1 (h ▸ (show (C.S.real u.2.val).1 ∈ fractionalPackingOfWords_aux_branch C u.1 from u.2.property))
    constructor
    · rintro (e|⟨j,e⟩) (f|⟨k,f⟩) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact (ne ⟨k,f⟩ ((congrArg (fun i ↦ (C.S.real i).1) he.symm).trans e.property)).elim
      · exact (ne ⟨j,e⟩ ((congrArg (fun i ↦ (C.S.real i).1) he).trans f.property)).elim
      change e.val = f.val at he
      have eq := (fractionalPackingOfWords_aux_partition C _ (ne ⟨k,f⟩)).unique (y₁ := j) (y₂ := k)
        (by rw [← he]; exact e.property) f.property
      subst k
      have : e = f := Subtype.ext he
      rw [this]
    intro e
    by_cases h : (C.S.real e).1 = C.sink
    · exact ⟨.inl ⟨e,h⟩,rfl⟩
    obtain ⟨j,hj,_⟩ := fractionalPackingOfWords_aux_partition C _ h
    exact ⟨.inr ⟨j,⟨e,hj⟩⟩,rfl⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective p bij) f,Fintype.sum_sum_type]
  unfold Z
  rw [Fintype.sum_sigma]
  rfl

theorem fractionalPackingOfWords_aux_paste
    (z : fractionalPackingOfWords_aux_bags C) (kz : C.S.A C.sink *ᵥ z C.sink = 0)
    (x : ∀ j : fractionalPackingOfWords_aux_arm C, C.Vector j.val) (cx : ∀ j, C.Choice j.val (x j))
    (joint : ∀ j, C.trace j.val (x j) = fractionalPackingOfWords_aux_ends C z j.val (!C.side j.val)) :
    ∃ y : fractionalPackingOfWords_aux_full C.S, C.S.Coupled Set.univ y ∧
      (∀ e : fractionalPackingOfWords_aux_home C, fractionalPackingOfWords_aux_real C.S y e.val = z (C.S.real e.val).1 (C.S.real e.val).2) ∧
      ∀ j : fractionalPackingOfWords_aux_arm C, ∀ e : C.S.shore j.val (C.side j.val),
        fractionalPackingOfWords_aux_real C.S y e.val = x j (.inl e) := by
  choose w kw rw' aw ew using fun (j : fractionalPackingOfWords_aux_arm C) ↦ fractionalPackingOfWords_aux_local (cx j).1
  let p (u : Fin b) (hu : u ≠ C.sink) := (fractionalPackingOfWords_aux_partition C u hu).choose
  let y : fractionalPackingOfWords_aux_bags C := fun u ↦ if hu : u = C.sink then z u else w (p u hu) u
  have center (u) (h : u = C.sink) : y u = z u := dite_eq_left h
  have branch (j : fractionalPackingOfWords_aux_arm C) (u) (h : u ∈ fractionalPackingOfWords_aux_branch C j) : y u = w j u := by
    have out : u ≠ C.sink := fun e ↦ fractionalPackingOfWords_aux_outside C j (e ▸ h)
    have eq : j = p u out := (fractionalPackingOfWords_aux_partition C u out).choose_spec.2 _ h
    simp [y,dite_eq_right out,← eq]
  have ker (u) : C.S.A u *ᵥ y u = 0 := by
    by_cases h : u = C.sink
    · subst u; rw [center _ rfl]; exact kz
    obtain ⟨j,hj,_⟩ := fractionalPackingOfWords_aux_partition C u h
    rw [branch j _ hj]
    exact kw _ _ hj
  have matchEdge (i) : fractionalPackingOfWords_aux_ends C y i false = fractionalPackingOfWords_aux_ends C y i true := by
    by_cases hi : C.IsArm i
    · let j : fractionalPackingOfWords_aux_arm C := ⟨i,hi⟩
      have e : fractionalPackingOfWords_aux_ends C y i (C.side i) = fractionalPackingOfWords_aux_ends C y i (!C.side i) := by
        rw [fractionalPackingOfWords_aux_ends_congr C (branch j _ ((fractionalPackingOfWords_aux_atArm C j j).mpr rfl)),
          fractionalPackingOfWords_aux_ends_congr C (center _ hi),← joint j]
        funext q
        change _ * C.S.edgeTrace (w j) i (C.side i) q =
          _ * x j (.inr (fractionalPackingOfWords_aux_boundary C.S i (C.side i) q))
        rw [ew]
      cases h : C.side i <;> rw [h] at e
      · exact e
      exact e.symm
    have out : C.S.tree.parent i ≠ C.sink := by
      intro e
      cases h : C.side i
      · exact C.inward i (by rw [h]; exact e)
      exact hi (by unfold CentralBag.IsArm; rw [h]; exact e)
    obtain ⟨j,hj,_⟩ := fractionalPackingOfWords_aux_partition C _ out
    have diff : j.val ≠ i := fun e ↦ hi (e ▸ j.property)
    have hk := (fractionalPackingOfWords_aux_between C j i diff false true).mp hj
    rw [fractionalPackingOfWords_aux_ends_congr C (j := i) (s := false) (branch j _ hj),
      fractionalPackingOfWords_aux_ends_congr C (j := i) (s := true) (branch j _ hk)]
    funext q
    simpa [fractionalPackingOfWords_aux_ends] using aw j i hj hk q
  obtain ⟨v,hv,r,_⟩ := fractionalPackingOfWords_aux_assemble y ker (fun i q ↦ by
    simpa [fractionalPackingOfWords_aux_ends] using congrFun (matchEdge i) q)
  refine ⟨v,hv,fun e ↦ ?_,fun j e ↦ ?_⟩
  · rw [r,center _ e.property]
  rw [r,branch j _ e.property]
  exact rw' j e

end Branches

section Menus

open Finset StableBoxApp

/-- Each real column is a singleton, and each arm contributes its incident
copy of the separator. The common sign puts both endpoint readings in the
same coordinates. -/
structure fractionalPackingOfWords_aux_board (I : Type) (a : ℕ) (G : Type) where
  d : I → ℕ
  arity : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = 3
  col : ∀ i, Fin (d i) → Fin a
  place : Function.Bijective (fun u : Σ i, Fin (d i) ↦ col u.1 u.2)
  sign : ∀ i, Fin (d i) → ℤ
  uniform : ∀ i, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ j, sign i j = e
  menu : ∀ i, (Fin (d i) → ℤ) → Set G
  high : ∀ i, (Fin (d i) → ℤ) → Prop

variable {a : ℕ} {I : Type} (P : fractionalPackingOfWords_aux_board I a G)

def fractionalPackingOfWords_aux_read (i : I) : (Fin a → ℤ) →+ (Fin (P.d i) → ℤ) where
  toFun x q := P.sign i q * (if P.d i = 1 then x (P.col i q) else
    x (P.col i (SignedGraph.next (SignedGraph.next q))) - x (P.col i q))
  map_zero' := by ext; simp
  map_add' := by
    intro x y
    ext q
    simp only [Pi.add_apply]
    split <;> ring

variable [AddCommGroup G]

/-- One menu request and a bounded number of high requests. -/
def fractionalPackingOfWords_aux_bundle (N : ℕ) (i : I) (t : Fin (P.d i) → ℤ) (b : G) : Prop :=
  ∃ u c, c ∈ P.menu i u ∧
    ∃ (k : ℕ) (_ : k ≤ N) (v : Fin k → Fin (P.d i) → ℤ) (z : Fin k → G),
      (∀ j, P.high i (v j)) ∧ (∀ j, z j ∈ P.menu i (v j)) ∧
      t = u + ∑ j, v j ∧ b = c + ∑ j, z j

structure fractionalPackingOfWords_aux_rules [Fintype I] (K : (Fin a → ℤ) → Prop) (N : ℕ) (D : Set G) : Prop where
  zero : ∀ i, P.menu i 0 = {0}
  root : ∀ i t c, c ∈ P.menu i t → t = 0 ∨ IsRoot t
  fixed : ∀ i t, P.high i t → IsRoot t ∧ (P.menu i t).Subsingleton
  combine : ∀ i (k : ℕ) (t : Fin k → Fin (P.d i) → ℤ) (c : Fin k → G),
    (∀ j, c j ∈ P.menu i (t j)) → ((∑ j, t j) = 0 ∨ IsRoot (∑ j, t j)) →
      (∑ j, c j) ∈ P.menu i (∑ j, t j)
  lift : ∀ y, K y → ∀ c : I → G, (∀ i, fractionalPackingOfWords_aux_bundle P N i (fractionalPackingOfWords_aux_read P i y) (c i)) → (∑ i, c i) ∈ D

def fractionalPackingOfWords_aux_low (i : I) (t : Fin (P.d i) → ℤ) := t ≠ 0 ∧ ¬P.high i t

structure fractionalPackingOfWords_aux_family [Fintype I] (K : (Fin a → ℤ) → Prop) (A : AddSubgroup G)
    {J : Type} [Fintype J] (x : J → Fin a → ℤ) (c : J → I → G) (w : J → ℝ) (B : ℝ) : Prop where
  ker : ∀ j, K (x j)
  mem : ∀ j i, c j i ∈ P.menu i (fractionalPackingOfWords_aux_read P i (x j))
  mark : ∀ j, ∑ i, c j i ∉ A
  nonneg : ∀ j, 0 ≤ w j
  load : ∀ i, (∑ j with fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x j)), w j) ≤ B

variable [Fintype I] {P} {K : (Fin a → ℤ) → Prop} {N : ℕ} {D : Set G}

theorem fractionalPackingOfWords_aux_collect (rules : fractionalPackingOfWords_aux_rules P K N D) (i : I)
    {J : Type} (S : Finset J) (t : J → Fin (P.d i) → ℤ) (c : J → G)
    (mem : ∀ j ∈ S, c j ∈ P.menu i (t j))
    (short : let v := ∑ j ∈ S with ¬P.high i (t j), t j
             v = 0 ∨ IsRoot v)
    (count : (S.filter fun j ↦ P.high i (t j)).card ≤ N) :
    fractionalPackingOfWords_aux_bundle P N i (∑ j ∈ S, t j) (∑ j ∈ S, c j) := by
  let L := S.filter fun j ↦ ¬P.high i (t j)
  let H := S.filter fun j ↦ P.high i (t j)
  let e (U : Finset J) := U.equivFin.symm
  have total (U : Finset J) {E : Type} [AddCommMonoid E] (f : J → E) :
      ∑ j, f (e U j).val = ∑ j ∈ U, f j :=
    (Equiv.sum_comp (e U) (fun j ↦ f j.val)).trans (sum_attach U f)
  have low : ∑ j ∈ L, c j ∈ P.menu i (∑ j ∈ L, t j) := by
    rw [← total L,← total L]
    apply rules.combine i L.card (fun j ↦ t (e L j).val) (fun j ↦ c (e L j).val)
      (fun j ↦ mem _ (mem_filter.mp (e L j).property).1)
    rw [total L]
    exact short
  refine ⟨_,_,low,H.card,count,(fun j ↦ t (e H j).val),(fun j ↦ c (e H j).val),
    fun j ↦ (mem_filter.mp (e H j).property).2,
    fun j ↦ mem _ (mem_filter.mp (e H j).property).1,?_,?_⟩
  · rw [total H,add_comm]
    exact (sum_filter_add_sum_filter_not S (fun j ↦ P.high i (t j)) t).symm
  rw [total H,add_comm]
  exact (sum_filter_add_sum_filter_not S (fun j ↦ P.high i (t j)) c).symm

theorem fractionalPackingOfWords_aux_joint (rules : fractionalPackingOfWords_aux_rules P K N D)
    {J : Type} (S : Finset J) (le : S.card ≤ N)
    (x : J → Fin a → ℤ) (c : J → I → G)
    (ker : K (∑ j ∈ S, x j))
    (mem : ∀ j ∈ S, ∀ i, c j i ∈ P.menu i (fractionalPackingOfWords_aux_read P i (x j)))
    (sep : ∀ i, ∀ j ∈ S, ∀ k ∈ S, fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x j)) →
        fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x k)) → j = k) :
    (∑ j ∈ S, ∑ i, c j i) ∈ D := by
  rw [sum_comm]
  apply rules.lift _ ker
  intro i
  rw [map_sum]
  refine fractionalPackingOfWords_aux_collect rules i S (fun j ↦ fractionalPackingOfWords_aux_read P i (x j)) (fun j ↦ c j i)
    (fun j hj ↦ mem j hj i) ?_ ((card_filter_le _ _).trans le)
  let L := S.filter (fun j ↦ ¬P.high i (fractionalPackingOfWords_aux_read P i (x j)))
  by_cases hit : ∃ j ∈ L, fractionalPackingOfWords_aux_read P i (x j) ≠ 0
  · obtain ⟨j,hj,ne⟩ := hit
    obtain ⟨js,nh⟩ := mem_filter.mp hj
    have eq : ∑ k ∈ L, fractionalPackingOfWords_aux_read P i (x k) = fractionalPackingOfWords_aux_read P i (x j) := by
      refine sum_eq_single_of_mem _ hj (fun k hk diff ↦ ?_)
      obtain ⟨ks,nk⟩ := mem_filter.mp hk
      exact Classical.byContradiction fun nz ↦ diff (sep i k ks j js ⟨nz,nk⟩ ⟨ne,nh⟩)
    exact eq.symm ▸ rules.root i _ _ (mem j js i)
  exact Or.inl (sum_eq_zero fun j hj ↦ Classical.byContradiction fun ne ↦ hit ⟨j,hj,ne⟩)

omit [Fintype I] in
theorem fractionalPackingOfWords_aux_cover {J : Type} [Fintype J] {w : J → ℝ} {B : ℝ}
    (nn : ∀ j, 0 ≤ w j) (X : I → J → Prop) (load : ∀ i, ∑ j with X i j, w j ≤ B)
    (F : Finset I) (hit : ∀ j, ∃ i ∈ F, X i j) : ∑ j, w j ≤ F.card * B := by
  calc
    _ ≤ ∑ j, ∑ i ∈ F, if X i j then w j else 0 := by
      apply sum_le_sum
      intro j _
      obtain ⟨i,hi,h⟩ := hit j
      exact (ite_eq_left h).symm.trans_le (single_le_sum (f := fun i ↦ if X i j then w j else 0)
        (fun _ _ ↦ by split <;> simp [nn]) hi)
    _ ≤ ∑ _i ∈ F, B := by
      rw [sum_comm]
      exact sum_le_sum fun i _ ↦ by rw [← sum_filter]; exact load i
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem fractionalPackingOfWords_aux_select {A : AddSubgroup G}
    (rules : fractionalPackingOfWords_aux_rules P K N D) {x : Fin a → ℤ} {c : I → G}
    (mem : ∀ i, c i ∈ P.menu i (fractionalPackingOfWords_aux_read P i x)) (mark : ∑ i, c i ∉ A)
    {J : Type} [Fintype J] (y : J → Fin a → ℤ)
    (hit : ∀ i, fractionalPackingOfWords_aux_read P i x ≠ 0 → ∃! j, fractionalPackingOfWords_aux_read P i (y j) ≠ 0)
    (same : ∀ j i, fractionalPackingOfWords_aux_read P i (y j) ≠ 0 → fractionalPackingOfWords_aux_read P i (y j) = fractionalPackingOfWords_aux_read P i x) :
    ∃ j, ∃ d : I → G, (∀ i, d i ∈ P.menu i (fractionalPackingOfWords_aux_read P i (y j))) ∧ ∑ i, d i ∉ A := by
  let d : J → I → G := fun j i ↦ if fractionalPackingOfWords_aux_read P i (y j) = 0 then 0 else c i
  have good (j i) : d j i ∈ P.menu i (fractionalPackingOfWords_aux_read P i (y j)) := by
    unfold d
    split
    · rw [‹fractionalPackingOfWords_aux_read P i (y j) = 0›,rules.zero]; rfl
    rw [same j i ‹_›]
    exact mem i
  have total (i) : ∑ j, d j i = c i := by
    by_cases h : fractionalPackingOfWords_aux_read P i x = 0
    · have eq : c i = 0 := by simpa only [h,rules.zero,Set.mem_singleton_iff] using mem i
      simp [d,eq]
    obtain ⟨j,hj,only⟩ := hit i h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact ite_eq_right hj
    intro k _ ne
    exact ite_eq_left (Classical.byContradiction fun h ↦ ne (only k h))
  by_contra! bad
  apply mark
  simp_rw [← total]
  rw [sum_comm]
  exact A.sum_mem (fun j _ ↦ bad j (d j) (good j))

end Menus
end GroupOptimization.DeltaModularIP.StableBox
end
