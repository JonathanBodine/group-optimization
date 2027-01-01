import GeneralDeltaIP.AstraRegular.GridNormal

/-! # Outside columns, weighted masks, and cell density -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}

/-- Express column e as a sum of generators in Y. -/
def Describes [Fintype E] (U : Space 𝕜 E) (Y L : Set E) (M : E → Bits 𝕜 E) : Prop :=
  ∀ e ∈ L, e ∉ Y ∧ Y.indicator (M e) - Pi.single e 1 ∈ dual U

def used (L : Set E × Set E → Set E) (P : Set (Set E)) := ⋃₀ (L '' tests P)

def signsAt (M : E → Bits 𝕜 E) (I : Set E) (x : E) := I.indicator (fun e ↦ M e x)

def patternsAt (M : E → Bits 𝕜 E) (I C : Set E) := signsAt M I '' C

def cellAt (M : E → Bits 𝕜 E) (I C : Set E) (s : Bits 𝕜 E) := {x ∈ C | signsAt M I x = s}

def varies (M : E → Bits 𝕜 E) (C : Set E) (e : E) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, M e x ≠ M e y

def Visible (M : E → Bits 𝕜 E) (I C : Set E) (e : E) : Prop :=
  ∃ s ∈ patternsAt M I C, varies M (cellAt M I C s) e

def FewCells (M : E → Bits 𝕜 E) (L : Set E × Set E → Set E) (P : Set (Set E)) (a : ℕ) : Prop :=
  ∀ C ∈ P, (patternsAt M (used L (P \ {C})) C).ncard ≤ a

def ColumnMasks (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (Y I : Set E),
    Disjoint Y I → I ⊆ hull U Y → ∃ M, Describes U Y I M

def CellDensity (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n a : ℕ, Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E))
    (I : Set E) (M : E → Bits 𝕜 E),
    OmitBoth n U → Direct U P → Describes U (⋃₀ P) I M →
    {C ∈ P | a < (patternsAt M I C).ncard}.ncard ≤ a * I.ncard

def InvisibleCount (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (Y C L I : Set E) (M : E → Bits 𝕜 E),
    C ⊆ Y → Describes U Y L M → rk (center U (Y \ C)) L = L.ncard →
    {e ∈ L | ¬ Visible M I C e}.ncard ≤ Fintype.card 𝕜 ^ (patternsAt M I C).ncard

def AvoidChoice : Prop :=
  ∀ {T : Type} [Fintype T] (P : Set T) (B : Set T → Set T) (m d : ℕ),
    (∀ S ⊆ P, S.ncard ≤ m → (B S).ncard ≤ d) →
    m*(m+d) < P.ncard →
    ∃ Q ⊆ P, Q.ncard = m ∧ ∀ C ∈ Q, C ∉ B (Q \ {C})

end

section

variable {E : Type}

def nonincident (L : Set E × Set E → Set E) (P : Set (Set E)) (C : Set E) :=
  used L (P \ {C})

def VisiblePairs (M : E → Bits 𝕜 E) (L : Set E × Set E → Set E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → ∃ e ∈ L (C,D),
    Visible M (nonincident L P C) C e ∧ Visible M (nonincident L P D) D e

def MasksSmall (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n a c m : ℕ, Sparse 𝕜 n a → ∃ k : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E)
    (P : Set (Set E)) (L : Set E × Set E → Set E) (M : E → Bits 𝕜 E),
    OmitBoth n U → Direct U P → Assigned U (⋃₀ P) (tests P) L c →
    Describes U (⋃₀ P) (used L P) M → k ≤ P.ncard →
    ∃ Q ⊆ P, Q.ncard = m ∧ FewCells M L Q a

def SeeBoth (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P Q : Set (Set E)) (L : Set E × Set E → Set E)
    (M : E → Bits 𝕜 E) (a c : ℕ),
    Assigned U (⋃₀ P) (tests P) L c → Describes U (⋃₀ P) (used L P) M →
    Q ⊆ P → FewCells M L Q a → 2 * Fintype.card 𝕜 ^ a < c → VisiblePairs M L Q

def Rectangle : Prop :=
  ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
    ∀ {T : Type} [Fintype T] (P : Set T) (color : T → T → Fin a),
      m ≤ P.ncard → ∃ A ⊆ P, ∃ B ⊆ P, Disjoint A B ∧ A.ncard = l ∧ B.ncard = r ∧
        ∃ i, ∀ x ∈ A, ∀ y ∈ B, color x y = i

structure CellChoice (M : E → Bits 𝕜 E) (I : Set E) (P A B : Set (Set E)) (W : Set E → Set E) :
    Prop where
  sub : A ∪ B ⊆ P
  sep : Disjoint A B
  cells : ∀ C ∈ A ∪ B, W C ⊆ C ∧ (W C).Nonempty
  edges : ∀ C ∈ A, ∀ D ∈ B, ∃ e ∈ I, varies M (W C) e ∧ varies M (W D) e ∧
    ∀ J ∈ A ∪ B, J ≠ C → J ≠ D → ¬ varies M (W J) e

def PickCells (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
    ∀ {E : Type} [Fintype E] (Q : Set (Set E)) (M : E → Bits 𝕜 E)
      (L : Set E × Set E → Set E),
      m ≤ Q.ncard → FewCells M L Q a → VisiblePairs M L Q →
      ∃ (A B : Set (Set E)), ∃ W, A.ncard = l ∧ B.ncard = r ∧ CellChoice M (used L Q) Q A B W

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {Y I C L : Set E} {e : E}

theorem mask_exists (out : e ∉ Y) (span : e ∈ hull U Y) :
    ∃ S ⊆ Y, Dep U (insert e S) := by
  let V := center (dual U) (insert e Y)ᶜ
  have rank : rk V {e} = 1 := by
    have a := nullity_add_dual_rank U (insert e Y)
    have b := nullity_add_dual_rank U Y
    have c := Outside.pin_rank (dual U) (insert e Y)ᶜ {e}
    have eq : {e} ∪ (insert e Y)ᶜ = Yᶜ := by
      ext i
      by_cases hi : i = e <;> simp [hi,out]
    rw [eq] at c
    change rk U (insert e Y) = rk U Y at span
    unfold nullity at a b
    rw [Set.ncard_insert_of_notMem out,span] at a
    have := Capacity.card U Y
    unfold V
    omega
  have live := rank_one_iff.mp rank
  rw [mem_hull] at live
  push Not at live
  obtain ⟨x,hx,nz⟩ := live
  have mem := mem_center_iff.mp hx.1
  refine ⟨activeOn Y x,fun _ m ↦ m.1,x,mem.1,?_⟩
  ext i
  simp only [activeOn,Set.mem_insert_iff,Set.mem_ofPred_eq,Set.mem_univ,true_and]
  by_cases hit : i = e
  · simp [hit,nz]
  by_cases hi : i ∈ Y
  · simp [hit,hi]
  simp [hit,hi,mem.2 i (by simp [hi,hit])]

theorem columnMasks : ColumnMasks 𝕜 := by
  intro E _ U Y I off span
  have get (e) (he : e ∈ I) := mask_exists (Set.disjoint_left.mp off.symm he) (span he)
  have exist (e) (he : e ∈ I) : ∃ v : Bits 𝕜 E, Y.indicator v - Pi.single e 1 ∈ dual U := by
    obtain ⟨S,sy,d⟩ := get e he
    obtain ⟨x,hx,support⟩ := d.word
    have nz := (support e).mpr (Set.mem_insert _ _)
    let v := (-(x e)⁻¹) • x
    refine ⟨v,?_⟩
    have eq : Y.indicator v - Pi.single e 1 = v := by
      ext i
      by_cases same : i = e
      · subst i
        simp [v,Set.disjoint_right.mp off he,nz]
      by_cases m : i ∈ Y
      · simp [m,same]
      have z : x i = 0 := not_ne_iff.mp fun h ↦ m (sy (((support i).mp h).resolve_left same))
      simp [m,same,v,z]
    rw [eq]
    exact (dual U).smul_mem _ hx
  choose! M val using exist
  exact ⟨M,fun e he ↦ ⟨Set.disjoint_left.mp off.symm he,val e he⟩⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {Y I C : Set E} {e : E}

theorem Describes.eval {M : E → Bits 𝕜 E} (h : Describes U Y I M) (he : e ∈ I)
    {x : Bits 𝕜 E} (hx : x ∈ U) : x e = response (x * M e) Y := by
  have val := mem_dual.mp (h e he).2 _ hx
  rw [dotProduct_sub,dotProduct_single,mul_one,sub_eq_zero] at val
  exact val.symm.trans (response_eq_dot _ _ _).symm

theorem Describes.pin {M : E → Bits 𝕜 E} (h : Describes U Y I M) (he : e ∈ I)
    (sub : C ⊆ Y) {x : Bits 𝕜 E} (hx : x ∈ center U (Y \ C)) :
    x e = response (x * M e) C := by
  rw [h.eval he hx.1,Last.decompose _ Y C,Set.inter_eq_right.mpr sub]
  rw [Last.vanish _ (Y \ C) (fun i hi ↦ by
    rw [Pi.mul_apply,(mem_center_iff.mp hx).2 i hi,zero_mul]),add_zero]

end

section

variable {E : Type} {P Q : Set (Set E)} {U : Space 𝕜 E} {Y I J : Set E}
    {M : E → Bits 𝕜 E} {L : Set E × Set E → Set E} {c : ℕ}

theorem used_mono (L : Set E × Set E → Set E) (sub : Q ⊆ P) : used L Q ⊆ used L P :=
  Set.sUnion_mono (Set.image_mono (fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩))

variable [Fintype E]

theorem Describes.subset (h : Describes U Y I M) (sub : J ⊆ I) : Describes U Y J M :=
  fun _ m ↦ h _ (sub m)

theorem Assigned.describe (a : Assigned U Y (tests P) L c) :
    ∃ M, Describes U Y (used L P) M := by
  apply columnMasks
  · apply Set.disjoint_left.mpr
    rintro e ey ⟨_,⟨q,hq,rfl⟩,he⟩
    exact Set.disjoint_left.mp (a.cols q hq).off ey he
  rintro e ⟨_,⟨q,hq,rfl⟩,he⟩
  exact (a.cols q hq).span he

namespace Masks

theorem size (a : Assigned U Y (tests P) L c) (K : Set (Set E × Set E))
    (sub : K ⊆ tests P) : (⋃₀ (L '' K)).ncard ≤ K.ncard * c := by
  induction K, K.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert q S fresh _ ih =>
    rw [Set.image_insert_eq, Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,
      Nat.succ_mul,Nat.add_comm _ c]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
      (a.size q (sub (Set.mem_insert _ _))).le (ih ((Set.subset_insert _ _).trans sub)))

theorem used_bound {m : ℕ} (a : Assigned U Y (tests P) L c) (sub : Q ⊆ P)
    (few : Q.ncard ≤ m) : (used L Q).ncard ≤ (m*m)*c := by
  have inc : tests Q ⊆ tests P := fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩
  have pairs : tests Q ⊆ Q ×ˢ Q := fun _ p ↦ ⟨p.1,p.2.1⟩
  refine (size a _ inc).trans (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard pairs).trans ?_))
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul few few

end Masks

end

section

namespace Cells


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)} {I : Set E}

/-- Restrict the dual words to the union of the selected circuits and the
test columns. In the primal this pins all other circuit labels. -/
theorem rank (dir : Direct U P) (sub : Q ⊆ P) (off : Disjoint (⋃₀ P) I) :
    rk (center (dual U) ((⋃₀ P) ∪ I)ᶜ) ((⋃₀ Q) ∪ I) ≤ Q.ncard + I.ncard := by
  let A := ⋃₀ (P \ Q)
  have union : A ∪ ⋃₀ Q = ⋃₀ P := by
    unfold A
    rw [← Set.sUnion_union,Set.sdiff_union_of_subset sub]
  have sep : Disjoint A (⋃₀ Q) := by
    apply Set.disjoint_left.mpr
    rintro i ⟨C,⟨c,nq⟩,ic⟩ ⟨D,d,id⟩
    exact Set.disjoint_left.mp (dir.apart C c D (sub d) (fun eq ↦ nq (eq.symm ▸ d))) ic id
  have dis := Set.disjoint_union_right.mpr
    ⟨sep,off.mono_left (show A ⊆ ⋃₀ P from Set.sUnion_mono Set.sdiff_subset)⟩
  have proj := projectedNullity U A ((⋃₀ Q) ∪ I) dis
  rw [← Set.union_assoc,union] at proj
  rw [← proj]
  let V := center U A
  have kept : Direct V Q := by
    have pin := (pinDirect U P dir).2 (P \ Q) Set.sdiff_subset
    have eq : P \ (P \ Q) = Q := by
      ext C
      have : C ∈ Q → C ∈ P := fun c ↦ sub c
      simp only [Set.mem_sdiff]
      tauto
    rwa [eq] at pin
  have base := Few.whole_bound kept.toPieces kept.bundle.whole
  have mono := Linking.mono V (show (⋃₀ Q) ⊆ (⋃₀ Q) ∪ I from Set.subset_union_left)
  have total := Set.ncard_union_le (⋃₀ Q) I
  change nullity V _ ≤ _
  unfold nullity at base ⊢
  omega

end Cells

end

section

namespace Cells


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)}
    {I A S : Set E} {M : E → Bits 𝕜 E} {a : ℕ}

theorem word (dep : Dep U S) (sub : S ⊆ A) :
    ∃ y ∈ center (dual U) Aᶜ, ∀ i, y i ≠ 0 ↔ i ∈ S := by
  obtain ⟨y,hy,support⟩ := dep.word
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,support⟩
  funext i
  change y i = 0
  by_contra nz
  exact i.property (sub ((support i).mp nz))

theorem same_signs (desc : Describes U (⋃₀ P) I M) {i j : E}
    (hi : i ∈ ⋃₀ P) (hj : j ∈ ⋃₀ P)
    (same : ∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x i = x j) :
    signsAt M I i = signsAt M I j := by
  funext e
  by_cases he : e ∈ I
  · obtain ⟨off,dep⟩ := desc e he
    have ie : i ≠ e := fun eq ↦ off (eq ▸ hi)
    have je : j ≠ e := fun eq ↦ off (eq ▸ hj)
    have hz : (⋃₀ P).indicator (M e) - Pi.single e 1 ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ := by
      refine mem_center_iff.mpr ⟨dep,fun t ht ↦ ?_⟩
      have out : t ∉ ⋃₀ P := fun h ↦ ht (.inl h)
      have ne : t ≠ e := fun eq ↦ ht (.inr (eq.symm ▸ he))
      simp [out,ne]
    simpa [signsAt,he,hi,hj,ie,je] using same _ hz
  simp [signsAt,he]

/-- Pick one label per selected pattern. Equality of dual readings first
identifies the circuit, then the pattern within that circuit. -/
theorem labels (dir : Direct U P) (desc : Describes U (⋃₀ P) I M)
    (sub : Q ⊆ P) (many : ∀ C ∈ Q, a < (patternsAt M I C).ncard) :
    ∃ f : Q × Fin (a+1) → E, (∀ i, f i ∈ i.1.val) ∧
      ∀ i j, (∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x (f i) = x (f j)) → i = j := by
  have choice (C : Q) : Nonempty (Fin (a+1) ↪ ↥(patternsAt M I C.val)) := by
    let _ : Fintype ↥(patternsAt M I C.val) := (C.val.toFinite.image (signsAt M I)).fintype
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact many C.val C.property
  let patternOf (C : Q) := Classical.choice (choice C)
  choose rep inside eq using fun (C : Q) (i : Fin (a+1)) ↦
    (show ∃ x ∈ C.val, signsAt M I x = (patternOf C i).val from (patternOf C i).property)
  refine ⟨fun i ↦ rep i.1 i.2,fun i ↦ inside _ _,?_⟩
  rintro ⟨C,i⟩ ⟨D,j⟩ same
  have c := sub C.property
  have d := sub D.property
  obtain ⟨y,hy,hit⟩ := word (dir.circuit _ c).dependency
    (show C.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
  have live := (hit _).mpr (inside C i)
  change ∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x (rep C i) = x (rep D j) at same
  rw [same y hy] at live
  have sameCircuit : C = D := by
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart _ c _ d ne) ((hit _).mp live) (inside D j)
  subst D
  have signs := same_signs desc (Set.subset_sUnion_of_mem c (inside C i))
    (Set.subset_sUnion_of_mem c (inside C j)) same
  rw [eq,eq] at signs
  have ij := (patternOf C).injective (Subtype.ext signs)
  rw [ij]

end Cells

end

section

theorem cellDensity : CellDensity 𝕜 := by
  intro n a sparse E _ U P I M excluded dir desc
  let Q := {C ∈ P | a < (patternsAt M I C).ncard}
  have sub : Q ⊆ P := fun _ c ↦ c.1
  have off : Disjoint (⋃₀ P) I := Set.disjoint_left.mpr fun _ hp hi ↦ (desc _ hi).1 hp
  let W := center (dual U) ((⋃₀ P) ∪ I)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  obtain ⟨f,inside,separate⟩ := Cells.labels (a := a) dir desc sub (fun _ c ↦ c.2)
  have inj : Injective f := fun i j eq ↦ separate i j fun x _ ↦ congrArg x eq
  have size : (Set.range f).ncard = Q.ncard * (a + 1) := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,
      Nat.card_prod,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fin]
  have inc : Set.range f ⊆ (⋃₀ Q) ∪ I := by
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨_,i.1.property,inside i⟩
  have rank := (Linking.mono W inc).trans (Cells.rank dir sub off)
  have live : ∀ e ∈ Set.range f, ∃ x ∈ W, x e ≠ 0 := by
    rintro _ ⟨i,rfl⟩
    have c := sub i.1.property
    obtain ⟨x,hx,hit⟩ := Cells.word (dir.circuit _ c).dependency
      (show i.1.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
    exact ⟨x,hx,(hit _).mpr (inside i)⟩
  have unique : ∀ e ∈ Set.range f, ∀ i ∈ Set.range f, (∀ x ∈ W, x e = x i) → e = i := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg f (separate i j same)
  have bound := (labelDensity n a sparse W _ exc live unique).trans (Nat.mul_le_mul_left a rank)
  rw [size,Nat.mul_succ,mul_comm Q.ncard a,Nat.mul_add] at bound
  exact Nat.le_of_add_le_add_left bound

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
