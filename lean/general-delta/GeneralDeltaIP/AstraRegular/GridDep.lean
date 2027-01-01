import GeneralDeltaIP.AstraRegular.GridCo

/-! # Circuit supports and selecting sparse suffixes -/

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

def band (C : ℕ → Set E) (a b : ℕ) : Set E := {x | ∃ i, a ≤ i ∧ i < b ∧ x ∈ C i}

structure Ordered (U : Space 𝕜 E) (C : ℕ → Set E) (e : E) (d : ℕ) : Prop where
  circuit : ∀ i < d, Circuit U (C i)
  apart : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (C i) (C j)
  avoid : ∀ i < d, e ∉ C i
  split : ∀ j ≤ d, overlap U (band C 0 j) (insert e (band C j d)) ≤ 1

def AppendMarked (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Space 𝕜 E) (C : ℕ → Set E) (D B : Set E)
    (e f : E) (d : ℕ), Ordered V C f d → Circuit U D → e ∉ D →
    Disjoint (insert e D) B → Compresses U V (insert e D) B f →
    ∃ L, Ordered U L e (d+1)

def OrderedCircuits (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n d : ℕ, 4 ≤ n → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (e : E),
      OmitBoth n U → r ≤ nullity U Set.univ → ∃ C : ℕ → Set E, Ordered U C e d

end

section

variable {E : Type}

structure Pieces (P : Set (Set E)) : Prop where
  nonempty : ∀ C ∈ P, C.Nonempty
  apart : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D

/-- Each block has trivial intersection with the span of all others. -/
def Skew (U : Space 𝕜 E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, overlap U C (⋃₀ (P \ {C})) = 0

/-- The blocks are circuits in the quotient by A, with mutually independent spans. -/
structure Blocks (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) : Prop extends Pieces P where
  outside : Disjoint A (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit (center U A) C
  skew : Skew (center U A) P
  price : overlap U A (⋃₀ P) ≤ 1

def ExtractBlocks (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C : ℕ → Set E) (e : E) (m : ℕ),
    1 ≤ m → Ordered U C e (1 + (m-1)*m) →
    ∃ A : Set E, ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P

def LevelBlocks (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) (d : ℕ),
    Blocks U A P → 2*d ≤ P.ncard + 1 →
    ∃ Q ⊆ P, Q.ncard = d ∧ Blocks U A Q ∧
      ∃ ε : ℕ, ε ≤ 1 ∧ ∀ C ∈ Q, overlap U A C = ε

end

section

variable {E : Type} [Fintype E]

/-- Linear dependencies on a set, extended by zero to the original labels. -/
def Dep (U : Space 𝕜 E) (S : Set E) : Prop :=
  ∃ x ∈ dual U, activeOn Set.univ x = S

/-- Every dependency is either zero or everywhere nonzero on each strand and any pair of different
strands together is a dependency.  -/
structure Bundle (U : Space 𝕜 E) (P : Set (Set E)) : Prop extends Pieces P where
  whole : ∀ S ⊆ ⋃₀ P, Dep U S → ∀ C ∈ P, S ∩ C = ∅ ∨ C ⊆ S
  pair : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Dep U (C ∪ D)

def CircuitSupport (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S : Set E),
    (Circuit U S → Dep U S) ∧
    (Dep U S → S.Nonempty → ∃ C ⊆ S, Circuit U C) ∧
    (∀ T, Disjoint S T → overlap U S T = 0 → Dep U (S ∪ T) → Dep U S ∧ Dep U T)

def BlockBundle (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) (ε : ℕ),
    Blocks U A P → (∀ C ∈ P, overlap U A C = ε) → Bundle U P

def BundleExtraction (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n d : ℕ, 4 ≤ n → 1 ≤ d → ∃ r : ℕ, 1 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E),
      OmitBoth n U → r ≤ nullity U Set.univ →
      ∃ P : Set (Set E), P.ncard = d ∧ Bundle U P

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {C : Set E}

theorem nullity_add_dual_rank (U : Space 𝕜 E) (S : Set E) :
    nullity U S + rk (dual U) Sᶜ = rk (dual U) Set.univ := by
  have d := Padded.dual_rank (dual U) S
  rw [dual_dual,← rank_univ] at d
  have := Capacity.card U S
  unfold nullity
  omega

theorem nullity_univ (U : Space 𝕜 E) :
    nullity U Set.univ = rk (dual U) Set.univ := by
  simpa only [Set.compl_univ,rank_empty,add_zero] using nullity_add_dual_rank U Set.univ

theorem overlap_add_nullity (U : Space 𝕜 E) (A : Set E) :
    overlap U A Aᶜ + nullity U A = rk (dual U) A := by
  have le := Capacity.subadd U A Aᶜ
  have d := Padded.dual_rank U A
  rw [← rank_univ] at d
  have := Capacity.card U A
  unfold overlap nullity
  rw [Set.union_compl_self] at le ⊢
  omega

omit [Fintype E] in
theorem Circuit.nonempty (h : Circuit U C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have := h.dep
    rw [Set.ncard_empty] at this
    omega
  exact ne

theorem Circuit.card_eq (h : Circuit U C) : C.ncard = rk U C + 1 := by
  obtain ⟨i,hi⟩ := h.nonempty
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hi).2 rfl⟩
  have bound := Linking.mono U strict.1
  rw [h.minimal _ strict,Set.ncard_sdiff_singleton_of_mem hi] at bound
  have := h.dep
  omega

theorem Circuit.nullity_eq (h : Circuit U C) : nullity U C = 1 := by
  unfold nullity
  rw [h.card_eq]
  omega

theorem Circuit.nullity_insert (h : Circuit U C) (e : E) :
    1 ≤ nullity U (insert e C) ∧ nullity U (insert e C) ≤ 2 := by
  by_cases hit : e ∈ C
  · rw [Set.insert_eq_of_mem hit,h.nullity_eq]
    omega
  have lo := Linking.mono U (Set.subset_insert e C)
  have hi := Capacity.subadd U {e} C
  have one := Capacity.card U {e}
  rw [Set.singleton_union] at hi
  rw [Set.ncard_singleton] at one
  unfold nullity
  rw [Set.ncard_insert_of_notMem hit,h.card_eq]
  omega

theorem Circuit.cocut (h : Circuit U C) : Cocut (Binary.dual U) Set.univ C := by
  have dim := nullity_add_dual_rank U C
  rw [h.nullity_eq,add_comm] at dim
  refine ⟨Set.subset_univ _,?_,by rwa [Set.sdiff_eq,Set.univ_inter]⟩
  rw [Set.sdiff_eq,Set.univ_inter]
  apply Set.Subset.antisymm _ (sub_hull _ _)
  intro i hi
  change rk (Binary.dual U) (insert i Cᶜ) = rk (Binary.dual U) Cᶜ at hi
  intro hit
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hit).2 rfl⟩
  have eq : (C \ {i})ᶜ = insert i Cᶜ := by ext; simp; tauto
  have full := nullity_add_dual_rank U (C \ {i})
  rw [nullity,h.minimal _ strict,eq,hi] at full
  omega

theorem circuitDual : CircuitDual 𝕜 := by
  intro E _ U C
  refine ⟨Circuit.cocut,fun co ↦ ?_⟩
  have dim := co.rank
  have flat := co.flat
  rw [Set.sdiff_eq,Set.univ_inter] at dim flat
  constructor
  · have eq := nullity_add_dual_rank U C
    unfold nullity at eq
    omega
  intro S strict
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp strict.2
  have sub : Cᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr strict.1
  have lt : rk (dual U) Cᶜ < rk (dual U) Sᶜ := by
    refine lt_of_le_of_ne (Linking.mono _ sub) ?_
    intro eq
    have ins := Set.insert_subset (show i ∈ Sᶜ from out) sub
    have mem : i ∈ hull (dual U) Cᶜ := le_antisymm
      ((Linking.mono _ ins).trans_eq eq.symm) (Linking.mono _ (Set.subset_insert _ _))
    exact ((show hull (dual U) Cᶜ = Cᶜ from flat).subset mem) hi
  have eq := nullity_add_dual_rank U S
  have := Capacity.card U S
  unfold nullity at eq
  omega

end

section

/-- The circuit already accounts for at least one unit of nullity, offsetting
the possible rank lost by pinning the marked coordinate in the dual. -/
theorem Circuit.overlap_insert {E : Type} [Fintype E] {U : Space 𝕜 E} {C : Set E}
    (h : Circuit U C) (e : E) :
    overlap U (insert e C) (insert e C)ᶜ ≤ rk (center (dual U) {e}) C := by
  have pin := Outside.pin_rank (dual U) {e} C
  rw [Set.union_comm,Set.singleton_union] at pin
  have one := Capacity.card (dual U) {e}
  rw [Set.ncard_singleton] at one
  have := overlap_add_nullity U (insert e C)
  have := (h.nullity_insert e).1
  omega

theorem selectCircuit [Fintype 𝕜] : SelectCircuit 𝕜 := by
  intro n k hn hk
  obtain ⟨r,small⟩ := smallCocircuit (𝕜 := 𝕜) n k hn hk
  refine ⟨r+1,?_⟩
  intro E _ U e excluded big
  let V := center (dual U) {e}
  have total : rk V Set.univ + rk (dual U) {e} = nullity U Set.univ := by
    rw [nullity_univ]
    exact Height.pinned_rank _ (Set.subset_univ _)
  have one := Capacity.card (dual U) {e}
  rw [Set.ncard_singleton] at one
  have flat : Flat V Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull V Set.univ)
  obtain ⟨C,cut,le⟩ := small V Set.univ
    (paddedExclusion n (dual U) {e} excluded.dual).1 flat (by omega)
  obtain ⟨lift,off⟩ := cut.unpin (Set.subset_univ _)
  have h := (circuitDual U C).mpr lift
  refine ⟨C,h,fun hit ↦ (off hit).2 rfl,(h.nullity_insert e).2,?_⟩
  exact (Nat.mul_le_mul_left k (h.overlap_insert e)).trans (le.trans (by omega))

end

section

namespace Sparse

variable {E : Type} [Fintype E]

/-- Cover the labels by the rank-one flats and one additional flat for loops. -/
theorem group (V : Space 𝕜 E) (D : Set E) (a : ℕ)
    (many : (pts V D + 1) * a < D.ncard) :
    ∃ S ⊆ D, a < S.ncard ∧ rk V S ≤ 1 := by
  let G := insert (hull V ∅) (Points V D)
  let part := fun P : Set E ↦ (D ∩ P).toFinset
  have cover : D.toFinset ⊆ G.toFinset.biUnion part := by
    intro i hi
    have id := Set.mem_toFinset.mp hi
    by_cases loop : i ∈ hull V ∅
    · exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert _ _),
        Set.mem_toFinset.mpr ⟨id,loop⟩⟩
    exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert_of_mem _
      (singleton_point (sub_hull V D id) loop)),Set.mem_toFinset.mpr ⟨id,sub_hull V {i} rfl⟩⟩
  by_contra! small
  have limit (P : Set E) (hp : P ∈ G.toFinset) : (part P).card ≤ a := by
    have low : rk V P ≤ 1 := by
      rcases Set.mem_toFinset.mp hp with rfl | point
      · rw [rank_hull,rank_empty]
        omega
      exact point.2.1.le
    change (D ∩ P).toFinset.card ≤ a
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact le_of_not_gt (fun gt ↦ (small _ Set.inter_subset_left gt).not_ge
      ((Linking.mono V Set.inter_subset_right).trans low))
  have bound := (card_le_card cover).trans (card_biUnion_le_card_mul G.toFinset part a limit)
  simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  have size : G.ncard ≤ pts V D + 1 := Set.ncard_insert_le _ _
  exact many.not_ge (bound.trans (Nat.mul_le_mul_right _ size))

theorem enough {a α p r u d : ℕ} (big : 4 * (a+1) ≤ u) (small : 4 * α * (a+1) * r ≤ u)
    (bound : p ≤ α * r) (count : u ≤ d + 2) :
    (p+1)*a < d := by
  have scaled : 4 * (α*r*(a+1)) ≤ u := by
    rw [show 4 * (α*r*(a+1)) = 4 * α * (a+1) * r by ring]
    exact small
  have le := Nat.mul_le_mul_right (a+1) bound
  rw [Nat.mul_succ p] at le
  rw [Nat.add_mul,one_mul]
  omega

end Sparse

theorem sparseSuffix [Fintype 𝕜] : SparseSuffix 𝕜 := by
  intro n a hn
  obtain ⟨α,pos,linear⟩ := density (𝕜 := 𝕜) n hn
  refine ⟨4*α*(a+1),?_,?_⟩
  · have := Nat.mul_le_mul_left (4*α) (show 1 ≤ a+1 by omega)
    omega
  intro E _ U A excluded big few small
  obtain ⟨J,sub,off,full,ind⟩ := rank_extend U A Aᶜ
  rw [Set.union_compl_self] at full
  have jr : rk U J = J.ncard := by
    have := Capacity.card U J
    have := Capacity.subadd U A J
    omega
  let D := (A ∪ J)ᶜ
  have count : nullity U Set.univ ≤ D.ncard + 2 := by
    have c := Set.ncard_add_ncard_compl (A ∪ J)
    rw [Set.ncard_union_eq off] at c
    unfold nullity at few ⊢
    rw [Set.ncard_univ]
    unfold D
    omega
  have rank : rk (center U J) D ≤ overlap U A Aᶜ := by
    have ds : D ⊆ Aᶜ := fun _ hi ha ↦ hi (Or.inl ha)
    have := Linking.mono (center U J) ds
    have eq := Outside.pin_rank U J Aᶜ
    rw [Set.union_eq_self_of_subset_right sub] at eq
    rw [overlap,Set.union_compl_self]
    omega
  have bound := (linear (center U J) (paddedExclusion n U J excluded).1 D).trans
    (Nat.mul_le_mul_left α rank)
  obtain ⟨S,inside,many,low⟩ := Sparse.group _ _ _ (Sparse.enough big small bound count)
  have dis : Disjoint (A ∪ J) S := Set.disjoint_left.mpr (fun _ h hs ↦ inside hs h)
  obtain ⟨asub,jsub⟩ := Set.disjoint_union_left.mp dis
  refine ⟨J ∪ S,Set.disjoint_union_right.mpr ⟨off,asub⟩,?_⟩
  have pin := Outside.pin_rank U J S
  rw [Set.union_comm] at pin
  have lo := Linking.mono U (show A ∪ J ⊆ A ∪ J ∪ S from Set.subset_union_left)
  rw [nullity,Set.ncard_union_eq jsub,overlap,← Set.union_assoc]
  omega

end

section

variable {E : Type} {C : ℕ → Set E} {i j a b c d : ℕ}

theorem band_subset (ha : a ≤ c) (hb : d ≤ b) : band C c d ⊆ band C a b := by
  rintro x ⟨k,hk,hk',hx⟩
  exact ⟨k,ha.trans hk,hk'.trans_le hb,hx⟩

theorem in_band (ha : a ≤ i) (hb : i < b) : C i ⊆ band C a b :=
  fun _ hx ↦ ⟨i,ha,hb,hx⟩

theorem band_nil (C : ℕ → Set E) (h : b ≤ a) : band C a b = ∅ := by
  ext x
  simp only [band,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
  rintro ⟨k,_,_,_⟩
  omega

theorem band_join (C : ℕ → Set E) (ab : a ≤ b) (bc : b ≤ c) :
    band C a b ∪ band C b c = band C a c := by
  refine Set.Subset.antisymm (Set.union_subset (band_subset le_rfl bc)
    (band_subset ab le_rfl)) ?_
  rintro x ⟨k,hk,hk',hx⟩
  rcases lt_or_ge k b with h|h
  · exact Or.inl ⟨k,hk,h,hx⟩
  · exact Or.inr ⟨k,h,hk',hx⟩

variable {U : Space 𝕜 E} {S T X Y : Set E}

theorem overlap_comm (U : Space 𝕜 E) (S T : Set E) : overlap U S T = overlap U T S := by
  rw [overlap,overlap,add_comm,Set.union_comm]

variable [Fintype E]

theorem overlap_right (U : Space 𝕜 E) (S T : Set E) : overlap U S T ≤ rk U T := by
  have := Linking.mono U (show S ⊆ S ∪ T from Set.subset_union_left)
  unfold overlap
  omega

theorem overlap_mono (U : Space 𝕜 E) (s : S ⊆ X) (t : T ⊆ Y) :
    overlap U S T ≤ overlap U X Y := by
  apply (Capacity.mono_left U _ s).trans
  rw [overlap_comm,overlap_comm U X Y]
  exact Capacity.mono_left U _ t

theorem overlap_pin (U : Space 𝕜 E) (X Y S : Set E) :
    overlap (center U S) X Y + overlap U S Y = overlap U (S ∪ X) Y := by
  have p := Outside.pin_rank U S X
  have q := Outside.pin_rank U S Y
  have r := Outside.pin_rank U S (X ∪ Y)
  rw [Set.union_comm] at p q
  rw [Set.union_comm _ S,← Set.union_assoc] at r
  have := Capacity.subadd (center U S) X Y
  have := Capacity.subadd U S Y
  have := Capacity.subadd U (S ∪ X) Y
  unfold overlap
  omega

theorem overlap_zero_iff (U : Space 𝕜 E) (S T : Set E) :
    overlap U S T = 0 ↔ rk U (S ∪ T) = rk U S + rk U T := by
  have := Capacity.subadd U S T
  unfold overlap
  omega

theorem nullity_mono (U : Space 𝕜 E) : Monotone (nullity U) := by
  intro S T h
  have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S
  rw [Set.inter_eq_right.mpr h] at size
  have gain := Capacity.subadd U S (T \ S)
  rw [Set.union_sdiff_cancel h] at gain
  have := Capacity.card U (T \ S)
  unfold nullity
  omega

end

section

variable {ι : Type} [Fintype ι] {V : Submodule 𝕜 (ι → 𝕜)}
    {H : Set ι}

theorem dual_center {x : ι → 𝕜} :
    x ∈ dual (center V H) ↔ ∃ z ∈ dual V, ∀ i ∉ H, z i = x i := by
  rw [center,dual_inf]
  constructor
  · intro hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨z,hz,fun i hi ↦ ?_⟩
    have mem : (Pi.single i 1 : ι → 𝕜) ∈ LinearMap.ker (restrictCoords 𝕜 H) := by
      apply LinearMap.mem_ker.mpr
      funext j
      have ne : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
      simp [ne]
    have zero := mem_dual.mp hw _ mem
    rw [single_dotProduct,one_mul] at zero
    simp [zero]
  rintro ⟨z,hz,eq⟩
  refine Submodule.mem_sup.mpr ⟨z,hz,x-z,mem_dual.mpr ?_,add_sub_cancel ..⟩
  intro y hy
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ H
  · have zero : y i = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨i,hi⟩
    rw [zero,zero_mul]
  simp [eq i hi]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T : Set E}

theorem Dep.word (s : Dep U S) : ∃ x ∈ dual U, ∀ i, x i ≠ 0 ↔ i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := s
  exact ⟨x,hx,fun i ↦ ⟨fun nz ↦ ⟨Set.mem_univ _,nz⟩,fun h ↦ h.2⟩⟩

theorem Dep.empty (U : Space 𝕜 E) : Dep U ∅ :=
  ⟨0,(dual U).zero_mem,by ext; simp [activeOn]⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T : Set E}

theorem Dep.add (s : Dep U S) (t : Dep U T) (dis : Disjoint S T) : Dep U (S ∪ T) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,ey⟩ := t.word
  refine ⟨x+y,(dual U).add_mem hx hy,?_⟩
  ext i
  by_cases hi : i ∈ S
  · have z : y i = 0 := Classical.byContradiction fun nz ↦ Set.disjoint_left.mp dis hi ((ey i).mp nz)
    simp [activeOn,z,ex,hi]
  have z : x i = 0 := Classical.byContradiction fun nz ↦ hi ((ex i).mp nz)
  simp [activeOn,z,ey,hi]

theorem Dep.pin (s : Dep U S) (T : Set E) : Dep (center U T) (S \ T) := by
  obtain ⟨x,hx,ex⟩ := s.word
  refine ⟨Tᶜ.indicator x,dual_center.mpr ⟨x,hx,fun i hi ↦
    (Set.indicator_of_mem (Set.mem_compl hi) x).symm⟩,?_⟩
  ext i
  by_cases hit : i ∈ T <;> simp [activeOn,hit,ex]

theorem Dep.unpin (s : Dep (center U T) S) (dis : Disjoint S T) :
    ∃ D ⊆ T, Dep U (S ∪ D) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,same⟩ := dual_center.mp hx
  refine ⟨T ∩ activeOn Set.univ y,Set.inter_subset_left,y,hy,?_⟩
  ext i
  by_cases hit : i ∈ T
  · have miss : i ∉ S := fun hi ↦ Set.disjoint_left.mp dis hi hit
    simp [miss,hit]
  simp [activeOn,hit,same i hit,ex]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T : Set E}

theorem Circuit.dependency (h : Circuit U S) : Dep U S :=
  h.cocut.word (Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _))

theorem Dep.exists_circuit (s : Dep U S) (ne : S.Nonempty) : ∃ C ⊆ S, Circuit U C := by
  obtain ⟨x,hx,rfl⟩ := s
  have flat : Flat (dual U) Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _)
  obtain ⟨C,sub,co⟩ := (coSupport _ _ flat).2.2 x hx ne
  exact ⟨C,sub,(circuitDual U C).mpr co⟩

/-- Zero overlap ensures that all readings on the first side survive pinning
the second side. -/
theorem project_center_of_overlap (zero : overlap U S T = 0) :
    project (center U T) S = project U S := by
  refine Submodule.eq_of_le_of_finrank_eq (project_mono inf_le_left _) ?_
  change rk (center U T) S = rk U S
  have := Outside.pin_rank U T S
  have := (overlap_zero_iff U S T).mp zero
  omega

theorem Dep.of_pin (s : Dep (center U T) S) (zero : overlap U S T = 0) : Dep U S := by
  obtain ⟨x,hx,eq⟩ := s
  refine ⟨x,mem_dual.mpr ?_,eq⟩
  intro y hy
  have mem : restrictCoords 𝕜 S y ∈ project (center U T) S :=
    (project_center_of_overlap zero).ge (mem_project.mpr ⟨y,hy,rfl⟩)
  obtain ⟨z,hz,same⟩ := mem_project.mp mem
  refine Eq.trans ?_ (mem_dual.mp hx z hz)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : i ∈ S
  · have sameAt : z i = y i := congrFun same ⟨i,hit⟩
    rw [sameAt]
  have off : x i = 0 := by
    by_contra nz
    exact hit (eq.subset ⟨Set.mem_univ _,nz⟩)
  rw [off,mul_zero,mul_zero]

theorem Dep.split (s : Dep U (S ∪ T)) (dis : Disjoint S T) (zero : overlap U S T = 0) :
    Dep U S ∧ Dep U T := by
  have left : Dep U S := by
    apply Dep.of_pin _ zero
    have eq : (S ∪ T) \ T = S := by
      ext i
      have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    rw [← eq]
    exact s.pin T
  refine ⟨left,?_⟩
  have eq : (S ∪ T) \ S = T := by
    ext i
    have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  apply Dep.of_pin _ (show overlap U T S = 0 by rwa [overlap_comm])
  rw [← eq]
  exact s.pin S

theorem circuitSupport : CircuitSupport 𝕜 := by
  intro E _ U S
  exact ⟨Circuit.dependency,Dep.exists_circuit,fun _ dis zero s ↦ s.split dis zero⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
