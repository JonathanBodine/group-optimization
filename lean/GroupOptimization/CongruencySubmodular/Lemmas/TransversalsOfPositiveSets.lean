module

public import Mathlib
public import GroupOptimization.Positive.Regions
public import GroupOptimization.Positive.Loss
public import GroupOptimization.Positive.OnePin
public import GroupOptimization.CongruencySubmodular.Families

/-!
# Section 3. Transversals of positive sets
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM

open scoped Classical Pointwise

open Transversals

/-- Lemma 3.1 (Unions of minimal positive sets). Each union belongs to L,
maximizes F among its submembers and has positive value whenever nonempty. -/
theorem unionsOfMinimalPositiveSets :
  ∀ (V : Type) [DecidableEq V] [Fintype V]
    (L : Finset (Finset V)) (_hL : RingFamily L) (_h0 : ∅ ∈ L)
    (F : Finset V → ℝ) (_hs : Supermodular L F) (_hz : F ∅ = 0)
    (𝓡 : Finset (Finset V)) (_minimal : ∀ X ∈ 𝓡, Transversals.MinimalPositive L F X),
    let U := 𝓡.biUnion id
    U ∈ L ∧ (∀ X ∈ L, X ⊆ U → F X ≤ F U) ∧ (U.Nonempty → 0 < F U) := by
  intro V _ _ L hL h0 F hs _ R hr
  have h (X) (hx : X ∈ R) := (hr X hx).1
  have hm (X) (hx : X ∈ R) : Positive.MinimalPositive L F X :=
    ⟨(h X hx).1, (h X hx).2, fun Y hy hlt ↦
      le_of_not_gt fun hp ↦ hlt.2 ((hr X hx).2 ⟨hy, hp⟩ hlt.1)⟩
  refine ⟨cover_mem hL.closed h0 (fun X hx ↦ (h X hx).1),
    fun _ hx ↦ cover_top hL.closed hs.reward hm hx, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨X, hx, _⟩ := mem_cover.mp hv
  exact (h X hx).2.trans_le (cover_top hL.closed hs.reward hm (h X hx).1 (subset_cover hx))

private theorem mem_survivors {V : Type} [DecidableEq V] {L : Finset (Finset V)}
    {F : Finset V → ℝ} {J X : Finset V} :
    X ∈ survivors L F J ↔ Positive.MinimalPositive L F X ∧ Disjoint X J := by
  constructor
  · intro h
    obtain ⟨hx, hm⟩ := Finset.mem_filter.mp h
    obtain ⟨hl, _, hd⟩ := mem_pin.mp hx
    exact ⟨⟨hl, hm.1.2, fun Y hy hlt ↦ le_of_not_gt fun hp ↦ hlt.2
      (hm.2 ⟨mem_pin.mpr ⟨hy, Finset.empty_subset _, hd.mono_left hlt.1⟩, hp⟩ hlt.1)⟩, hd⟩
  · rintro ⟨⟨hl, hp, hm⟩, hd⟩
    have hx := mem_pin.mpr ⟨hl, Finset.empty_subset _, hd⟩
    refine Finset.mem_filter.mpr ⟨hx, ⟨hx, hp⟩, fun Y hy hs ↦ ?_⟩
    by_contra hn
    exact hy.2.not_ge (hm Y (mem_pin.mp hy.1).1 ⟨hs, hn⟩)

private theorem survivor_minimal {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (F : Finset V → ℝ) (J : Finset V) :
    ∀ X ∈ survivors L F J, Transversals.MinimalPositive L F X := by
  intro X hx
  obtain ⟨⟨hl, hp, hm⟩, _⟩ := mem_survivors.mp hx
  refine ⟨⟨hl, hp⟩, fun Y hy hs ↦ ?_⟩
  by_contra hn
  exact hy.2.not_ge (hm Y hy.1 ⟨hs, hn⟩)

/-- Lemma 3.2 (Values after excluding elements). Assume 1 ≤ b ≤ τ, where τ is the
transversal number of the positive sets. Let J₀ attain the minimum ratio δ.
Then δ > 0, (3.1) bounds F(T_J) below for every J, and (3.2) bounds the loss
from intersecting X with Nᵥ. Both differences of cardinalities are taken in ℝ. -/
theorem valuesAfterExcludingElements :
  ∀ (V : Type) [DecidableEq V] [Fintype V]
    (L : Finset (Finset V)) (_hL : RingFamily L) (_h0 : ∅ ∈ L)
    (F : Finset V → ℝ) (_hs : Supermodular L F) (_hz : F ∅ = 0)
    (b : ℕ) (_hb : 1 ≤ b) (_hτ : ∀ P, Meets L F P → b ≤ P.card)
    (J₀ : Finset V) (_small : J₀.card < b) (δ : ℝ)
    (_attains : δ = F (T L F J₀) / (b - (J₀.card : ℝ)))
    (_minimum : ∀ J : Finset V, J.card < b → δ ≤ F (T L F J) / (b - (J.card : ℝ))),
    0 < δ ∧ (∀ J : Finset V, F (T L F J) ≥ (b - (J.card : ℝ)) * δ) ∧
    ∀ (v : V) (X : Finset V), X ∈ L → X ⊆ T L F J₀ →
      let N := T L F (insert v J₀)
      let M := F (T L F J₀)
      F X - F (X ∩ N) ≤ M - F N ∧ M - F N ≤ δ := by
  intro V _ _ L hL h0 F hs hz b _ hτ J₀ hsmall δ he hmin
  have htop (J : Finset V) :=
    unionsOfMinimalPositiveSets V L hL h0 F hs hz _ (survivor_minimal L F J)
  have pos (J : Finset V) (hj : J.card < b) : 0 < (b : ℝ) - J.card :=
    sub_pos.mpr (by exact_mod_cast hj)
  have hd : 0 < δ := by
    rw [he]
    apply div_pos _ (pos _ hsmall)
    by_contra! hn
    apply hsmall.not_ge
    apply hτ
    intro X hx hp
    by_contra ht
    obtain ⟨Y, hy, hm⟩ := exists_minimal_positive hx hp
    have hdis : Disjoint X J₀ := not_not.mp (mt Finset.not_disjoint_iff_nonempty_inter.mp ht)
    have hmem := mem_survivors.mpr ⟨hm, Disjoint.mono_left hy hdis⟩
    exact (hm.2.1.trans_le ((htop J₀).2.1 _ hm.1 (subset_cover hmem))).not_ge hn
  have low (J : Finset V) : (b - (J.card : ℝ)) * δ ≤ F (T L F J) := by
    by_cases h : J.card < b
    · rw [mul_comm]
      exact (le_div_iff₀ (pos J h)).mp (hmin J h)
    have hc : (b : ℝ) ≤ J.card := by exact_mod_cast le_of_not_gt h
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hd.le).trans
      (hz ▸ (htop J).2.1 _ h0 (Finset.empty_subset _) : (0 : ℝ) ≤ _)
  refine ⟨hd, low, fun v X hx hsub ↦ ?_⟩
  let N := T L F (insert v J₀)
  have hn : N ∈ L := (htop _).1
  have hn' : N ⊆ T L F J₀ := by
    apply Finset.biUnion_subset_biUnion_of_subset_left
    intro Y hy
    obtain ⟨hm, hd'⟩ := mem_survivors.mp hy
    exact mem_survivors.mpr ⟨hm, Disjoint.mono_right (Finset.subset_insert ..) hd'⟩
  constructor
  · have hu := (htop J₀).2.1 _ (hL.closed.union hx hn) (Finset.union_subset hsub hn')
    change F X - F (X ∩ N) ≤ F (T L F J₀) - F N
    change F (X ∪ N) ≤ F (T L F J₀) at hu
    linarith [hs.reward hx hn]
  · have hh := (eq_div_iff (pos _ hsmall).ne').mp he
    have hc : ((insert v J₀).card : ℝ) ≤ J₀.card + 1 := by
      exact_mod_cast Finset.card_insert_le v J₀
    nlinarith [low (insert v J₀)]

namespace Transversals

/-- Section 3.2. The nonzero characters of G are the nonzero homomorphisms
to ℚ/ℤ, written as `AddCircle (1 : ℚ)`. -/
abbrev NonzeroCharacter (G : Type) [AddCommGroup G] :=
  {χ : G →+ AddCircle (1 : ℚ) // χ ≠ 0}

/-- Lemma 3.3. Index the two occurrences of each nonzero character by 0 and 1.
By finite duality there are 2(m−1) indices. -/
abbrev Copies (G : Type) [AddCommGroup G] := NonzeroCharacter G × Fin 2

variable {V G : Type} [DecidableEq V] [AddCommGroup G] [Fintype G]

/-- Lemma 3.3. Standing assumptions for choosing profiles and forming disjoint sets.
The induction hypothesis is Theorem 1.2 for every smaller group. No transversal
of 𝓡 has fewer than 8(m−1) elements. Excluding any v costs at most δ. -/
structure Setting (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G)
    (J : Finset V) (δ : ℝ) : Prop where
  ring : RingFamily L
  empty : ∅ ∈ L
  supermodular : Supermodular L F
  normalized : F ∅ = 0
  zeroLabel : ∀ X ∈ L, (∑ v ∈ X, g v) = 0 → F X ≤ 0
  order : 2 ≤ Fintype.card G
  smaller : ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H < Fintype.card G →
    12 * (Fintype.card H - 1) ∈ transversalBounds H
  transversal : ∀ P : Finset V, (∀ X ∈ survivors L F J, (X ∩ P).Nonempty) →
    8 * (Fintype.card G - 1) ≤ P.card
  positive : 0 < δ
  loss : ∀ v, F (T L F J) - F (T L F (insert v J)) ≤ δ

/-- Lemma 3.3 (i) and (ii). U and the Nᵢ belong to L_J inside T. The disjoint
sets Dᵢ are detected by their assigned characters. U consists of the elements
of T missed by at most one Nᵢ. -/
structure DisjointSets (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G)
    (J : Finset V) (δ : ℝ) (U : Finset V) (D N : Copies G → Finset V) : Prop where
  member : U ∈ pin L ∅ J
  inside : U ⊆ T L F J
  subsets : ∀ i, D i ⊆ U
  disjoint : Pairwise fun i j ↦ Disjoint (D i) (D j)
  -- The first coordinate gives the character, the second selects one of its two copies.
  detected : ∀ i : Copies G,
    let χ := i.1.val
    χ (∑ v ∈ D i, g v) ≠ 0
  differences : ∀ i, D i = U \ N i ∧ N i ∈ pin L ∅ J ∧ N i ⊆ T L F J ∧
    F (N i) ≥ F (T L F J) - δ
  outside : ∀ v, v ∈ U ↔ v ∈ T L F J ∧ ∀ i j, v ∉ N i → v ∉ N j → i = j

end Transversals

namespace Transversals

/-- Embed the rational circle in the real circle. -/
private def circleMap : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Rat.castHom ℝ).toAddMonoidHom) (by
      intro q hq
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      change (↑((↑(n • (1 : ℚ))) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp⟩)

private theorem circleInjective : Function.Injective circleMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ q =>
    change (↑(q : ℝ) : AddCircle (1 : ℝ)) = 0 → (q : AddCircle (1 : ℚ)) = 0
    rw [AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn ⊢
    exact_mod_cast hn

variable {G : Type} [AddCommGroup G] [Fintype G]

private def complexify (χ : G →+ AddCircle (1 : ℚ)) : AddChar G ℂ :=
  AddChar.circleEquivComplex
    (AddCircle.toCircle_addChar.compAddMonoidHom (circleMap.comp χ))

private theorem pointInjective {x y : AddCircle (1 : ℚ)}
    (h : (AddCircle.toCircle (circleMap x) : ℂ) = AddCircle.toCircle (circleMap y)) : x = y :=
  circleInjective (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h))

private theorem complexify_inj : Function.Injective (complexify (G := G)) :=
  fun _ _ h ↦ AddMonoidHom.ext fun x ↦ pointInjective (congrArg (fun f : AddChar G ℂ ↦ f x) h)

/-- The embedding is onto by separation of points and the cardinality of the dual. -/
private theorem complexify_bij : Function.Bijective (complexify (G := G)) := by
  let H := G →+ AddCircle (1 : ℚ)
  let : Fintype H := Fintype.ofInjective complexify complexify_inj
  let e : G → AddChar H ℂ := fun x ↦ complexify
    { toFun := fun χ ↦ χ x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have he : Function.Injective e := by
    intro x y h
    apply sub_eq_zero.mp
    apply CharacterModule.eq_zero_of_character_apply
    intro χ
    rw [map_sub, sub_eq_zero]
    exact pointInjective (congrArg (fun f : AddChar H ℂ ↦ f χ) h)
  apply (Fintype.bijective_iff_injective_and_card complexify).mpr
  refine ⟨complexify_inj, le_antisymm (Fintype.card_le_of_injective _ complexify_inj) ?_⟩
  simpa only [AddChar.card_eq] using Fintype.card_le_of_injective _ he

private theorem eval_zero (χ : G →+ AddCircle (1 : ℚ)) (x : G) :
    complexify χ x = 1 ↔ χ x = 0 := by
  have hz : (AddCircle.toCircle (circleMap 0) : ℂ) = 1 := by simp
  change (AddCircle.toCircle (circleMap (χ x)) : ℂ) = 1 ↔ _
  exact ⟨fun h ↦ pointInjective (h.trans hz.symm), fun h ↦ by rw [h, hz]⟩

private def dualEquiv (G : Type) [AddCommGroup G] [Fintype G] :
    NonzeroCharacter G ≃ Test G :=
  (Equiv.ofBijective complexify complexify_bij).subtypeEquiv fun χ ↦ by
    change χ ≠ 0 ↔ complexify χ ≠ 1
    exact not_congr ⟨fun h ↦ AddChar.ext _ _ fun x ↦ (eval_zero χ x).mpr (by rw [h]; rfl),
      fun h ↦ AddMonoidHom.ext fun x ↦ (eval_zero χ x).mp (by rw [h]; rfl)⟩

private def copiesEquiv (G : Type) [AddCommGroup G] [Fintype G] :
    Copies G ≃ Test G × Bool := (dualEquiv G).prodCongr finTwoEquiv

end Transversals

namespace Transversals.Setting

variable {V G : Type} [DecidableEq V] [AddCommGroup G] [Fintype G]
    {L : Finset (Finset V)} {F : Finset V → ℝ} {g : V → G} {J : Finset V} {δ : ℝ}

private theorem hard (s : Setting L F g J δ) :
    Hard (survivors L F J) (8 * (Fintype.card G - 1) - 1) := by
  intro P hp
  by_contra! hn
  have := s.transversal P (fun X hx ↦ Finset.not_disjoint_iff_nonempty_inter.mp (hn X hx))
  have := s.order
  omega

private theorem inductionBound [Fintype V] (s : Setting L F g J δ) (χ : Test G) :
    RewardBound (Finset (Finset V)) (testKernel χ)
      (12 * (Fintype.card (testKernel χ) - 1)) := by
  have := testKernel_small χ
  have := s.order
  classical
  exact (s.smaller _ (by omega) _).reward

end Transversals.Setting

/-- Claim 3.A. The profile of v is the subfamily of 𝓡 containing v. -/
def profile {V : Type} [DecidableEq V] (𝓡 : Finset (Finset V)) (v : V) :=
  𝓡.filter fun X ↦ v ∈ X

/-- Claim 3.A (Choosing profiles). Assume the setting of the proof of Lemma 3.3,
with 𝓡 the minimal positive sets avoiding J. Assign two profiles to each nonzero
character. They are pairwise incomparable and the assigned character detects
the sum of the labels over the entire profile class C. -/
theorem choosingProfiles :
  ∀ (V G : Type) [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G)
    (J : Finset V) (δ : ℝ) (_setup : Setting L F g J δ),
    let 𝓡 := survivors L F J
    let C := fun p ↦ (T L F J).filter fun v ↦ profile 𝓡 v = p
    ∃ 𝓟 : Copies G → Finset (Finset V),
      (∀ i, (C (𝓟 i)).Nonempty) ∧ (Pairwise fun i j ↦ ¬ 𝓟 i ⊆ 𝓟 j) ∧
      ∀ i : Copies G,
        let χ := i.1.val
        χ (∑ v ∈ C (𝓟 i), g v) ≠ 0 := by
  intro V G _ _ _ _ L F g J δ s
  obtain ⟨X, hx, _⟩ := s.hard ∅ (Nat.zero_le _)
  have hn : X.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have pos := (mem_survivors.mp hx).1.2.1
    rw [he, s.normalized] at pos
    exact lt_irrefl _ pos
  have : Nonempty V := ⟨hn.choose⟩
  obtain ⟨f, hf, anti⟩ := assign _ (profile_supply s.ring.closed s.empty s.supermodular.reward
    s.normalized s.zeroLabel (fun _ hx ↦ (mem_survivors.mp hx).1) s.hard s.inductionBound)
    (S := ∅) (U := Finset.univ) (by
      rw [Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_prod, card_test,
        Fintype.card_bool, mul_comm])
  let e := copiesEquiv G
  refine ⟨fun i ↦ profile (survivors L F J) (f (e i)),
    fun i ↦ ⟨_, Finset.mem_filter.mpr ⟨(hf _ (Finset.mem_univ (e i))).1, rfl⟩⟩,
    fun i j h ↦ anti _ (Finset.mem_univ _) _ (Finset.mem_univ _) (e.injective.ne h), fun i h ↦ ?_⟩
  exact (hf _ (Finset.mem_univ (e i))).2.1 ((eval_zero i.1.val _).mpr h)

/-- Lemma 3.3 (Disjoint sets with nonzero labels). All 2(m−1) sets Dᵢ are pairwise
disjoint. Each nonzero character detects the labels of two assigned sets.
Each Dᵢ = U ∖ Nᵢ for some Nᵢ in L_J contained in T with F(Nᵢ) ≥ M − δ.
U consists of the elements of T missed by at most one Nᵢ. -/
theorem disjointSetsWithNonzeroLabels :
  ∀ (V G : Type) [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype G] (L : Finset (Finset V)) (F : Finset V → ℝ)
    (g : V → G) (J : Finset V) (δ : ℝ) (_setup : Setting L F g J δ),
    ∃ U D N, DisjointSets L F g J δ U D N := by
  intro V G _ _ _ _ L F g J δ s
  have hloss (v) : F (cover (survivors L F J)) - δ ≤
      F (cover (avoid (survivors L F J) {v})) := by
    have he : avoid (survivors L F J) {v} = survivors L F (insert v J) := by
      ext X
      simp only [mem_avoid, mem_survivors, Finset.disjoint_insert_right,
        Finset.disjoint_singleton_right]
      tauto
    rw [he]
    exact sub_le_comm.mp (s.loss v)
  obtain ⟨P, hp, ha, hd⟩ := choosingProfiles V G L F g J δ s
  choose v hv using hp
  let R := survivors L F J
  let e := copiesEquiv G
  have hprof (i) : Positive.profile R (v i) = P i := (Finset.mem_filter.mp (hv i)).2
  have assignment : Assigned R (Visible R g) Finset.univ ∅ (fun i ↦ v (e.symm i)) := by
    constructor
    · intro i _
      obtain ⟨j,rfl⟩ := e.surjective i
      simp only [Equiv.symm_apply_apply]
      refine ⟨(Finset.mem_filter.mp (hv j)).1, ?_, by simp⟩
      unfold Visible
      rw [hprof]
      exact fun h ↦ hd j ((eval_zero j.1.val _).mp h)
    · intro i _ j _ hij
      rw [hprof, hprof]
      exact ha (e.symm.injective.ne hij)
  obtain ⟨f,hf⟩ := tighten _ ⟨_,assignment⟩
  let N := fun i ↦ cover (avoid R {f i})
  let Q := (cover R).filter fun x ↦ ∀ i j, x ∉ N i → x ∉ N j → i = j
  have hq : ∀ x, x ∈ Q ↔ x ∈ cover R ∧ ∀ i j, x ∉ N i → x ∉ N j → i = j :=
    fun _ ↦ Finset.mem_filter
  have top := unionsOfMinimalPositiveSets V L s.ring s.empty F s.supermodular s.normalized
    _ (survivor_minimal L F J)
  have hn (i) : N i ∈ L := cover_mem s.ring.closed s.empty
    (fun _ hx ↦ (mem_survivors.mp (mem_avoid.mp hx).1).1.1)
  let r : Regions L F g δ :=
    ⟨cover R, Q, N, top.1, penult_mem s.ring.closed top.1 hn hq, hn,
      fun _ ↦ Finset.biUnion_subset_biUnion_of_subset_left id (Finset.filter_subset _ _),
      fun _ hx ↦ top.2.1 _ hx, fun i ↦ hloss (f i), hq, by
        intro i
        change (∑ v ∈ Q \ cover (avoid R {f i}), g v) ∉ testKernel i.1
        rw [region_expand (f := f) hq, sum_expand]
        exact hf.detect i⟩
  have he : r.T = T L F J := rfl
  have hpin {Y} (hy : Y ∈ L) (hsub : Y ⊆ r.T) : Y ∈ pin L ∅ J := by
    rw [he] at hsub
    refine mem_pin.mpr ⟨hy, Finset.empty_subset _, Finset.disjoint_left.mpr ?_⟩
    intro v hv
    obtain ⟨X, hx, hvx⟩ := mem_cover.mp (hsub hv)
    exact Finset.disjoint_left.mp (mem_survivors.mp hx).2 hvx
  refine ⟨r.Q, fun i ↦ r.region (e i), fun i ↦ r.N (e i), hpin r.hQ r.Q_subset_T,
    he ▸ r.Q_subset_T, fun _ ↦ r.region_subset _, fun _ _ h ↦ r.disjoint (e.injective.ne h),
    fun i h ↦ r.detect (e i) ((eval_zero _ _).mpr h), ?_, ?_⟩
  · intro i
    refine ⟨rfl, hpin (r.hN _) (r.sub _), ?_, ?_⟩
    · exact he ▸ r.sub _
    · have hc := r.cost (e i)
      rw [he] at hc
      exact hc
  · intro v
    rw [r.penult, he]
    refine and_congr_right fun _ ↦ ⟨fun h i j hi hj ↦ e.injective (h _ _ hi hj), ?_⟩
    intro h i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    exact fun ha hb ↦ congrArg e (h a b ha hb)

/-- Lemma 3.4 (Nonzero label at bounded cost). For nonnegative submodular c
on a ring family with largest member D of nonzero label, some v in D lets
every member X containing v admit a submember of nonzero label costing
at most twice c(X). Only D needs to be finite. -/
theorem nonzeroLabelAtBoundedCost {V G : Type*} [DecidableEq V] [AddCommGroup G]
    (D : Finset V) (𝓓 : Finset (Finset V)) (hD : D ∈ 𝓓) (subsets : ∀ X ∈ 𝓓, X ⊆ D)
    (ring : RingFamily 𝓓) (c : Finset V → ℝ) (nonneg : ∀ X ∈ 𝓓, 0 ≤ c X)
    (submodular : SubmodularOn 𝓓 c) (g : V → G) (nonzero : (∑ v ∈ D, g v) ≠ 0) :
    ∃ v ∈ D, ∀ X ∈ 𝓓, v ∈ X →
      ∃ Y ∈ 𝓓, Y ⊆ X ∧ (∑ u ∈ Y, g u) ≠ 0 ∧ c Y ≤ 2 * c X :=
  Positive.one_pin ring.closed submodular nonneg hD subsets g nonzero

/-- Lemma 3.5. The sumset starts at {0}. List order records the scanning order
and retains distinct occurrences of identical summands. -/
def sumset {G : Type} [AddCommGroup G] [DecidableEq G] (sets : List (Finset G)) :=
  sets.foldl (· + ·) ({0} : Finset G)

/-- Lemma 3.5. Scan the list in order. Keep a summand exactly when it enlarges
the sumset of the previously kept list. The second list records discards. -/
def greedySelection {G : Type} [AddCommGroup G] [DecidableEq G] (sets : List (Finset G)) :
    List (Finset G) × List (Finset G) :=
  sets.foldl (fun (kept, discarded) A ↦
    let B := sumset kept
    if B ⊂ B + A then (kept ++ [A], discarded) else (kept, discarded ++ [A])) ([], [])

theorem greedyStep {G : Type} [AddCommGroup G] [DecidableEq G] (s : List (Finset G))
    (B : Finset G) : greedySelection (s ++ [B]) =
      (let (k, d) := greedySelection s
       if sumset k ⊂ sumset k + B then (k ++ [B], d) else (k, d ++ [B])) := by
  simp [greedySelection]
  rfl

/-- Lemma 3.5 (Greedy selection of summands). For every order the kept list has
at most |A|−1 entries and sumset A. Each discarded summand lies in Stab(A). -/
theorem greedySelectionOfSummands :
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (sets : List (Finset G)) (_zero : ∀ B ∈ sets, 0 ∈ B),
    let A := sumset sets
    let (kept, discarded) := greedySelection sets
    kept.length ≤ A.card - 1 ∧ sumset kept = A ∧
      ∀ B ∈ discarded, ∀ a ∈ B, a ∈ AddAction.stabilizer G A := by
  intro G _ _ _ sets zero
  have contains (l : List (Finset G)) (hz : ∀ B ∈ l, 0 ∈ B) : 0 ∈ sumset l := by
    induction l using List.reverseRecOn with
    | nil => simp [sumset]
    | append_singleton l B ih =>
      have he : sumset (l ++ [B]) = sumset l + B := by simp [sumset]
      rw [he]
      exact Finset.subset_add_left _ (hz B (by simp)) (ih fun A h ↦ hz _ (by simp [h]))
  induction sets using List.reverseRecOn with
  | nil => simp [greedySelection, sumset]
  | append_singleton l B ih =>
    specialize ih (fun A h ↦ zero _ (List.mem_append_left _ h))
    have hb : 0 ∈ B := zero _ (by simp)
    have step (L : List (Finset G)) : sumset (L ++ [B]) = sumset L + B := by
      simp [sumset]
    rw [greedyStep, step]
    obtain ⟨k, d, he⟩ : ∃ k d, greedySelection l = (k, d) := ⟨_, _, rfl⟩
    rw [he] at ih ⊢
    dsimp only at ih ⊢
    obtain ⟨hs, hk, hd⟩ := ih
    rw [hk]
    have hsub := Finset.subset_add_left (sumset l) hb
    split
    · rename_i h
      have hpos : 0 < (sumset l).card := by
        exact Finset.card_pos.mpr ⟨0, contains l (fun A h ↦ zero _ (by simp [h]))⟩
      have := Finset.card_lt_card h
      refine ⟨by simp; omega, by rw [step, hk], ?_⟩
      intro C hc a ha
      rw [AddAction.mem_stabilizer_iff, ← Finset.singleton_add, ← add_assoc,
        Finset.singleton_add, AddAction.mem_stabilizer_iff.mp (hd C hc a ha)]
    · rename_i h
      have heq : sumset l = sumset l + B := Finset.Subset.antisymm hsub
        (not_not.mp fun hn ↦ h ⟨hsub, hn⟩)
      rw [← heq]
      refine ⟨hs, hk, ?_⟩
      intro C hc a ha
      rcases List.mem_append.mp hc with h|h
      · exact hd C h a ha
      obtain rfl := List.mem_singleton.mp h
      rw [AddAction.mem_stabilizer_finset_iff_vadd_finset_subset, ← Finset.singleton_add,
        add_comm]
      exact (Finset.add_subset_add Finset.Subset.rfl (Finset.singleton_subset_iff.mpr ha)).trans
        heq.symm.subset

/-- Count the occurrences of nontrivial summands, even when two are equal. -/
private theorem countSummands {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (l : List (Finset G)) (hz : ∀ B ∈ l, 0 ∈ B)
    (hp : AddAction.stabilizer G (sumset l) = ⊥) :
    (l.filter fun B ↦ decide (B ≠ {0})).length ≤ (sumset l).card - 1 := by
  let p := fun B : Finset G ↦ decide (B ≠ {0})
  have splitCount (s : List (Finset G)) :
      (s.filter p).length = ((greedySelection s).1.filter p).length +
        ((greedySelection s).2.filter p).length := by
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s B ih =>
      rw [greedyStep]
      obtain ⟨k,d,e⟩ : ∃ k d, greedySelection s = (k,d) := ⟨_,_,rfl⟩
      rw [e] at ih ⊢
      dsimp only at ih ⊢
      split <;> simp only [List.filter_append, List.length_append, ih] <;> omega
  have discarded (s : List (Finset G)) : ∀ B ∈ (greedySelection s).2, B ∈ s := by
    induction s using List.reverseRecOn with
    | nil => simp [greedySelection]
    | append_singleton s B ih =>
      rw [greedyStep]
      obtain ⟨k,d,e⟩ : ∃ k d, greedySelection s = (k,d) := ⟨_,_,rfl⟩
      rw [e] at ih ⊢
      dsimp only at ih ⊢
      split <;> simp only [List.mem_append] <;> grind
  have hh := greedySelectionOfSummands G l hz
  have empty : ((greedySelection l).2.filter p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro B hb
    have he : B = {0} := by
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr (hz _ (discarded _ B hb)))
      intro a ha
      have hm := hh.2.2 B hb a ha
      rwa [hp, AddSubgroup.mem_bot, ← Finset.mem_singleton] at hm
    simp [p, he]
  rw [splitCount, empty, List.length_nil, Nat.add_zero]
  exact (List.length_filter_le _ _).trans hh.1

private theorem binarySumset {ι G : Type} [AddCommGroup G] [DecidableEq G]
    (a : ι → G) (l : List ι) (hl : l.Nodup) (x : G)
    (hx : x ∈ sumset (l.map fun i ↦ ({0,a i} : Finset G))) :
    ∃ I : Finset ι, (∀ i ∈ I, i ∈ l) ∧ ∑ i ∈ I, a i = x := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    simp [sumset] at hx
    exact ⟨∅, by simp [hx]⟩
  | append_singleton l i ih =>
    rw [List.nodup_append] at hl
    simp only [List.map_append, List.map_singleton, sumset, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨I, hi, rfl⟩ := ih hl.1 y hy
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact ⟨I, fun j hj ↦ List.mem_append_left _ (hi j hj), by simp⟩
    obtain rfl := Finset.mem_singleton.mp h
    have hn : i ∉ I := fun hi' ↦ hl.2.2 i (hi i hi') i (by simp) rfl
    exact ⟨insert i I, by simp only [Finset.mem_insert, List.mem_append, List.mem_singleton]; grind,
      by rw [Finset.sum_insert hn, add_comm]⟩

/-- Lemma 3.6 (Subset sums). If each nonzero character detects its assigned
element, the subset sums of the assigned elements cover G. -/
theorem subsetSums :
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (a : NonzeroCharacter G → G)
    (_detect : ∀ χ : NonzeroCharacter G, χ.val (a χ) ≠ 0),
    ∀ g : G, ∃ I : Finset (NonzeroCharacter G), ∑ χ ∈ I, a χ = g := by
  intro G _ _ a hd g
  let : Fintype (NonzeroCharacter G) := Fintype.ofEquiv _ (dualEquiv G).symm
  let l := (Finset.univ : Finset (NonzeroCharacter G)).toList
  let A := fun i ↦ ({0,a i} : Finset G)
  let S := sumset (l.map A)
  let K := AddAction.stabilizer G (S : Set G)
  let Q := G ⧸ K
  let q : G →+ Q := QuotientAddGroup.mk' K
  let B := fun i ↦ ({0,q (a i)} : Finset Q)
  have image (s : List (NonzeroCharacter G)) :
      (sumset (s.map A)).image q = sumset (s.map B) := by
    induction s using List.reverseRecOn with
    | nil => simp [sumset]
    | append_singleton s i ih =>
      have step {H : Type} [AddCommGroup H] [DecidableEq H] (t : List (Finset H)) (X) :
          sumset (t ++ [X]) = sumset t + X := by simp [sumset]
      rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        step, step, Finset.image_add, ih]
      simp [A,B]
  have trivial : AddAction.stabilizer Q (sumset (l.map B)) = ⊥ := by
    rw [← image, ← AddAction.stabilizer_coe_finset, Finset.coe_image]
    exact AddAction.stabilizer_image_coe_quotient (S : Set G)
  have hz : ∀ X ∈ l.map B, (0 : Q) ∈ X := by
    intro X hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    simp [B]
  have ub := countSummands _ hz trivial
  rw [List.filter_map, List.length_map] at ub
  let t := l.filter ((fun X : Finset Q ↦ decide (X ≠ {0})) ∘ B)
  have pull (χ : NonzeroCharacter Q) : χ.val.comp q ≠ 0 := by
    intro h
    apply χ.property
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective K x
    exact DFunLike.congr_fun h y
  let f (χ : NonzeroCharacter Q) : NonzeroCharacter G := ⟨χ.val.comp q, pull χ⟩
  have inj : Function.Injective f := by
    intro χ ψ eq
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective K x
    exact DFunLike.congr_fun (congrArg Subtype.val eq) y
  have hit (χ) : f χ ∈ t.toFinset := by
    apply List.mem_toFinset.mpr
    refine List.mem_filter.mpr ⟨by simp [l], decide_eq_true ?_⟩
    intro h
    have ha : q (a (f χ)) ∈ B (f χ) := by simp [B]
    rw [h, Finset.mem_singleton] at ha
    apply hd (f χ)
    change χ.val (q _) = 0
    rw [ha, map_zero]
  let : Fintype (NonzeroCharacter Q) := Fintype.ofEquiv _ (dualEquiv Q).symm
  have lb := Fintype.card_le_of_injective (fun χ ↦ (⟨f χ,hit χ⟩ : ↥t.toFinset))
    (fun _ _ h ↦ inj (congrArg Subtype.val h))
  rw [Fintype.card_coe, List.toFinset_card_of_nodup (List.Nodup.filter _ (Finset.nodup_toList _)),
    Fintype.card_congr (dualEquiv Q), card_test] at lb
  have pos : 0 < (sumset (l.map B)).card := by
    rw [← image]
    apply Finset.card_pos.mpr
    apply Finset.Nonempty.image
    suffices ∀ s : List (NonzeroCharacter G), (sumset (s.map A)).Nonempty from this l
    intro s
    induction s using List.reverseRecOn with
    | nil => simp [sumset]
    | append_singleton s i ih =>
      have e : sumset ((s ++ [i]).map A) = sumset (s.map A) + A i := by simp [sumset]
      rw [e]
      exact ih.mono (Finset.subset_add_left _ (show 0 ∈ A i by simp [A]))
  change Fintype.card Q - 1 ≤ t.length at lb
  change t.length ≤ _ at ub
  have full : sumset (l.map B) = Finset.univ := Finset.eq_univ_of_card _ <|
    le_antisymm (Finset.card_le_univ _) (by omega)
  have hq : q g ∈ S.image q := by rw [show S.image q = _ from image l, full]; simp
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hq
  have hk : -x + g ∈ AddAction.stabilizer G S := by
    rw [← AddAction.stabilizer_coe_finset]
    exact QuotientAddGroup.eq.mp he
  have hg : g ∈ S := by
    have h : -x + g + x ∈ S := AddAction.mem_stabilizer_finset'.mp hk hx
    simpa [add_comm, add_left_comm, add_assoc] using h
  obtain ⟨I,_,hi⟩ := binarySumset a l (Finset.nodup_toList _) g hg
  exact ⟨I,hi⟩

private def Transversals.Setting.regionsOf {V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
    [Fintype G] {L : Finset (Finset V)} {F : Finset V → ℝ} {g : V → G}
    {J : Finset V} {δ : ℝ} {U : Finset V} {D N : Copies G → Finset V}
    (s : Setting L F g J δ) (m : DisjointSets L F g J δ U D N) : Regions L F g δ := by
  let e := (copiesEquiv G).symm
  have top := unionsOfMinimalPositiveSets V L s.ring s.empty F s.supermodular s.normalized
    _ (survivor_minimal L F J)
  refine ⟨T L F J, U, fun i ↦ N (e i),
    top.1, (mem_pin.mp m.member).1,
    fun i ↦ (mem_pin.mp (m.differences _).2.1).1, fun i ↦ (m.differences _).2.2.1,
    fun _ hx ↦ top.2.1 _ hx,
    fun i ↦ (m.differences _).2.2.2, ?_, ?_⟩
  · intro v
    rw [m.outside]
    refine and_congr_right fun _ ↦ ⟨fun h i j hi hj ↦ e.injective (h _ _ hi hj), ?_⟩
    intro h i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    exact fun ha hb ↦ congrArg e (h a b ha hb)
  · intro i
    obtain ⟨j, rfl⟩ := (copiesEquiv G).surjective i
    rw [show e (copiesEquiv G j) = j from Equiv.symm_apply_apply _ _, ← (m.differences j).1]
    exact fun he ↦ m.detected j ((eval_zero _ _).mp he)

namespace Transversals

variable {V : Type} [DecidableEq V]

/-- Section 3. The allowed deletions 𝓨 from U. -/
def Allowed (L : Finset (Finset V)) (U Y : Finset V) : Prop :=
  Y ⊆ U ∧ U \ Y ∈ L

/-- Equation (3.3). Loss c(Y) of deleting Y from U. -/
def loss (F : Finset V → ℝ) (U Y : Finset V) := F U - F (U \ Y)

/-- Equations (3.4) and (3.5). Shifted loss cᵢ(Y) on deletions inside Dᵢ. -/
def shiftedLoss (F : Finset V → ℝ) (U Uᵢ Y : Finset V) := F Uᵢ - F (U \ Y)

/-- Lemma 3.7. Uᵢ maximizes F over the interval from U ∖ Dᵢ to U. -/
def Maximizer (L : Finset (Finset V)) (F : Finset V → ℝ) (U Dᵢ Uᵢ : Finset V) : Prop :=
  Uᵢ ∈ L ∧ U \ Dᵢ ⊆ Uᵢ ∧ Uᵢ ⊆ U ∧
    ∀ X ∈ L, U \ Dᵢ ⊆ X → X ⊆ U → F X ≤ F Uᵢ

end Transversals

/-- Equation (3.3) in Lemma 3.7. Join X with the remainder after a deletion
from W = U ∖ X. -/
theorem joinAfterDeletion :
  ∀ (V G : Type) [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G) (J : Finset V) (δ : ℝ)
    (_setup : Setting L F g J δ) (U : Finset V) (D N : Copies G → Finset V)
    (_sets : DisjointSets L F g J δ U D N) (X : Finset V), X ∈ L →
    let W := U \ X
    ∀ Y, Allowed L U Y → Y ⊆ W →
      F (X ∪ (U \ Y)) ≥ F X + loss F U W - loss F U Y := by
  intro V G _ _ _ _ L F g J δ s U D N m X hx W Y hy hsub
  have hinter : X ∩ (U \ Y) = U \ W := by
    unfold W
    rw [Finset.sdiff_sdiff_self_left]
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    have hv : v ∈ Y → v ∈ U ∧ v ∉ X := fun h ↦ Finset.mem_sdiff.mp (hsub h)
    tauto
  have h := s.supermodular.reward hx hy.2
  rw [hinter] at h
  unfold loss
  linarith

/-- Equation (3.4) in Lemma 3.7. Take the selected deletions Yᵢ, from
at most one copy of each character. Each shifted loss is bounded by twice
the cheaper cost in its pair. Their labels sum to the label of X ∪ U. -/
theorem selectedDeletionLoss :
  ∀ (V G : Type) [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G) (J : Finset V) (δ : ℝ)
    (_setup : Setting L F g J δ) (U : Finset V) (D N : Copies G → Finset V)
    (_sets : DisjointSets L F g J δ U D N) (maximizers : Copies G → Finset V)
    (_maximizes : ∀ i, Maximizer L F U (D i) (maximizers i)) (X : Finset V), X ∈ L →
    let W := U \ X
    let Wᵢ := fun i ↦ D i ∩ W
    let c := loss F U
    let cᵢ := fun i ↦ shiftedLoss F U (maximizers i)
    ∀ (I : Finset (Copies G)) (Yᵢ : Copies G → Finset V),
      Set.InjOn Prod.fst (I : Set (Copies G)) →
      (∀ i ∈ I, Allowed L U (Yᵢ i) ∧ Yᵢ i ⊆ Wᵢ i ∧ i.1.val (∑ v ∈ Yᵢ i, g v) ≠ 0 ∧
        cᵢ i (Yᵢ i) ≤ 2 * cᵢ i (Wᵢ i) ∧
        ∀ j : Copies G, i.1 = j.1 → i ≠ j → 2 * cᵢ i (Wᵢ i) ≤ cᵢ i (Wᵢ i) + cᵢ j (Wᵢ j)) →
      (∑ i ∈ I, ∑ v ∈ Yᵢ i, g v) = (∑ v ∈ X ∪ U, g v) →
      let Y := I.biUnion Yᵢ
      c Y ≤ (∑ i ∈ I, c (Yᵢ i)) ∧
      (∑ i ∈ I, c (Yᵢ i)) ≤ (∑ i ∈ I, cᵢ i (Yᵢ i)) ∧
      (∑ i ∈ I, cᵢ i (Yᵢ i)) ≤ ∑ᶠ i, cᵢ i (Wᵢ i) := by
  intro V G _ _ _ _ L F g J δ s U D N m Z hz X hx W A c b I Y hinj hy _
  let : Fintype (NonzeroCharacter G) := Fintype.ofEquiv _ (dualEquiv G).symm
  have hu := (mem_pin.mp m.member).1
  have hd (i) : U \ D i ∈ L := by
    rw [(m.differences i).1, Finset.sdiff_sdiff_self_left]
    exact s.ring.closed.inter hu (mem_pin.mp (m.differences _).2.1).1
  have hpos (i) : 0 ≤ b i (A i) := by
    apply sub_nonneg.mpr
    refine (hz i).2.2.2 _ ?_ (Finset.sdiff_subset_sdiff Finset.Subset.rfl
      Finset.inter_subset_left) Finset.sdiff_subset
    have hw : U \ W ∈ L := by
      rw [show W = U \ X from rfl, Finset.sdiff_sdiff_self_left]
      exact s.ring.closed.inter hu hx
    exact (mem_deletions.mp ((s.ring.closed.deletions U U).inter
      (mem_deletions.mpr ⟨m.subsets i, hd i⟩) (mem_deletions.mpr ⟨Finset.sdiff_subset, hw⟩))).2
  have hbase (i) : F U ≤ F (Z i) :=
    (hz i).2.2.2 U hu Finset.sdiff_subset Finset.Subset.rfl
  refine ⟨?_, Finset.sum_le_sum fun i _ ↦ sub_le_sub (hbase i) le_rfl, ?_⟩
  · have hs : ∀ i ∈ I, Y i ∈ deletions L U U :=
      fun i hi ↦ mem_deletions.mpr (hy i hi).1
    have hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Y i ∩ Y j ⊆ ∅ := by
      intro i hi j hj h
      have hsub (i) (hi : i ∈ I) : Y i ⊆ D i :=
        (hy i hi).2.1.trans Finset.inter_subset_left
      exact (Finset.disjoint_iff_inter_eq_empty.mp
        ((m.disjoint h).mono (hsub i hi) (hsub j hj))).subset
    have hh := ((s.supermodular.reward.charge U U (F U)).adjoin_many
      (s.ring.closed.deletions U U) (empty_mem_deletions hu _) hs hdis).2
    simp only [Finset.union_empty, Finset.inter_empty, charge_empty, sub_zero] at hh
    exact hh
  · rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    let cost := fun χ ↦ ∑ j : Fin 2, b (χ, j) (A (χ, j))
    have hb (i : Copies G) (hi : i ∈ I) : b i (Y i) ≤ cost i.1 := by
      obtain ⟨χ, j⟩ := i
      have h := (hy (χ, j) hi).2.2.2
      unfold cost
      rw [Fin.sum_univ_two]
      apply h.1.trans
      fin_cases j
      · exact h.2 (χ, 1) rfl (by simp)
      · rw [add_comm]
        exact h.2 (χ, 0) rfl (by simp)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.sum_image (f := cost) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hpos _

/-- Equation (3.5) in Lemma 3.7. Compare the loss of W with that of
adjoining all Dᵢ to W. The maximum M inside T is F(T). -/
theorem adjoiningFullSets :
  ∀ (V G : Type) [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G) (J : Finset V) (δ : ℝ)
    (_setup : Setting L F g J δ) (U : Finset V) (D N : Copies G → Finset V)
    (_sets : DisjointSets L F g J δ U D N) (maximizers : Copies G → Finset V)
    (_maximizes : ∀ i, Maximizer L F U (D i) (maximizers i)) (X : Finset V), X ∈ L →
    let W := U \ X
    let Wᵢ := fun i ↦ D i ∩ W
    let cᵢ := fun i ↦ shiftedLoss F U (maximizers i)
    F U - F (T L F J) ≤ loss F U W + ∑ᶠ i, (cᵢ i (D i) - cᵢ i (Wᵢ i)) := by
  intro V G _ _ _ _ L F g J δ s U D N m Z hz X hx W A b
  let : Fintype (NonzeroCharacter G) := Fintype.ofEquiv _ (dualEquiv G).symm
  have hu := (mem_pin.mp m.member).1
  have hw : W ∈ deletions L U U := by
    refine mem_deletions.mpr ⟨Finset.sdiff_subset, ?_⟩
    rw [show W = U \ X from rfl, Finset.sdiff_sdiff_self_left]
    exact s.ring.closed.inter hu hx
  have hd (i) (_ : i ∈ Finset.univ) : D i ∈ deletions L U U := by
    refine mem_deletions.mpr ⟨m.subsets i, ?_⟩
    rw [(m.differences i).1, Finset.sdiff_sdiff_self_left]
    exact s.ring.closed.inter hu (mem_pin.mp (m.differences _).2.1).1
  have hdis : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → D i ∩ D j ⊆ W := by
    intro i _ j _ h
    rw [Finset.disjoint_iff_inter_eq_empty.mp (m.disjoint h)]
    exact Finset.empty_subset _
  obtain ⟨hm, hcost⟩ := (s.supermodular.reward.charge U U (F U)).adjoin_many
    (s.ring.closed.deletions U U) hw hd hdis
  have htop := (s.regionsOf m).top (mem_deletions.mp hm).2 (Finset.sdiff_subset.trans m.inside)
  rw [finsum_eq_sum_of_fintype]
  apply le_trans (sub_le_sub (le_refl (F U)) htop)
  rw [← sub_le_iff_le_add']
  simpa only [charge, loss, b, A, shiftedLoss, sub_sub_sub_cancel_left] using hcost

/-- Claim 3.B (Shifted loss of deleting the sets Dᵢ). Assume the setting and
sets of Lemma 3.7. The set Uᵢ, written `maximizers i`, maximizes F between U ∖ Dᵢ and U.
Over both copies of every nonzero character, the total shifted loss is at most
2(m−1)δ + F(U) − M, where M = F(T_J).
The finite sum uses finsum since duality gives finiteness of the character group. -/
theorem shiftedLossOfDeletingSets :
  ∀ (V G : Type) [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype G] (L : Finset (Finset V)) (F : Finset V → ℝ)
    (g : V → G) (J : Finset V) (δ : ℝ) (_setup : Setting L F g J δ)
    (U : Finset V) (D N : Copies G → Finset V) (_sets : DisjointSets L F g J δ U D N)
    (maximizers : Copies G → Finset V)
    (_maximizes : ∀ i, maximizers i ∈ L ∧ U \ D i ⊆ maximizers i ∧ maximizers i ⊆ U ∧
      ∀ X ∈ L, U \ D i ⊆ X → X ⊆ U → F X ≤ F (maximizers i)),
    let c := fun i Y ↦ F (maximizers i) - F (U \ Y)
    (∑ᶠ i, c i (D i)) ≤ 2 * (Fintype.card G - 1 : ℝ) * δ + F U - F (T L F J) := by
  intro V G _ _ _ _ L F g J δ s U D N m Z hz c
  let e := (copiesEquiv G).symm
  let : Fintype (Copies G) := Fintype.ofEquiv _ e
  let r := s.regionsOf m
  have he (i) : r.region i = D (e i) := (m.differences _).1.symm
  have h := r.full_charge s.ring.closed s.supermodular.reward s.order
    (fun i ↦ Z (e i)) (fun i ↦ (hz _).1)
    (fun i ↦ by
      have hsub := (hz (e i)).2.1
      change r.Q \ D (e i) ⊆ Z (e i) at hsub
      rw [← he, Regions.region, Finset.sdiff_sdiff_self_left] at hsub
      exact hsub)
    (fun i ↦ (hz _).2.2.1)
  change (∑ i, charge F U (F (Z (e i))) (r.region i)) +
    (F (T L F J) - F U) ≤ _ at h
  simp_rw [he] at h
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e]
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ Fintype.card G from Fintype.card_pos),
    Nat.cast_one, Nat.cast_ofNat] at h
  unfold charge at h
  unfold c
  linarith only [h]

/-- Lemma 3.7 (Label correction). In the setting and with the sets of Lemma 3.3,
one element per Dᵢ bounds the reward of every member of the original L avoiding
the chosen elements by 2(m−1)δ. -/
theorem labelCorrection :
  ∀ (V G : Type) [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G) (J : Finset V) (δ : ℝ)
    (_setup : Setting L F g J δ) (U : Finset V) (D N : Copies G → Finset V)
    (_sets : DisjointSets L F g J δ U D N),
    ∃ v : Copies G → V, (∀ i, v i ∈ D i) ∧
      ∀ X ∈ L, (∀ i, v i ∉ X) → F X ≤ 2 * (Fintype.card G - 1 : ℝ) * δ := by
  intro V G _ _ _ _ L F g J δ s U D N m
  let : Fintype (NonzeroCharacter G) := Fintype.ofEquiv _ (dualEquiv G).symm
  have hu := (mem_pin.mp m.member).1
  have maxExists (i) : ∃ Z, Maximizer L F U (D i) Z := by
    let family := L.filter fun X ↦ U \ D i ⊆ X ∧ X ⊆ U
    have mem : U ∈ family := Finset.mem_filter.mpr ⟨hu, Finset.sdiff_subset, Finset.Subset.rfl⟩
    obtain ⟨Z,hz,hm⟩ := family.exists_max_image F ⟨U,mem⟩
    obtain ⟨hl,lo,hi⟩ := Finset.mem_filter.mp hz
    exact ⟨Z, hl, lo, hi, fun X hx h₁ h₂ ↦ hm X (Finset.mem_filter.mpr ⟨hx,h₁,h₂⟩)⟩
  choose Z hz using maxExists
  let b (i) := shiftedLoss F U (Z i)
  have hd (i) : U \ D i ∈ L := by
    rw [(m.differences i).1, Finset.sdiff_sdiff_self_left]
    exact s.ring.closed.inter hu (mem_pin.mp (m.differences _).2.1).1
  -- Lemma 3.4 is applied to the shifted loss, with labels composed with χᵢ.
  have pins (i : Copies G) : ∃ v ∈ D i, ∀ W ∈ deletions L U (D i), v ∈ W →
      ∃ Y ∈ deletions L U (D i), Y ⊆ W ∧ i.1.val (∑ u ∈ Y, g u) ≠ 0 ∧ b i Y ≤ 2 * b i W := by
    have closed := s.ring.closed.deletions U (D i)
    have pos (Y) (hy : Y ∈ deletions L U (D i)) : 0 ≤ b i Y := by
      obtain ⟨hy,h⟩ := mem_deletions.mp hy
      exact sub_nonneg.mpr ((hz i).2.2.2 _ h (Finset.sdiff_subset_sdiff Finset.Subset.rfl hy)
        Finset.sdiff_subset)
    have h := nonzeroLabelAtBoundedCost (D i) (deletions L U (D i))
      (mem_deletions.mpr ⟨Finset.Subset.rfl, hd i⟩) (fun _ h ↦ (mem_deletions.mp h).1)
      ⟨fun _ hx _ hy ↦ closed.union hx hy, fun _ hx _ hy ↦ closed.inter hx hy⟩
      (b i) pos (s.supermodular.reward.charge U (D i) (F (Z i))) (fun v ↦ i.1.val (g v))
      (by rw [← map_sum]; exact m.detected i)
    simpa only [map_sum] using h
  choose v hv pin using pins
  refine ⟨v,hv,?_⟩
  intro X hx miss
  let W := U \ X
  let A (i) := D i ∩ W
  have hw : U \ W ∈ L := by
    rw [show W = U \ X from rfl, Finset.sdiff_sdiff_self_left]
    exact s.ring.closed.inter hu hx
  have ha (i) : A i ∈ deletions L U (D i) := by
    have h := (s.ring.closed.deletions U U).inter
      (mem_deletions.mpr ⟨m.subsets i, hd i⟩) (mem_deletions.mpr ⟨Finset.sdiff_subset, hw⟩)
    exact mem_deletions.mpr ⟨Finset.inter_subset_left, (mem_deletions.mp h).2⟩
  choose Y hy hyA det cost using fun i ↦ pin i (A i) (ha i)
    (Finset.mem_inter.mpr ⟨hv i, Finset.mem_sdiff.mpr ⟨m.subsets i (hv i), miss i⟩⟩)
  let w i := b i (A i)
  choose k _ cheap using fun χ : NonzeroCharacter G ↦
    (Finset.univ : Finset (Fin 2)).exists_min_image (fun j ↦ w (χ,j)) Finset.univ_nonempty
  let pick (χ : NonzeroCharacter G) : Copies G := (χ,k χ)
  have inj : Function.Injective pick := fun _ _ eq ↦ congrArg Prod.fst eq
  obtain ⟨B,hB⟩ := subsetSums G (fun χ ↦ ∑ u ∈ Y (pick χ), g u) (fun χ ↦ det (pick χ))
    (∑ u ∈ X ∪ U, g u)
  let I := B.image pick
  have label : (∑ i ∈ I, ∑ u ∈ Y i, g u) = ∑ u ∈ X ∪ U, g u := by
    unfold I
    rw [Finset.sum_image inj.injOn]
    exact hB
  have allowed (i) : Allowed L U (Y i) :=
    ⟨(mem_deletions.mp (hy i)).1.trans (m.subsets i), (mem_deletions.mp (hy i)).2⟩
  have unique : Set.InjOn Prod.fst (I : Set (Copies G)) := by
    intro i hi j hj
    obtain ⟨χ,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hj
    exact congrArg pick
  have sel := selectedDeletionLoss V G L F g J δ s U D N m Z hz X hx I Y unique (by
    intro i hi
    refine ⟨allowed i, hyA i, det i, cost i, ?_⟩
    obtain ⟨χ,_,rfl⟩ := Finset.mem_image.mp hi
    rintro ⟨ψ,j⟩ (rfl : χ = ψ) _
    change 2 * w (pick χ) ≤ w (pick χ) + w (χ,j)
    rw [two_mul]
    exact add_le_add le_rfl (cheap χ j (Finset.mem_univ _))) label
  let R := I.biUnion Y
  have hR : Allowed L U R := by
    have hm : R ∈ deletions L U U := by
      by_cases h : I.Nonempty
      · exact (s.ring.closed.deletions U U).biUnion_nonempty h
          (fun i _ ↦ mem_deletions.mpr (allowed i))
      · simpa [R, Finset.not_nonempty_iff_eq_empty.mp h] using empty_mem_deletions hu U
    exact mem_deletions.mp hm
  have hsub : R ⊆ W := Finset.biUnion_subset.mpr fun i _ ↦ (hyA i).trans Finset.inter_subset_right
  have zero : (∑ u ∈ X ∪ (U \ R), g u) = 0 := by
    have e : X ∪ (U \ R) = (X ∪ U) \ R := by
      ext u
      have hv : u ∈ R → u ∉ X := fun h ↦ (Finset.mem_sdiff.mp (hsub h)).2
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have dis : (I : Set (Copies G)).PairwiseDisjoint Y := fun i _ j _ hij ↦
      (m.disjoint hij).mono (mem_deletions.mp (hy i)).1 (mem_deletions.mp (hy j)).1
    rw [e, Finset.sum_sdiff_eq_sub (hR.1.trans Finset.subset_union_right),
      show R = I.biUnion Y from rfl, Finset.sum_biUnion dis, label, sub_self]
  have join := (joinAfterDeletion V G L F g J δ s U D N m X hx R hR hsub).trans
    (s.zeroLabel _ (s.ring.closed.union hx hR.2) zero)
  have add := adjoiningFullSets V G L F g J δ s U D N m Z hz X hx
  have full := shiftedLossOfDeletingSets V G L F g J δ s U D N m Z hz
  have total := sel.1.trans (sel.2.1.trans sel.2.2)
  simp only [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, shiftedLoss] at total add full
  linarith only [join, total, add, full]

/-- Induct on the order of the group. The excluded set obtaining the minimum
ratio is used to construct the regions, then discarded in the last comparison. -/
theorem positiveOfOrder (m : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = m →
      12 * (Fintype.card G - 1) ∈ transversalBounds G := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ _ hm V _ _ L F g hL h0 hs hz hzero
    by_cases large : 2 ≤ Fintype.card G
    swap
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨∅, Nat.zero_le _, fun X hx hp ↦ ((hzero X hx (Subsingleton.elim _ _)).not_gt hp).elim⟩
    let k := Fintype.card G - 1
    let b := 4 * k + 1
    by_contra missing
    have hard (P) (hp : Meets L F P) : 12 * k < P.card :=
      lt_of_not_ge fun h ↦ missing ⟨P, h, hp⟩
    let small := Finset.univ.filter fun J : Finset V ↦ J.card < b
    let ratio (J : Finset V) := F (T L F J) / ((b : ℝ) - J.card)
    obtain ⟨J,hJ,hmin⟩ := small.exists_min_image ratio ⟨∅, by simp [small, b]⟩
    have hj := (Finset.mem_filter.mp hJ).2
    obtain ⟨pos,low,loss⟩ := valuesAfterExcludingElements V L hL h0 F hs hz b
      (by unfold b; omega) (fun P h ↦ by have := hard P h; unfold b; omega)
      J hj (ratio J) rfl (fun P h ↦ hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have setup : Setting L F g J (ratio J) := by
      refine ⟨hL,h0,hs,hz,hzero,large,fun H _ _ h ↦ ih _ (h.trans_eq hm) H rfl,?_,pos,
        fun v ↦ (loss v ∅ h0 (Finset.empty_subset _)).2⟩
      intro P hit
      have hh : Meets L F (P ∪ J) := by
        intro X hx hp
        obtain ⟨Y,hy,h⟩ := exists_minimal_positive hx hp
        by_cases hd : Disjoint Y J
        · exact (hit _ (mem_survivors.mpr ⟨h,hd⟩)).mono
            (Finset.inter_subset_inter hy Finset.subset_union_left)
        · exact (Finset.not_disjoint_iff_nonempty_inter.mp hd).mono
            (Finset.inter_subset_inter hy Finset.subset_union_right)
      have := (hard _ hh).trans_le (Finset.card_union_le P J)
      change 8 * k ≤ P.card
      unfold b at hj
      omega
    obtain ⟨U,D,N,sets⟩ := disjointSetsWithNonzeroLabels V G L F g J _ setup
    obtain ⟨v,_,bound⟩ := labelCorrection V G L F g J _ setup U D N sets
    let : Fintype (Copies G) := Fintype.ofEquiv _ (copiesEquiv G).symm
    let P := Finset.univ.image v
    have size : P.card ≤ 2*k := by
      apply Finset.card_image_le.trans
      rw [Finset.card_univ, Fintype.card_congr (copiesEquiv G), Fintype.card_prod,
        card_test, Fintype.card_bool, mul_comm]
    have mem : T L F P ∈ L :=
      (unionsOfMinimalPositiveSets V L hL h0 F hs hz _ (survivor_minimal L F P)).1
    have high := bound _ mem (by
      intro i hi
      obtain ⟨X,hx,hv⟩ := mem_cover.mp hi
      exact Finset.disjoint_left.mp (mem_survivors.mp hx).2 hv
        (Finset.mem_image_of_mem v (Finset.mem_univ i)))
    have strict : 2 * (Fintype.card G - 1 : ℝ) < (b : ℝ) - P.card := by
      have h : 2 * (Fintype.card G - 1) + P.card < b := by unfold b k at *; omega
      have h' := Nat.cast_lt (α := ℝ) |>.mpr h
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at h'
      exact lt_sub_iff_add_lt.mpr h'
    exact (mul_lt_mul_of_pos_right strict pos).not_ge ((low P).trans high)

end GroupOptimization.CongruencySubmodular
