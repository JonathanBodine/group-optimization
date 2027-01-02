import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Wing.Merge

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem jointReadings_aux_agree {V : BinarySpace E} {D : Set E}
    {g : Dual (ZMod 2) V} (hg : g ∈ columnSpan V D) (x y : V)
    (eq : ∀ i ∈ D, x.val i = y.val i) : g x = g y := by
  obtain ⟨f, rfl⟩ := hg
  exact congrArg f (show (fun i : D ↦ x.val i) = fun i : D ↦ y.val i from
    funext fun i ↦ eq i i.property)

private theorem jointReadings_aux_off {V : BinarySpace E} {D : Set E}
    (g : Directions V D) (x : V) (sub : support x.val ⊆ D) : g.val x = 0 :=
  (jointReadings_aux_agree g.property.1.2 x 0 (fun _ hi ↦ by_contra fun ne ↦
    hi (sub ne))).trans (map_zero _)

private theorem jointReadings_aux_marker [Fintype E] {V : BinarySpace E} {D I : Set E}
    (g : Directions V D) (hp : Block.Private V D I) (one : conn V D = 1) :
    ∃ i ∈ D, ∀ x : V, (∀ j ∈ D ∩ I, x.val j = 0) → g.val x = x.val i := by
  have ord := (conn_eq V D).symm.trans one
  obtain ⟨f, bit⟩ := Block.bitExists V D ord
  have kill (x : V) (zero : f x.val = 0) : g.val x = 0 := by
    obtain ⟨u, hu, off, eq⟩ := Binary.mem_sectionSpace.mp ((bit x.val x.property).mp zero)
    exact (jointReadings_aux_agree g.property.1.1 x ⟨u, hu⟩
      (fun i hi ↦ (congrFun eq ⟨i, hi⟩).symm)).trans
      (jointReadings_aux_off g _ (fun i ne ↦ by_contra fun out ↦ ne (congrFun off ⟨i, out⟩)))
  obtain ⟨i, hi, readout⟩ := Block.GoodExpansion.marker hp ord bit
  obtain ⟨y, live⟩ : ∃ y : V, g.val y ≠ 0 := by
    by_contra! none
    exact g.property.2 (LinearMap.ext none)
  have fy := mt (kill y) live
  refine ⟨i, hi, fun x pin ↦ Eq.trans ?_ (readout x.val x.property pin)⟩
  by_cases h : f x.val = 0
  · exact (kill x h).trans h.symm
  have same : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  have eq := kill (x - y) (by change f (x.val - y.val) = 0; rw [map_sub, same _ _ h fy, sub_self])
  rw [map_sub, sub_eq_zero] at eq
  exact eq.trans (same _ _ live h)

private theorem jointReadings_aux_supplier {V : BinarySpace E} {D J : Set E}
    (g : Directions V D)
    (rep : Representatives (cleared V J) D Set.univ) (all : ∀ x : V,
      ∃ y : V, y.val ∈ cleared V J ∧ g.val x = g.val y) :
    ∃ i, ∀ x : V, x.val ∈ cleared V J → g.val x = x.val i := by
  obtain ⟨f, eq⟩ := g.val.exists_extend
  have val (x : V) : f x.val = g.val x := DFunLike.congr_fun eq x
  have zero (x) (hx : x ∈ cleared V J) (off : ∀ i ∈ D, x i = 0) : f x = 0 :=
    (val ⟨x, hx.1⟩).trans ((jointReadings_aux_agree g.property.1.1 _ 0 off).trans (map_zero _))
  have live : ∃ x ∈ cleared V J, f x ≠ 0 := by
    by_contra! none
    apply g.property.2
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, same⟩ := all x
    exact same.trans ((val y).symm.trans (none _ hy))
  obtain ⟨i, _, readout⟩ := rep f zero live
  exact ⟨i, fun x hx ↦ (val x).symm.trans (readout x.val hx).symm⟩

private theorem jointReadings_aux_clear [Fintype C] {V : BinarySpace E} {p : E → C}
    {J : Set E} (hp : PrivateBases V p J) (x : V) :
    ∃ y : V, y.val ∈ cleared V J ∧
      (∀ c (g : Directions V (block p c)), g.val x = g.val y) ∧
      ∀ S, Whole p S → (∀ i ∈ S ∩ J, x.val i = 0) → ∀ i ∈ S, y.val i = x.val i := by
  choose z hz using fun c ↦ (hp c x.val).exists
  let y : V := ⟨x.val - ∑ c, z c, V.sub_mem x.property (V.sum_mem fun c _ ↦ (hz c).1)⟩
  have value (c) (i) (hi : i ∈ block p c) : y.val i = x.val i - z c i := by
    change x.val i - (∑ c, z c) i = _
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
    intro j _ ne
    exact by_contra fun live ↦ ne ((show p i = j from (hz j).2.1 live).symm.trans hi)
  refine ⟨y, Shared.Wing.mem_center_iff.mpr ⟨y.property, ?_⟩, ?_, ?_⟩
  · intro i hi
    rw [value (p i) i rfl, (hz (p i)).2.2 i ⟨rfl, hi⟩, sub_self]
  · intro c g
    let v : V := ⟨z c, (hz c).1⟩
    have e := jointReadings_aux_agree g.property.1.1 y (x - v) (value c)
    rw [map_sub, jointReadings_aux_off g v (hz c).2.1, sub_zero] at e
    exact e.symm
  intro S whole zero i hi
  have triv : z (p i) = 0 := (hp (p i) 0).unique
    ⟨(hz _).1, (hz _).2.1, fun j hj ↦ ((hz _).2.2 j hj).trans
      (zero j ⟨whole (Eq.symm hj.1) hi, hj.2⟩)⟩ ⟨V.zero_mem, by simp, fun _ _ ↦ rfl⟩
  rw [value (p i) i rfl, triv, Pi.zero_apply, sub_zero]

private theorem jointReadings_aux_prepare [Fintype E] [Fintype C] {V : BinarySpace E}
    {p : E → C} {J Y B : Set E} {𝒜 𝒰 : Set (Set E)} {ξ : ℕ}
    (data : ReadingData V p J Y B 𝒜 𝒰 ξ) (A : 𝒜) :
    let W := secondSpace V Y B
    let S := (Subtype.val : remaining Y B → E) ⁻¹' A.val
    ∃ K, K ⊆ S ∧ S ∩ (Subtype.val ⁻¹' J) ⊆ K ∧ Block.Private W S K := by
  intro W S
  apply Shared.Wing.SlotExtension.extend Set.inter_subset_left
  intro x
  obtain ⟨u, _, eq⟩ := Binary.exists_zero_extension (remaining Y B) x
  have hp : Block.Pivots V p J := data.bases
  obtain ⟨v, hv, sub, val⟩ := hp.clear_on (data.retained A A.property).1 u
  have pin (i) (hi : i ∈ B) : v i = 0 := by
    by_contra ne
    exact data.inside A (.inl A.property) (sub ne) (.inr hi)
  exact ⟨_, ⟨v, Shared.Wing.mem_center_iff.mpr ⟨hv, pin⟩, rfl⟩,
    fun i live ↦ sub live, fun i hi ↦ (val i hi).trans (congrFun eq i)⟩

private theorem jointReadings_aux_simultaneous [Fintype E] [Fintype C] (W : BinarySpace E)
    (S K : C → Set E) (dis : Pairwise (Disjoint on S)) (hp : ∀ c, Block.Private W (S c) (K c))
    (x : W) :
    ∃ y : W, (∀ c i, i ∈ S c ∩ K c → y.val i = 0) ∧
      (∀ c (g : Directions W (S c)), g.val x = g.val y) ∧
      ∀ i, (∀ c, i ∉ S c) → y.val i = x.val i := by
  choose z hz using fun c ↦ (hp c x.val).exists
  let y : W := ⟨x.val - ∑ c, z c, W.sub_mem x.property (W.sum_mem fun c _ ↦ (hz c).1)⟩
  have val (c) (i) (hi : i ∈ S c) : y.val i = x.val i - z c i := by
    change x.val i - (∑ c, z c) i = _
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
    intro j _ ne
    exact by_contra fun live ↦ Set.disjoint_left.mp (dis ne) ((hz j).2.1 live) hi
  refine ⟨y, fun c i hi ↦ ?_, fun c g ↦ ?_, fun i off ↦ ?_⟩
  · rw [val c i hi.1, (hz c).2.2 i hi, sub_self]
  · let v : W := ⟨z c, (hz c).1⟩
    have e := jointReadings_aux_agree g.property.1.1 y (x - v) (val c)
    rw [map_sub, jointReadings_aux_off g v (hz c).2.1, sub_zero] at e
    exact e.symm
  change x.val i - (∑ c, z c) i = _
  rw [Finset.sum_apply, Finset.sum_eq_zero (fun c _ ↦ by_contra fun live ↦
    off c ((hz c).2.1 live)), sub_zero]

/-- Claim B.L (Joint readings). In both stages of Theorem 6.10(1) take the
private bases, the center bound ξ, the deletions and contractions, the retained
order-one parts and untouched blocks as in ReadingData. Reading the single
direction of each retained part and all directions of each untouched block
on the projection onto X gives a space at distance at most ξ from regularity. -/
theorem jointReadings [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J Y B : Set E) (𝒜 𝒰 : Set (Set E)) (ξ : ℕ) (data : ReadingData V p J Y B 𝒜 𝒰 ξ)
    (φ : ∀ A : 𝒜, Directions (secondSpace V Y B) (Subtype.val ⁻¹' A.val))
    (ℜ : BinarySpace (𝒜 ⊕ (Σ D : 𝒰, Directions V D.val)))
    (readings : JointReadings V Y B 𝒜 𝒰 φ ℜ) : dreg ℜ ≤ ξ := by
  let W := secondSpace V Y B
  let S := fun A : 𝒜 ↦ (Subtype.val : remaining Y B → E) ⁻¹' A.val
  choose K sub old hp using jointReadings_aux_prepare data
  have dis : Pairwise (Disjoint on S) := by
    intro A A' ne
    exact Set.disjoint_left.mpr fun i h h' ↦ Set.disjoint_left.mp
      (data.parts (show A.val ∈ 𝒜 ∪ 𝒰 from .inl A.property) (.inl A'.property)
        (fun eq ↦ ne (Subtype.ext eq))) (show i.val ∈ A.val from h) h'
  choose a inside val using fun A ↦ jointReadings_aux_marker (φ A) (hp A)
    (data.retained A A.property).2.1
  have clear (x : V) : ∃ y : V, y.val ∈ cleared V J ∧
      (∀ D : 𝒰, ∀ g : Directions V D.val, g.val x = g.val y) ∧
      ∀ T, Whole p T → (∀ i ∈ T ∩ J, x.val i = 0) → ∀ i ∈ T, y.val i = x.val i := by
    obtain ⟨y, hy, agree, preserve⟩ := jointReadings_aux_clear data.bases x
    refine ⟨y, hy, fun D ↦ ?_, preserve⟩
    obtain ⟨c, eq⟩ := (data.untouched D D.property).1
    rw [eq]
    exact agree c
  have pick (D : 𝒰) (g : Directions V D.val) :
      ∃ i, ∀ x : V, x.val ∈ cleared V J → g.val x = x.val i := by
    apply jointReadings_aux_supplier g (data.untouched D D.property).2.2.2
    intro x
    obtain ⟨y, hy, agree, _⟩ := clear x
    exact ⟨y, hy, agree D g⟩
  choose d hd using pick
  let label : (𝒜 ⊕ (Σ D : 𝒰, Directions V D.val)) → E :=
    Sum.elim (fun A ↦ (a A).val) (fun j ↦ d j.1 j.2)
  let Q := B ∪ ⋃ A, Subtype.val '' K A
  let U := Block.center (cleared V J) Q
  have eq : ℜ = Replication.copies U label := by
    ext x
    rw [readings, Replication.mem_copies]
    constructor
    · rintro ⟨u, w, _, eval, left, right⟩
      obtain ⟨w', zero, same, unchanged⟩ := jointReadings_aux_simultaneous W S K dis hp w
      obtain ⟨v, hv, lift⟩ := w'.property
      let v₀ : V := ⟨v, hv.1⟩
      have vals (e : remaining Y B) : v₀.val e.val = w'.val e := congrFun lift e
      obtain ⟨y, hy, agree, keep⟩ := clear v₀
      have fixedA (A : 𝒜) (e : remaining Y B) (he : e ∈ S A) : y.val e.val = w'.val e := by
        refine (keep A (data.retained A A.property).1 ?_ e he).trans (vals e)
        rintro i ⟨hi, hj⟩
        let j : remaining Y B := ⟨i, data.inside A (.inl A.property) hi⟩
        exact (vals j).trans (zero A j ⟨hi, old A ⟨hi, hj⟩⟩)
      have pin := (Shared.Wing.mem_center_iff.mp hv).2
      refine ⟨y.val, Shared.Wing.mem_center_iff.mpr ⟨hy, ?_⟩, ?_⟩
      · rintro i (hi | hi)
        · exact (keep B data.pin (fun j hj ↦ pin j hj.1) i hi).trans (pin _ hi)
        obtain ⟨A, e, he, rfl⟩ := Set.mem_iUnion.mp hi
        exact (fixedA A e (sub A he)).trans (zero A e ⟨sub A he, he⟩)
      funext j
      rcases j with A | ⟨D, g⟩
      · exact (fixedA A (a A) (inside A)).trans
          ((val A w' (zero A)).symm.trans ((same A (φ A)).symm.trans (left A).symm))
      have readD : g.val v₀ = g.val u := by
        apply jointReadings_aux_agree g.property.1.1
        intro i hi
        let j : remaining Y B := ⟨i, data.inside D (.inr D.property) hi⟩
        refine (vals j).trans ((unchanged j ?_).trans (eval j))
        intro A mem
        have ne : A.val ≠ D.val := fun eq ↦ Set.disjoint_left.mp data.separate A.property
          (eq.symm ▸ D.property)
        exact Set.disjoint_left.mp (data.parts (.inl A.property) (.inr D.property) ne)
          (show i ∈ A.val from mem) hi
      exact (hd D g y hy).symm.trans ((agree D g).symm.trans
        (readD.trans (right D g).symm))
    rintro ⟨v, hv, rfl⟩
    obtain ⟨mem, pins⟩ := Shared.Wing.mem_center_iff.mp hv
    have pin (i) (hi : i ∈ B) := pins i (.inl hi)
    let w : W := ⟨_, v, Shared.Wing.mem_center_iff.mpr ⟨mem.1, pin⟩, rfl⟩
    refine ⟨⟨v, mem.1⟩, w, pin, fun _ ↦ rfl, fun A ↦ ?_, fun D g ↦ (hd D g ⟨v, mem.1⟩ mem).symm⟩
    exact (val A w fun i hi ↦ pins i.val (.inr
      (Set.mem_iUnion.mpr ⟨A, i, hi.2, rfl⟩))).symm
  let _ (D : 𝒰) : Fintype (Directions V D.val) := Fintype.ofInjective
    (fun g : Directions V D.val ↦ (g.val : V → ZMod 2)) (DFunLike.coe_injective.comp Subtype.val_injective)
  rw [eq, dreg_eq]
  refine (Replication.regularDistance_copies_le label U).trans
    ((Shared.Wing.center_distance _ Q).trans ?_)
  have le := Binary.regularDistance_cutSum_le Jᶜ (Binary.sectionSpace V Jᶜ) ⊥
  rw [← Shared.Wing.Cost.center_eq, compl_compl, Binary.regular_bot.zero, add_zero] at le
  exact le.trans data.center

end GroupOptimization.DeltaModularIP.Reduction
end
