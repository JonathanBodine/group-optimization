module

public import GroupOptimization.Local.Basic
public import GroupOptimization.CongruencySubmodular.Lemmas.TransversalsOfPositiveSets

/-!
# A domain with cheap exclusions

We can work directly with the implications between elements that hold on the
trimmed family, without constructing a quotient poset of elements. The estimates
in the local table proof require that deleting one element has small cost and
that the resulting largest set is optimal among its subsets.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V ι : Type*} [DecidableEq V]
variable {L D S : Finset (Finset V)} {F : Finset V → ℝ} {T : Finset V} {η : ℝ}

/-- A member maximizes reward among the members it contains. -/
def Optimal (D : Finset (Finset V)) (F : Finset V → ℝ) (U : Finset V) : Prop :=
  ∀ ⦃X⦄, X ∈ D → X ⊆ U → F X ≤ F U

/-- A domain on which each single-element exclusion has a cheap optimal cap. -/
structure Rich (D : Finset (Finset V)) (F : Finset V → ℝ) (T : Finset V) (η : ℝ) : Prop where
  ring : UnionInterClosed D
  empty : ∅ ∈ D
  top : T ∈ D
  largest : ∀ ⦃X⦄, X ∈ D → X ⊆ T
  optimal : Optimal D F T
  exclude : ∀ v, ∃ N ∈ D, v ∉ N ∧ (∀ ⦃X⦄, X ∈ D → v ∉ X → X ⊆ N) ∧
    Optimal D F N ∧ F T - η ≤ F N

/-- Use Lemma 3.1 on a finite indexing of the ground set. Both the trimmed
union and the unions surviving individual exclusions use this estimate. -/
theorem maximalUnion [Fintype V] (hL : UnionInterClosed L) (h0 : ∅ ∈ L)
    (hF : RewardSupermodular L F) (hz : F ∅ = 0)
    (hm : ∀ X ∈ S, MinimalPositive L F X) : Optimal L F (cover S) := by
  let e := Fintype.equivFin V
  let a (X : Finset V) := X.map e.toEmbedding
  let D := L.image a
  let f (X) := F (Finset.map e.symm.toEmbedding X)
  have val (X) : f (a X) = F X := by simp [f,a,Finset.map_map]
  have sub (X Y) : a X ⊆ a Y ↔ X ⊆ Y := Finset.map_subset_map
  have ring : RingFamily D := by
    constructor
    · intro X hx Y hy
      obtain ⟨X,mx,rfl⟩ := mem_image.mp hx
      obtain ⟨Y,my,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,hL.union mx my,map_union ..⟩
    · intro X hx Y hy
      obtain ⟨X,mx,rfl⟩ := mem_image.mp hx
      obtain ⟨Y,my,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,hL.inter mx my,map_inter ..⟩
  have sm : Supermodular D f := by
    intro X Y hx hy
    obtain ⟨X,mx,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,my,rfl⟩ := mem_image.mp hy
    have i : a (X ∩ Y) = a X ∩ a Y := map_inter ..
    have u : a (X ∪ Y) = a X ∪ a Y := map_union ..
    simpa only [Pi.neg_apply, ← neg_add, neg_le_neg_iff, ← i, ← u, val] using hF mx my
  have empty : ∅ ∈ D := mem_image.mpr ⟨∅,h0,by simp [a]⟩
  have hmin : ∀ X ∈ S.image a, CongruencySubmodular.Transversals.MinimalPositive D f X := by
    intro X hx
    obtain ⟨X,mx,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hp,minimal⟩ := hm X mx
    refine ⟨⟨mem_image_of_mem _ hl,by rwa [val]⟩,?_⟩
    rintro Y ⟨hy,pos⟩ le
    obtain ⟨Y,my,rfl⟩ := mem_image.mp hy
    rw [val] at pos
    exact (sub X Y).mpr (by_contra fun hn ↦ pos.not_ge (minimal _ my ⟨(sub Y X).mp le,hn⟩))
  have top := (CongruencySubmodular.unionsOfMinimalPositiveSets _ D ring empty f sm
    (by simpa [f] using hz) _ hmin).2.1
  have eq : cover (S.image a) = a (cover S) := by
    ext i
    obtain ⟨v,rfl⟩ := e.surjective i
    simp [a,mem_cover]
  intro X hx hsub
  have h := top (a X) (mem_image_of_mem _ hx)
    (show a X ⊆ cover (S.image a) by rw [eq]; exact (sub ..).mpr hsub)
  change f (a X) ≤ f (cover (S.image a)) at h
  rwa [eq,val,val] at h

/-- Restrict to the implications valid on the generators. Each implication is
preserved under union and intersection, so this is still a ring family. -/
theorem rich_domain [Fintype V] (hL : UnionInterClosed L) (h0 : ∅ ∈ L) (hF : RewardSupermodular L F)
    (hz : F ∅ = 0) (hm : ∀ X ∈ S, MinimalPositive L F X)
    (hcost : ∀ v, F (cover S) - η ≤ F (cover (avoid S {v}))) :
    ∃ D, S ⊆ D ∧ D ⊆ L ∧ Rich D F (cover S) η := by
  let N (v : V) := cover (avoid S {v})
  let D := L.filter fun X ↦ X ⊆ cover S ∧ ∀ v ∉ X, X ⊆ N v
  have hd : D ⊆ L := filter_subset _ _
  have ring : UnionInterClosed D := by
    constructor
    · intro X Y hx hy
      obtain ⟨hxl, hxt, hxv⟩ := mem_filter.mp hx
      obtain ⟨hyl, hyt, hyv⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hL.union hxl hyl, union_subset hxt hyt, fun v hv ↦ ?_⟩
      exact union_subset (hxv _ fun h ↦ hv (mem_union_left _ h))
        (hyv _ fun h ↦ hv (mem_union_right _ h))
    intro X Y hx hy
    obtain ⟨hxl, hxt, hxv⟩ := mem_filter.mp hx
    obtain ⟨hyl, _, hyv⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hL.inter hxl hyl, inter_subset_left.trans hxt, fun v hv ↦ ?_⟩
    by_cases h : v ∈ X
    · exact inter_subset_right.trans (hyv _ fun h' ↦ hv (mem_inter.mpr ⟨h, h'⟩))
    exact inter_subset_left.trans (hxv _ h)
  have empty : ∅ ∈ D :=
    mem_filter.mpr ⟨h0, empty_subset _, fun _ _ ↦ empty_subset _⟩
  have hs : S ⊆ D := by
    intro X hx
    refine mem_filter.mpr ⟨(hm X hx).1, subset_cover hx, fun v hv ↦ ?_⟩
    exact subset_cover (mem_avoid.mpr ⟨hx, by simpa using hv⟩)
  refine ⟨D, hs, hd, ring, empty, cover_mem ring empty hs, fun _ hx ↦ (mem_filter.mp hx).2.1,
    fun _ hx ↦ maximalUnion hL h0 hF hz hm (hd hx), fun v ↦ ?_⟩
  refine ⟨N v, cover_mem ring empty (fun X hx ↦ hs (mem_avoid.mp hx).1), ?_,
    fun _ hx hv ↦ (mem_filter.mp hx).2.2 v hv, ?_, hcost v⟩
  · rintro hv
    obtain ⟨X, hx, hvx⟩ := mem_cover.mp hv
    exact disjoint_left.mp (mem_avoid.mp hx).2 hvx (mem_singleton_self _)
  exact fun _ hx ↦ maximalUnion hL h0 hF hz (fun X h ↦ hm X (mem_avoid.mp h).1) (hd hx)

/-- Intersect S with a finite collection of bounds. -/
def limits (S : Finset V) (s : Finset ι) (A : ι → Finset V) : Finset V :=
  S.filter fun v ↦ ∀ i ∈ s, v ∈ A i

@[simp] theorem mem_limits {U : Finset V} {s : Finset ι} {A : ι → Finset V} {v : V} :
    v ∈ limits U s A ↔ v ∈ U ∧ ∀ i ∈ s, v ∈ A i := mem_filter

theorem limits_mem (hD : UnionInterClosed D) {U : Finset V} (hu : U ∈ D) (s : Finset ι)
    {A : ι → Finset V} (ha : ∀ i, A i ∈ D) : limits U s A ∈ D := by
  obtain ⟨W, hw, he⟩ := hD.inter_all hu s A ha
  rwa [show limits U s A = W from Finset.ext fun v ↦ mem_limits.trans (he v).symm]

/-- The loss from simultaneous bounds is controlled by individual losses against
possibly different optimal upper sets. Used twice in the proof of Lemma C.1. -/
theorem limits_cost (hD : UnionInterClosed D) (hF : RewardSupermodular D F)
    {U : Finset V} (hu : U ∈ D) (s : Finset ι) (A B : ι → Finset V)
    (ha : ∀ i, A i ∈ D) (hb : ∀ i, Optimal D F (B i))
    (hab : ∀ i, A i ⊆ B i) (hub : ∀ i, U ⊆ B i) :
    F U - F (limits U s A) ≤ ∑ i ∈ s, (F (B i) - F (A i)) := by
  induction s using Finset.induction_on with
  | empty => simp [limits]
  | @insert i s hi ih =>
    have he : limits U (insert i s) A = limits U s A ∩ A i := by
      ext
      simp [and_left_comm, and_comm]
    have hw := limits_mem hD hu s ha
    have ht := hb i (hD.union hw (ha i))
      (union_subset ((filter_subset _ _).trans (hub i)) (hab i))
    rw [he, sum_insert hi]
    linarith [hF hw (ha i)]

/-- Cheap exclusion of an arbitrary finite set. -/
theorem Rich.exclude_many (hD : Rich D F T η) (hF : RewardSupermodular D F) (P : Finset V) :
    ∃ U ∈ D, Disjoint U P ∧ (∀ ⦃X⦄, X ∈ D → Disjoint X P → X ⊆ U) ∧
      F T - P.card * η ≤ F U := by
  choose N hn hv hmax _ hcost using hD.exclude
  refine ⟨limits T P N, limits_mem hD.ring hD.top P hn, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun v h hp ↦ hv v ((mem_limits.mp h).2 v hp)
  · intro X hx hd v hvx
    exact mem_limits.mpr ⟨hD.largest hx hvx, fun i hi ↦
      hmax i hx (fun h ↦ disjoint_left.mp hd h hi) hvx⟩
  have hl := limits_cost hD.ring hF hD.top P N (fun _ ↦ T) hn (fun _ ↦ hD.optimal)
    (fun i ↦ hD.largest (hn i)) (fun _ ↦ Subset.rfl)
  have hc : (∑ i ∈ P, (F T - F (N i))) ≤ P.card * η := by
    simpa using sum_le_sum (s := P) (f := fun i ↦ F T - F (N i)) (g := fun _ ↦ η)
      (fun i _ ↦ by linarith [hcost i])
  linarith

end GroupOptimization.Positive.Local
