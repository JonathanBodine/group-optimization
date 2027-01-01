import GeneralDeltaIP.AstraRegular.GridGrowth

/-! # Good flats, projective simplification and upper levels -/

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

structure Simplifies (U : Space 𝕜 E) (D : Set E) : Prop where
  live : ∀ i ∈ D, ∃ x ∈ U, x i ≠ 0
  distinct : ∀ i ∈ D, ∀ j ∈ D, hull U {i} = hull U {j} → i = j
  cover : ∀ i, (∀ x ∈ U, x i = 0) ∨ ∃ e ∈ D, hull U {i} = hull U {e}

theorem representatives [Fintype E] (U : Space 𝕜 E) : ∃ D, Simplifies U D := by
  choose r mem live eq using fun P : Points U Set.univ ↦ point_generator P.property
  refine ⟨Set.range r,?_,?_,?_⟩
  · rintro _ ⟨P,rfl⟩
    by_contra! off
    exact live P ((mem_hull U ∅ _).mpr fun x hx ↦ off x hx.1)
  · rintro _ ⟨P,rfl⟩ _ ⟨Q,rfl⟩ same
    rw [eq,eq] at same
    exact congrArg r (Subtype.ext same)
  intro i
  by_cases h : i ∈ hull U ∅
  · left
    intro x hx
    exact (mem_hull U ∅ _).mp h x ⟨hx,LinearMap.mem_ker.mpr (funext fun e ↦ e.property.elim)⟩
  let A : Points U Set.univ := ⟨_,singleton_point (sub_hull U _ (Set.mem_univ _)) h⟩
  exact .inr ⟨_,Set.mem_range_self (f := r) A,(eq A).symm⟩

end

section

variable {E : Type}

def Level (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) :=
  ∀ P ∈ F, Flat U P ∧ rk U P = j

def Quality (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) :=
  Level U j F ∧ ∀ P ∈ F, Good U P

def above (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) :=
  {Q | Flat U Q ∧ rk U Q = j+1 ∧ ∃ P ∈ F, ∃ R ∈ F, P ≠ R ∧ P ⊆ Q ∧ R ⊆ Q ∧ ¬ Q ⊆ P ∪ R}

def reduceAt (U : Space 𝕜 E) (F : Set (Set E)) (e : E) :=
  hull (center U {e}) '' {P ∈ F | e ∉ P}

def overFlat (U : Space 𝕜 E) (F : Set (Set E)) (e : E) (Q : Set E) :=
  {P ∈ F | e ∉ P ∧ hull (center U {e}) P = Q}

def totalLoss [Fintype E] (U : Space 𝕜 E) (F : Set (Set E)) (D : Set E) :=
  ∑ e ∈ D.toFinset, (F.ncard - (reduceAt U F e).ncard)

def flatCost (𝕜 : Type) [Fintype 𝕜] (j : ℕ) := Fintype.card 𝕜 ^ j * 2 ^ (Fintype.card 𝕜 ^ j)

def UpperQuality (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)),
    Quality U j F → Quality U (j+1) (above U j F) ∧
      ∀ e, Quality (center U {e}) j (reduceAt U F e) ∧
        reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e)

def Collide (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) (D : Set E),
    Level U j F → Simplifies U D → ∀ Q,
      Q ∈ above U j F ↔ ∃ e ∈ D, 2 ≤ (overFlat U F e Q).ncard

def LossFormula (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) (e : E),
    Level U j F → e ∉ hull U ∅ →
    F.ncard = (reduceAt U F e).ncard + {P ∈ F | e ∈ P}.ncard +
      ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1)

def LossBounds (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (j : ℕ) (F : Set (Set E)) (D : Set E),
    Level U j F → Simplifies U D →
      (above U j F).ncard ≤ totalLoss U F D ∧
      totalLoss U F D ≤ Fintype.card 𝕜 ^ j * F.ncard + flatCost 𝕜 (j+1) * (above U j F).ncard

def GrowthBound (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ j : ℕ, 1 ≤ j → ∃ c : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set (Set E)),
      OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D F : Set E} {i j : E}

theorem rep_live (rep : Simplifies U D) (hi : i ∈ D) : i ∉ hull U ∅ := by
  intro loop
  obtain ⟨x,hx,nz⟩ := rep.live _ hi
  exact nz ((mem_hull U ∅ i).mp loop x ⟨hx,LinearMap.mem_ker.mpr
    (funext fun e ↦ e.property.elim)⟩)

theorem reps_in_flat (rep : Simplifies U D) (flat : Flat U F) :
    (D ∩ F).ncard = pts U F := by
  let f (e : ↥(D ∩ F)) : Points U F :=
    ⟨hull U {e.val},singleton_point (sub_hull U _ e.property.2) (rep_live rep e.property.1)⟩
  have inj : Injective f := by
    intro e d eq
    exact Subtype.ext (rep.distinct _ e.property.1 _ d.property.1
      (congrArg Subtype.val eq))
  have onto : Surjective f := by
    rintro ⟨P,hp⟩
    obtain ⟨x,_,live,eq⟩ := point_generator hp
    rcases rep.cover x with dead|⟨e,he,same⟩
    · exact (live ((mem_hull U ∅ x).mpr fun z hz ↦ dead z hz.1)).elim
    have read := (same).symm.trans eq
    have mem := read.subset (sub_hull U {e} rfl)
    have inside : e ∈ F := (show hull U F = F from flat).subset (hp.2.2 mem)
    exact ⟨⟨e,he,inside⟩,Subtype.ext read⟩
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

theorem reps_bound [Fintype 𝕜] (rep : Simplifies U D) (flat : Flat U F) :
    (D ∩ F).ncard ≤ Fintype.card 𝕜 ^ rk U F :=
  (reps_in_flat rep flat).trans_le (pts_le_pow U F)

end

section

variable [Fintype 𝕜]

namespace Height

theorem count (growth : LayerGrowth 𝕜) {E : Type} [Fintype E] {n t : ℕ}
    {U : Space 𝕜 E} {F : ℕ → Set E} (excluded : OmitBoth n U) (lad : Ladder U F t)
    (dim : rk U (F 0) = (n+1)^2) : pts U (F 0) + t ≤ Fintype.card 𝕜 ^ ((n+1)^2) := by
  induction t generalizing U F with
  | zero =>
    rw [add_zero,← dim]
    exact pts_le_pow U _
  | succ t ih =>
    have layer := lad.step 0 (Nat.succ_pos _)
    have rise : rk U (F 1) = (n+1)^2 + 1 := layer.rise.trans (by rw [dim])
    obtain ⟨e,he,more⟩ := growth n U (F 0) (F 1) excluded layer (by omega)
    have live : rk U {e} = 1 := rank_one_iff.mpr fun loop ↦
      he.2 (layer.low.contains_hull (Set.empty_subset _) loop)
    have hit : {e} ⊆ F 1 := Set.singleton_subset_iff.mpr he.1
    have rank := pinned_rank U hit
    have next : Ladder U (fun j ↦ F (1+j)) t := tail (i := 1) lad (by omega)
    have total := ih (paddedExclusion n U {e} excluded).1 (pinned next hit)
      (show rk (center U {e}) (F 1) = (n+1)^2 by omega)
    change pts (center U {e}) (F 1) + t ≤ _ at total
    omega

end Height

theorem layerBound_of_growth (h : LayerGrowth 𝕜) : LayerBound 𝕜 := by
  intro E _ n U F t excluded lad low
  obtain ⟨D,sub,rank⟩ := Height.normalize U (F 0) low
  exact (Nat.le_add_left ..).trans (Height.count h (paddedExclusion n U D excluded).1
    (Height.pinned lad sub) rank)

theorem goodLimit_of_bound (h : LayerBound 𝕜) : GoodLimit 𝕜 := by
  rintro E _ n U P excluded ⟨F,t,lad,start,rfl⟩
  have dim := (Height.at_index lad le_rfl).2.2
  let b := (n+1)^2
  by_cases le : b-1 ≤ t
  · have low := (Height.at_index lad le).2.2
    have limit := h n U _ _ excluded (Height.tail lad le)
      (show b ≤ rk U (F (b-1)) by omega)
    have pos : 0 < (n+1)^2 := by positivity
    unfold b at limit le
    omega
  unfold b at le
  rw [dim, start]
  exact (show 1 + t ≤ (n+1)^2 by omega).trans (Nat.le_add_right ..)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : Set (Set E)} {j : ℕ}

/-- The second witness lies in the closure of the difference from the first.
An extra point outside both witnesses then raises the rank to the full level. -/
theorem Quality.upper (h : Quality U j F) : Quality U (j+1) (above U j F) := by
  refine ⟨fun _ hq ↦ ⟨hq.1,hq.2.1⟩,?_⟩
  rintro Q ⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩
  obtain ⟨fp,rp⟩ := h.1 P hp
  obtain ⟨fr,rr⟩ := h.1 R hr
  have sub : R ⊆ hull U (Q \ P) := by
    have cov : R ⊆ P ∪ hull U (Q \ P) := by
      intro i hi
      by_cases hin : i ∈ P
      · exact .inl hin
      exact .inr (sub_hull U _ ⟨rqsub hi,hin⟩)
    refine (goodCover U R P _ (h.2 R hr) fp (flat_hull _ _) cov).resolve_left ?_
    intro incl
    exact ne ((fp.hull_eq_of_rank incl (rr.trans rp.symm)).symm.trans fr)
  obtain ⟨e,eq,miss⟩ := Set.not_subset.mp out
  obtain ⟨ep,er⟩ := not_or.mp miss
  have less : rk U R < rk U (insert e R) :=
    lt_of_le_of_ne (Linking.mono U (Set.subset_insert e R))
      (fun same ↦ er (fr.contains_hull Set.Subset.rfl same.symm))
  have more := Linking.mono U (Set.insert_subset (sub_hull U (Q \ P) ⟨eq,ep⟩) sub)
  rw [rank_hull] at more
  refine (h.2 P hp).extend ⟨fp,fq,pq,by omega,?_⟩
  exact le_antisymm (Linking.mono U Set.sdiff_subset) (by omega)

theorem Quality.reduced (h : Quality U j F) (e : E) :
    Quality (center U {e}) j (reduceAt U F e) := by
  constructor
  · rintro _ ⟨P,⟨hp,off⟩,rfl⟩
    obtain ⟨fp,rp⟩ := h.1 P hp
    refine ⟨flat_hull _ _,?_⟩
    rw [rank_hull,fp.rank_project off Set.Subset.rfl,rp]
  rintro _ ⟨P,⟨hp,off⟩,rfl⟩
  exact goodProjection U P e (h.2 P hp) off

/-- Intersecting the two projected witnesses with Q recovers the witnesses.
This preserves both their distinctness and the point outside their union. -/
theorem Level.reduce_above (h : Level U j F) (e : E) :
    reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e) := by
  rintro _ ⟨Q,⟨⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩,off⟩,rfl⟩
  have p := Growth.restrict_hull (h P hp).1 pq fq off
  have r := Growth.restrict_hull (h R hr).1 rqsub fq off
  refine ⟨flat_hull _ _,?_,_,⟨P,⟨hp,fun mem ↦ off (pq mem)⟩,rfl⟩,
    _,⟨R,⟨hr,fun mem ↦ off (rqsub mem)⟩,rfl⟩,?_,hull_mono _ pq,hull_mono _ rqsub,?_⟩
  · rw [rank_hull,fq.rank_project off Set.Subset.rfl,rq]
  · intro same
    rw [same,r] at p
    exact ne p.symm
  intro cover
  apply out
  intro i hi
  rcases cover (sub_hull _ _ hi) with mem | mem
  · exact .inl (p.subset ⟨mem,hi⟩)
  exact .inr (r.subset ⟨mem,hi⟩)

theorem upperQuality : UpperQuality 𝕜 := by
  intro E _ U j F h
  exact ⟨h.upper,fun e ↦ ⟨h.reduced e,h.1.reduce_above e⟩⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
