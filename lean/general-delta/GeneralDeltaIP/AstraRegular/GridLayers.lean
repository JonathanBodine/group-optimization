import GeneralDeltaIP.AstraRegular.GridFlat

/-! # Spanning layers and their behavior under contraction -/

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

structure Layer (U : Space 𝕜 E) (P Q : Set E) : Prop where
  low : Flat U P
  high : Flat U Q
  sub : P ⊆ Q
  rise : rk U Q = rk U P + 1
  span : rk U (Q \ P) = rk U Q

structure Ladder (U : Space 𝕜 E) (F : ℕ → Set E) (t : ℕ) : Prop where
  start : Flat U (F 0)
  step : ∀ i < t, Layer U (F i) (F (i+1))

def Good (U : Space 𝕜 E) (P : Set E) :=
  ∃ (F : ℕ → Set E) (t : ℕ), Ladder U F t ∧ rk U (F 0) = 1 ∧ F t = P

def GridBasis (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (J : Set E),
    rk U J = J.ncard → (n+1)^2 ≤ J.ncard →
    ∀ z : Bits 𝕜 E, (∀ i ∈ J, z i ≠ 0) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ (e : E) (a : 𝕜ˣ), ∀ x ∈ U,
      x e = ↑a * (x i / z i - x j / z j)) →
      ScaledMinor U (gradient 𝕜 n)

def LayerGrowth (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (P Q : Set E),
    OmitBoth n U → Layer U P Q → (n+1)^2 ≤ rk U Q →
    ∃ e ∈ Q \ P, pts U P < pts (center U {e}) Q

def LayerBound (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (F : ℕ → Set E) (t : ℕ),
    OmitBoth n U → Ladder U F t → (n+1)^2 ≤ rk U (F 0) → t ≤ Fintype.card 𝕜 ^ ((n+1)^2)

def GoodLimit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (P : Set E),
    OmitBoth n U → Good U P → rk U P ≤ (n+1)^2 + Fintype.card 𝕜 ^ ((n+1)^2)

def GoodCover (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P A B : Set E),
    Good U P → Flat U A → Flat U B → P ⊆ A ∪ B → P ⊆ A ∨ P ⊆ B

def GoodProjection (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set E) (e : E),
    Good U P → e ∉ P → Good (center U {e}) (hull (center U {e}) P)

end

section

variable {E : Type} {U : Space 𝕜 E} {P Q : Set E} {F : ℕ → Set E} {t i j : ℕ}

theorem Ladder.flatAt (h : Ladder U F t) (hi : i ≤ t) : Flat U (F i) := by
  cases i with
  | zero => exact h.start
  | succ i => exact (h.step i hi).high

theorem Ladder.rankAt (h : Ladder U F t) (hi : i ≤ t) : rk U (F i) = rk U (F 0) + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [(h.step i hi).rise,ih (by omega),Nat.add_assoc]

theorem Ladder.monoAt (h : Ladder U F t) (hij : i ≤ j) (hj : j ≤ t) : F i ⊆ F j := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step j hj).sub

theorem Good.flat (h : Good U P) : Flat U P := by
  obtain ⟨F,t,lad,_,rfl⟩ := h
  exact lad.flatAt le_rfl

theorem Good.one (flat : Flat U P) (one : rk U P = 1) : Good U P :=
  ⟨fun _ ↦ P,0,⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,one,rfl⟩

theorem Good.extend (h : Good U P) (layer : Layer U P Q) : Good U Q := by
  obtain ⟨F,t,lad,one,rfl⟩ := h
  let G := fun i ↦ if i ≤ t then F i else Q
  have eq (i : ℕ) (hi : i ≤ t) : G i = F i := ite_eq_left hi
  have last : G (t+1) = Q := ite_eq_right (by omega)
  refine ⟨G,t+1,⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact layer
  · rw [eq 0 (Nat.zero_le _),one]

variable [Fintype E] {S : Set E} {e a : E}

/-- A spanning subset of a flat has that flat as its hull. -/
theorem Flat.hull_eq_of_rank (h : Flat U P) (sub : S ⊆ P) (rank : rk U S = rk U P) :
    hull U S = P := by
  refine Set.Subset.antisymm (h.contains_hull sub) ?_
  intro i hi
  change rk U (insert i S) = rk U S
  exact le_antisymm ((Linking.mono U (Set.insert_subset hi sub)).trans_eq rank.symm)
    (Linking.mono U (Set.subset_insert _ _))

/-- An external contraction preserves the rank of every subset of the flat. -/
theorem Flat.rank_project (h : Flat U P) (he : e ∉ P) (sub : S ⊆ P) :
    rk (center U {e}) S = rk U S := by
  have ne : rk U (insert e S) ≠ rk U S := fun eq ↦ he (h.contains_hull sub eq)
  have lo := Linking.mono U (Set.subset_insert e S)
  have hi := Capacity.subadd U S {e}
  have one := Capacity.card U {e}
  rw [Set.ncard_singleton] at one
  have pin := Outside.pin_rank U {e} S
  rw [Set.union_comm,Set.singleton_union] at hi pin
  omega

theorem Flat.mem_project (h : Flat U P) (he : e ∉ P) (sub : S ⊆ P) (ha : a ∈ P) :
    a ∈ hull (center U {e}) S ↔ a ∈ hull U S := by
  change rk _ (insert a S) = rk _ S ↔ rk _ (insert a S) = rk _ S
  rw [h.rank_project he (Set.insert_subset ha sub),h.rank_project he sub]

theorem Layer.project (h : Layer U P Q) (he : e ∉ Q) :
    Layer (center U {e}) (hull (center U {e}) P) (hull (center U {e}) Q) := by
  let V := center U {e}
  refine ⟨flat_hull _ _,flat_hull _ _,hull_mono _ h.sub,?_,?_⟩
  · rw [rank_hull,rank_hull,h.high.rank_project he Set.Subset.rfl,
      h.high.rank_project he h.sub,h.rise]
  have sub : Q \ P ⊆ hull V Q \ hull V P := by
    rintro a ⟨ha,hp⟩
    exact ⟨sub_hull V Q ha,fun mem ↦ hp (h.low.contains_hull Set.Subset.rfl
      ((h.high.mem_project he h.sub ha).mp mem))⟩
  refine le_antisymm (Linking.mono _ Set.sdiff_subset) (le_trans ?_ (Linking.mono V sub))
  unfold V
  rw [rank_hull,h.high.rank_project he Set.Subset.rfl,
    h.high.rank_project he Set.sdiff_subset,h.span]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q A B : Set E}

/-- Once the low flat is on one side of a cover, either that side spans
the high flat or the other side contains the whole spanning difference. -/
private theorem cover_step (h : Layer U P Q) (fa : Flat U A) (fb : Flat U B)
    (cov : Q ⊆ A ∪ B) (low : P ⊆ A) : Q ⊆ A ∨ Q ⊆ B := by
  by_cases sub : Q \ P ⊆ B
  · right
    exact (h.high.hull_eq_of_rank Set.sdiff_subset h.span).symm.subset.trans (fb.contains_hull sub)
  obtain ⟨e,⟨eq,ep⟩,eb⟩ := Set.not_subset.mp sub
  have ea := (cov eq).resolve_right eb
  have neq : rk U (insert e P) ≠ rk U P :=
    fun mem ↦ ep (h.low.contains_hull Set.Subset.rfl mem)
  have inside := Set.insert_subset eq h.sub
  have rank : rk U (insert e P) = rk U Q := by
    have := Linking.mono U (Set.subset_insert e P)
    have := Linking.mono U inside
    have := h.rise
    omega
  left
  exact (h.high.hull_eq_of_rank inside rank).symm.subset.trans
    (fa.contains_hull (Set.insert_subset ea low))

theorem goodCover : GoodCover 𝕜 := by
  intro E _ U P A B good fa fb
  obtain ⟨F,t,lad,one,rfl⟩ := good
  induction t with
  | zero =>
    intro cov
    have pt : F 0 ∈ Points U (F 0) := ⟨lad.start,one,sub_hull _ _⟩
    obtain ⟨e,he,_,eq⟩ := point_generator pt
    rcases cov he with ha | hb
    · exact Or.inl (eq.symm.subset.trans (fa.contains_hull (Set.singleton_subset_iff.mpr ha)))
    · exact Or.inr (eq.symm.subset.trans (fb.contains_hull (Set.singleton_subset_iff.mpr hb)))
  | succ t ih =>
    intro cov
    have step := lad.step t (by omega)
    have before : Ladder U F t := ⟨lad.start,fun i hi ↦ lad.step i (by omega)⟩
    rcases ih before (step.sub.trans cov) with ha | hb
    · exact cover_step step fa fb cov ha
    · exact (cover_step step fb fa (cov.trans (Set.union_comm _ _).subset) hb).symm

theorem Ladder.project {F : ℕ → Set E} {t : ℕ} {e : E} (h : Ladder U F t) (he : e ∉ F t) :
    Ladder (center U {e}) (fun i ↦ hull (center U {e}) (F i)) t :=
  ⟨flat_hull _ _,fun i hi ↦ (h.step i hi).project (fun mem ↦ he (h.monoAt hi le_rfl mem))⟩

theorem goodProjection : GoodProjection 𝕜 := by
  intro E _ U P e good
  obtain ⟨F,t,lad,one,rfl⟩ := good
  intro he
  refine ⟨_,_,lad.project he,?_,rfl⟩
  rw [rank_hull,(lad.flatAt le_rfl).rank_project he (lad.monoAt (Nat.zero_le _) le_rfl),one]

end

section

namespace Height


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : ℕ → Set E}
    {P Q D : Set E} {t i : ℕ}

theorem pinned_rank (U : Space 𝕜 E) (sub : D ⊆ P) :
    rk (center U D) P + rk U D = rk U P := by
  rw [Outside.pin_rank,Set.union_eq_self_of_subset_right sub]

theorem pinned_flat (flat : Flat U P) (sub : D ⊆ P) : Flat (center U D) P := by
  rw [Flat,hull_center,Set.union_eq_self_of_subset_right sub]
  exact flat

theorem pinned_layer (step : Layer U P Q) (sub : D ⊆ P) : Layer (center U D) P Q := by
  have total := pinned_rank U (sub.trans step.sub)
  refine ⟨pinned_flat step.low sub,pinned_flat step.high (sub.trans step.sub),step.sub,?_,?_⟩
  · have := pinned_rank U sub
    have := step.rise
    omega
  have inc : Q \ P ⊆ (Q \ P) ∪ D := Set.subset_union_left
  have high := Linking.mono U (Set.union_subset (show Q \ P ⊆ Q from Set.sdiff_subset)
    (sub.trans step.sub))
  have low := Linking.mono U inc
  rw [step.span] at low
  have := Outside.pin_rank U D (Q \ P)
  omega

omit [Fintype E] in
theorem at_index (lad : Ladder U F t) (le : i ≤ t) :
    F 0 ⊆ F i ∧ Flat U (F i) ∧ rk U (F i) = rk U (F 0) + i := by
  induction i with
  | zero => exact ⟨Set.Subset.rfl,lad.start,rfl⟩
  | succ i ih =>
    obtain ⟨sub,_,dim⟩ := ih (by omega)
    have layer := lad.step i le
    exact ⟨sub.trans layer.sub,layer.high,by rw [layer.rise,dim]; omega⟩

theorem pinned (lad : Ladder U F t) (sub : D ⊆ F 0) : Ladder (center U D) F t :=
  ⟨pinned_flat lad.start sub,fun i lt ↦
    pinned_layer (lad.step i lt) (sub.trans (at_index lad lt.le).1)⟩

omit [Fintype E] in
theorem tail (lad : Ladder U F t) (le : i ≤ t) :
    Ladder U (fun j ↦ F (i+j)) (t-i) :=
  ⟨(at_index lad le).2.1,fun j lt ↦ lad.step (i+j) (by omega)⟩

theorem normalize {b : ℕ} (U : Space 𝕜 E) (P : Set E) (low : b ≤ rk U P) :
    ∃ D ⊆ P, rk (center U D) P = b := by
  obtain ⟨A,sub,_,span,ind⟩ := rank_extend U ∅ P
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  obtain ⟨D,ds,num⟩ := Set.exists_subset_card_eq (show rk U P - b ≤ A.ncard by omega)
  have dim := Capacity.sub_ind ind ds
  have eq := pinned_rank U (ds.trans sub)
  exact ⟨D,ds.trans sub,by omega⟩

end Height

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

namespace Growth

theorem restrict_hull (hp : Flat U P) (sub : P ⊆ S) (hs : Flat U S) (off : i ∉ S) :
    hull (center U {i}) P ∩ S = P := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (sub_hull _ _) sub)
  intro j hj
  exact (show hull U P = P from hp).subset ((hs.mem_project off sub hj.2).mp hj.1)

theorem all_old (hp : Flat U P) (sub : P ⊆ Q) (off : i ∉ P)
    (small : pts (center U {i}) Q ≤ pts U P) :
    Points (center U {i}) Q = hull (center U {i}) '' Points U P := by
  have inside {R : Set E} (h : R ∈ Points U P) : R ⊆ P :=
    h.2.2.trans (show hull U P = P from hp).subset
  have inj : Set.InjOn (hull (center U {i})) (Points U P) := by
    intro R hr S hs same
    rw [← restrict_hull hr.1 (inside hr) hp off,same,restrict_hull hs.1 (inside hs) hp off]
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨R,hr,rfl⟩
    refine ⟨flat_hull _ _,?_,hull_mono _ ((inside hr).trans sub)⟩
    rw [rank_hull,hp.rank_project off (inside hr),hr.2.1]
  rw [inj.ncard_image]
  exact small

end Growth

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
