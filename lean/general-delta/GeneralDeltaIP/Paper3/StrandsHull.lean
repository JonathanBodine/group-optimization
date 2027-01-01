import GeneralDeltaIP.Paper3.StrandsRank

/-!
# Closure, points and spanning layers for abstract matroids
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type}

def hull (U : Rank E) (S : Set E) := {i | rk U (insert i S) = rk U S}

def Flat (U : Rank E) (F : Set E) := hull U F = F

def Points (U : Rank E) (F : Set E) :=
  {P : Set E | Flat U P ∧ rk U P = 1 ∧ P ⊆ hull U F}

def pts (U : Rank E) (F : Set E) := (Points U F).ncard

structure Layer (U : Rank E) (P Q : Set E) : Prop where
  low : Flat U P
  high : Flat U Q
  sub : P ⊆ Q
  rise : rk U Q = rk U P + 1
  span : rk U (Q \ P) = rk U Q

structure Ladder (U : Rank E) (F : ℕ → Set E) (t : ℕ) : Prop where
  start : Flat U (F 0)
  step : ∀ i < t, Layer U (F i) (F (i+1))

def Good (U : Rank E) (P : Set E) :=
  ∃ (F : ℕ → Set E) (t : ℕ), Ladder U F t ∧ rk U (F 0) = 1 ∧ F t = P

def GoodCover : Prop :=
  ∀ {E : Type} [Fintype E] (U : Rank E) (P A B : Set E),
    Good U P → Flat U A → Flat U B → P ⊆ A ∪ B → P ⊆ A ∨ P ⊆ B

def GoodProjection : Prop :=
  ∀ {E : Type} [Fintype E] (U : Rank E) (P : Set E) (e : E),
    Good U P → e ∉ P → Good (center U {e}) (hull (center U {e}) P)

variable {E : Type} (U : Rank E)

theorem sub_hull (S : Set E) : S ⊆ hull U S := by
  intro i hi
  change rk U (insert i S) = rk U S
  rw [Set.insert_eq_of_mem hi]

variable [Fintype E]

theorem hull_mono : Monotone (hull U) := by
  intro S T sub i hi
  have d := U.ins i sub
  change U.rk (insert i S) = U.rk S at hi
  exact le_antisymm (by omega) (U.mono (Set.subset_insert i T))

theorem rank_hull (S : Set E) : rk U (hull U S) = rk U S := by
  have aux (T : Set E) (sub : T ⊆ hull U S) : U.rk (T ∪ S) = U.rk S := by
    induction T, Set.toFinite T using Set.Finite.induction_on with
    | empty => simp
    | @insert i T _ _ ih =>
      rw [Set.insert_union,show U.rk (insert i (T ∪ S)) = U.rk (T ∪ S) from
        hull_mono U Set.subset_union_right (sub (Set.mem_insert _ _))]
      exact ih ((Set.subset_insert _ _).trans sub)
  simpa only [Set.union_eq_self_of_subset_right (sub_hull U S)] using
    aux (hull U S) Set.Subset.rfl

theorem flat_hull (S : Set E) : Flat U (hull U S) := by
  refine Set.Subset.antisymm ?_ (sub_hull U _)
  intro i hi
  change U.rk (insert i (hull U S)) = U.rk (hull U S) at hi
  exact le_antisymm ((U.mono (Set.insert_subset_insert (sub_hull U S))).trans_eq
    (hi.trans (rank_hull U S))) (U.mono (Set.subset_insert i S))

theorem hull_center (D S : Set E) : hull (center U D) S = hull U (S ∪ D) := by
  ext i
  change rk (center U D) (insert i S) = rk (center U D) S ↔
    rk U (insert i (S ∪ D)) = rk U (S ∪ D)
  rw [← Set.insert_union,← pin_rank,← pin_rank]
  exact Nat.add_right_cancel_iff.symm

variable {E : Type} [Fintype E] {U : Rank E} {F G P : Set E} {i j : E}

theorem Flat.contains_hull (flat : Flat U F) (sub : G ⊆ F) : hull U G ⊆ F :=
  (hull_mono U sub).trans (show hull U F = F from flat).subset

theorem points_mono (U : Rank E) : Monotone (Points U) :=
  fun _ _ sub _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans (hull_mono U sub)⟩

theorem pts_mono (U : Rank E) : Monotone (pts U) :=
  fun _ _ sub ↦ Set.ncard_le_ncard (points_mono U sub)

theorem rank_empty (U : Rank E) : rk U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using Rank.card U ∅)

theorem rank_one_iff : rk U {i} = 1 ↔ i ∉ hull U ∅ := by
  change rk U {i} = 1 ↔ ¬ rk U (insert i ∅) = rk U ∅
  have le := Rank.card U {i}
  rw [Set.ncard_singleton] at le
  rw [rank_empty,show insert i (∅ : Set E) = {i} by ext; simp]
  omega

theorem singleton_point (inside : i ∈ hull U F) (live : i ∉ hull U ∅) :
    hull U {i} ∈ Points U F :=
  ⟨flat_hull U _,(rank_hull U _).trans (rank_one_iff.mpr live),
    (flat_hull U _).contains_hull (Set.singleton_subset_iff.mpr inside)⟩

theorem point_eq_hull (hp : P ∈ Points U F) (hi : i ∈ P) (live : i ∉ hull U ∅) :
    hull U {i} = P := by
  have sub := Set.singleton_subset_iff.mpr hi
  apply Set.Subset.antisymm (Flat.contains_hull hp.1 sub)
  intro j hj
  change rk U (insert j {i}) = rk U {i}
  exact le_antisymm ((Rank.mono U (Set.insert_subset hj sub)).trans_eq
    (hp.2.1.trans (rank_one_iff.mpr live).symm)) (Rank.mono U (Set.subset_insert _ _))

theorem point_generator (hp : P ∈ Points U F) :
    ∃ i ∈ P, i ∉ hull U ∅ ∧ hull U {i} = P := by
  have no : ¬ P ⊆ hull U ∅ := by
    intro sub
    have le := Rank.mono U sub
    rw [hp.2.1,rank_hull,rank_empty] at le
    contradiction
  obtain ⟨i,hi,live⟩ := Set.not_subset.mp no
  exact ⟨i,hi,live,point_eq_hull hp hi live⟩

theorem Flat.contains_of_points (hg : Flat U G) (sub : Points U F ⊆ Points U G) :
    F ⊆ G := by
  intro i hi
  by_cases loop : i ∈ hull U ∅
  · exact hg.contains_hull (Set.empty_subset G) loop
  have point := singleton_point (sub_hull U F hi) loop
  exact hg.contains_hull Set.Subset.rfl ((sub point).2.2 (sub_hull U {i} rfl))

variable {E : Type} [Fintype E] (U : Rank E) (F : Set E)

theorem point_reps :
    ∃ r : Points U F → E, (∀ P, r P ∈ P.val ∧ hull U {r P} = P.val) ∧
      hull U (Set.range r) = hull U F := by
  choose r mem _live eq using fun P : Points U F ↦ point_generator P.property
  refine ⟨r,fun P ↦ ⟨mem P,eq P⟩,Set.Subset.antisymm ?_ ?_⟩
  · apply (flat_hull U F).contains_hull
    rintro _ ⟨P,rfl⟩
    exact P.property.2.2 (mem P)
  intro i hi
  by_cases loop : i ∈ hull U ∅
  · exact hull_mono U (Set.empty_subset _) loop
  let P : Points U F := ⟨hull U {i},singleton_point hi loop⟩
  have sub := hull_mono U (Set.singleton_subset_iff.mpr (Set.mem_range_self (f := r) P))
  rw [eq P] at sub
  exact sub (sub_hull U {i} rfl)

theorem rank_le_pts : rk U F ≤ pts U F := by
  obtain ⟨r,_,span⟩ := point_reps U F
  rw [← rank_hull U F,← span,rank_hull]
  refine (Rank.card U _).trans ?_
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization r) Set.rangeFactorization_surjective

theorem flats_le_pow :
    {G : Set E | Flat U G ∧ G ⊆ hull U F}.ncard ≤ 2 ^ pts U F := by
  let A := {G : Set E | Flat U G ∧ G ⊆ hull U F}
  let code (G : A) := {P : Points U F | P.val ∈ Points U G.val}
  have sub (G : A) : Points U G.val ⊆ Points U F := by
    intro P hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans ((flat_hull U _).contains_hull G.property.2)⟩
  have incl (G L : A) (le : code G ⊆ code L) : G.val ⊆ L.val := by
    refine Flat.contains_of_points L.property.1 ?_
    exact fun P hp ↦ le (show (⟨P,sub G hp⟩ : Points U F) ∈ code G from hp)
  have inj : Injective code := fun G L eq ↦
    Subtype.ext (Set.Subset.antisymm (incl G L eq.subset) (incl L G eq.symm.subset))
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_set] at le
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact le

variable {E : Type} {U : Rank E} {P Q : Set E} {F : ℕ → Set E} {t i j : ℕ}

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
  exact le_antisymm ((Rank.mono U (Set.insert_subset hi sub)).trans_eq rank.symm)
    (Rank.mono U (Set.subset_insert _ _))

/-- An external contraction preserves the rank of every subset of the flat. -/
theorem Flat.rank_project (h : Flat U P) (he : e ∉ P) (sub : S ⊆ P) :
    rk (center U {e}) S = rk U S := by
  have ne : rk U (insert e S) ≠ rk U S := fun eq ↦ he (h.contains_hull sub eq)
  have lo := Rank.mono U (Set.subset_insert e S)
  have hi := Rank.add U S {e}
  have one := Rank.card U {e}
  rw [Set.ncard_singleton] at one
  have pin := pin_rank U {e} S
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
  refine le_antisymm (Rank.mono _ Set.sdiff_subset) (le_trans ?_ (Rank.mono V sub))
  unfold V
  rw [rank_hull,h.high.rank_project he Set.Subset.rfl,
    h.high.rank_project he Set.sdiff_subset,h.span]

variable {E : Type} [Fintype E] {U : Rank E} {P Q A B : Set E}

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
    have := Rank.mono U (Set.subset_insert e P)
    have := Rank.mono U inside
    have := h.rise
    omega
  left
  exact (h.high.hull_eq_of_rank inside rank).symm.subset.trans
    (fa.contains_hull (Set.insert_subset ea low))

theorem goodCover : GoodCover := by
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

theorem goodProjection : GoodProjection := by
  intro E _ U P e good
  obtain ⟨F,t,lad,one,rfl⟩ := good
  intro he
  refine ⟨_,_,lad.project he,?_,rfl⟩
  rw [rank_hull,(lad.flatAt le_rfl).rank_project he (lad.monoAt (Nat.zero_le _) le_rfl),one]

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
