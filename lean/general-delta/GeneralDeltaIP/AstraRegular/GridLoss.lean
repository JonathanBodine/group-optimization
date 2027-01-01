import GeneralDeltaIP.AstraRegular.GridQuality

/-! # Summing projection losses and collisions over rank-one flats -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : Set (Set E)} {e : E}
  {P Q : Set E} {j : ℕ}

theorem overFlat_bounds (hp : P ∈ overFlat U F e Q) : e ∈ Q ∧ P ⊆ Q := by
  rw [← hp.2.2, hull_center]
  exact ⟨sub_hull U _ (.inr rfl), fun _ h ↦ sub_hull U _ (.inl h)⟩

namespace Collision

theorem rise (hp : Flat U P) (out : e ∉ P) :
    rk U (P ∪ {e}) = rk U P + 1 := by
  rw [← Outside.pin_rank, hp.rank_project out Set.Subset.rfl, rank_one_iff.mpr]
  exact fun h ↦ out (hp.contains_hull (Set.empty_subset _) h)

theorem above_of_many (level : Level U j F) (many : 2 ≤ (overFlat U F e Q).ncard) :
    Q ∈ above U j F := by
  have two : ¬ (overFlat U F e Q).Subsingleton :=
    fun one ↦ (Nat.not_lt_of_ge (Set.ncard_le_one_iff_subsingleton.mpr one)) many
  obtain ⟨P,hp,R,hr,ne⟩ := Set.not_subsingleton_iff.mp two
  obtain ⟨eq,sub⟩ := overFlat_bounds hp
  refine ⟨?_,?_,P,hp.1,R,hr.1,ne,sub,(overFlat_bounds hr).2,?_⟩
  · rw [← hp.2.2, hull_center]
    exact flat_hull _ _
  · obtain ⟨flat,rank⟩ := level P hp.1
    rw [← hp.2.2, hull_center, rank_hull, rise flat hp.2.1, rank]
  · exact fun cover ↦ (cover eq).elim hp.2.1 hr.2.1

theorem over_of_mem (level : Level U j F) (flat : Flat U Q) (rank : rk U Q = j+1)
    (hp : P ∈ F) (sub : P ⊆ Q) (inside : e ∈ Q) (out : e ∉ P) :
    P ∈ overFlat U F e Q := by
  refine ⟨hp,out,?_⟩
  rw [hull_center]
  apply flat.hull_eq_of_rank (Set.union_subset sub (Set.singleton_subset_iff.mpr inside))
  rw [rise (level P hp).1 out, (level P hp).2, rank]

end Collision

theorem collide : Collide 𝕜 := by
  intro E _ U j F D level simple Q
  constructor
  · rintro ⟨flat,rank,P,hp,R,hr,ne,sub,sub',miss⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp miss
    have live : ¬ ∀ x ∈ U, x a = 0 := by
      intro zero
      exact out (.inl ((level P hp).1.contains_hull Set.Subset.rfl
        ((mem_hull U P a).mpr fun x hx ↦ zero x hx.1)))
    obtain ⟨e,he,same⟩ := (simple.cover a).resolve_left live
    have iff (S : Set E) (fs : Flat U S) : a ∈ S ↔ e ∈ S := by
      have eq := same
      constructor
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.symm.subset (sub_hull U {e} rfl))
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.subset (sub_hull U {a} rfl))
    have inside := (iff Q flat).mp ha
    have left := Collision.over_of_mem level flat rank hp sub inside
      (fun h ↦ out (.inl ((iff P (level P hp).1).mpr h)))
    have right := Collision.over_of_mem level flat rank hr sub' inside
      (fun h ↦ out (.inr ((iff R (level R hr).1).mpr h)))
    refine ⟨e,he,?_⟩
    by_contra! small
    exact ne (Set.ncard_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ small) left right)
  · rintro ⟨e,_,many⟩
    exact Collision.above_of_many level many

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F : Set (Set E)} {e : E} {j : ℕ}

namespace Collision

omit [Fintype E] in
private theorem card (A : Set (Set E)) [Fintype A] : A.toFinset.card = A.ncard := by
  rw [Set.toFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem count (U : Space 𝕜 E) (F : Set (Set E)) (e : E) :
    {P ∈ F | e ∉ P}.ncard =
    (reduceAt U F e).ncard +
      ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) := by
  let A := {P ∈ F | e ∉ P}
  let f := hull (center U {e})
  have maps : ∀ P ∈ A.toFinset, f P ∈ (reduceAt U F e).toFinset :=
    fun P hp ↦ Set.mem_toFinset.mpr ⟨P,Set.mem_toFinset.mp hp,rfl⟩
  calc
    _ = ∑ _P ∈ A.toFinset, (1 : ℕ) := by
      rw [sum_const,smul_eq_mul,mul_one,card]
    _ = ∑ Q ∈ (reduceAt U F e).toFinset, (1 + ((overFlat U F e Q).ncard - 1)) := by
      rw [← sum_fiberwise_of_maps_to maps]
      refine sum_congr rfl fun Q hq ↦ ?_
      have eq : A.toFinset.filter (fun P ↦ f P = Q) = (overFlat U F e Q).toFinset := by
        ext P
        rw [mem_filter, Set.mem_toFinset, Set.mem_toFinset]
        exact and_assoc
      obtain ⟨P,⟨hp,out⟩,same⟩ := Set.mem_toFinset.mp hq
      have pos : 0 < (overFlat U F e Q).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨P,hp,out,same⟩
      rw [sum_const,smul_eq_mul,mul_one,eq,card]
      omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card]

theorem excess (level : Level U j F) (e : E) :
    ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) =
    ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1) := by
  have sum_eq (A : Set (Set E)) (sub : ∀ Q, 2 ≤ (overFlat U F e Q).ncard → Q ∈ A) :
      ∑ Q ∈ A.toFinset, ((overFlat U F e Q).ncard - 1) =
      ∑ Q, ((overFlat U F e Q).ncard - 1) := by
    refine sum_subset (subset_univ _) fun Q _ out ↦ ?_
    have := mt (sub Q) (mt Set.mem_toFinset.mpr out)
    omega
  refine (sum_eq _ ?_).trans (sum_eq _ (fun _ ↦ above_of_many level)).symm
  intro Q many
  obtain ⟨P,mem,out,same⟩ := (Set.ncard_pos (overFlat U F e Q).toFinite).mp (by omega)
  exact ⟨P,⟨mem,out⟩,same⟩

end Collision

theorem lossFormula : LossFormula 𝕜 := by
  intro E _ U j F e level _
  have split : {P ∈ F | e ∈ P}.ncard + {P ∈ F | e ∉ P}.ncard = F.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard F {P | e ∈ P}
  rw [Collision.count U, Collision.excess level] at split
  omega

end

section

namespace Loss

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D Q : Set E} {F : Set (Set E)} {j : ℕ}

theorem card {α : Type} (S : Set α) [Fintype S] : S.toFinset.card = S.ncard := by
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem incidences (D : Set E) (F : Set (Set E)) :
    ∑ e ∈ D.toFinset, {P ∈ F | e ∈ P}.ncard = ∑ P ∈ F.toFinset, (D ∩ P).ncard := by
  have count (e : E) : {P ∈ F | e ∈ P}.ncard =
      ∑ P ∈ F.toFinset, if e ∈ P then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card,sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

theorem fiber_bound [Fintype 𝕜] (level : Level U j F) (rep : Simplifies U D)
    (hq : Q ∈ above U j F) :
    (∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)) ≤ flatCost 𝕜 (j+1) := by
  have inside {e P} (hp : P ∈ overFlat U F e Q) : P ⊆ Q ∧ e ∈ Q := by
    rw [← hp.2.2,hull_center]
    exact ⟨Set.subset_union_left.trans (sub_hull U _),sub_hull U _ (.inr rfl)⟩
  have limit (e : E) : (overFlat U F e Q).ncard ≤ 2 ^ (Fintype.card 𝕜 ^ (j+1)) := by
    have sub : overFlat U F e Q ⊆ {P : Set E | Flat U P ∧ P ⊆ hull U Q} :=
      fun _ hp ↦ ⟨(level _ hp.1).1,(inside hp).1.trans (sub_hull U _)⟩
    have pts := pts_le_pow U Q
    rw [hq.2.1] at pts
    exact (Set.ncard_le_ncard sub).trans ((flats_le_pow U Q).trans
      (Nat.pow_le_pow_right (by decide) pts))
  have size := reps_bound rep hq.1
  rw [hq.2.1] at size
  calc
    _ ≤ ∑ _e ∈ (D ∩ Q).toFinset, 2 ^ (Fintype.card 𝕜 ^ (j+1)) := by
      rw [← sum_subset (s₁ := (D ∩ Q).toFinset) (s₂ := D.toFinset) ?sub ?away]
      · exact sum_le_sum fun e _ ↦ (Nat.sub_le _ _).trans (limit e)
      case sub => exact fun e he ↦ Set.mem_toFinset.mpr (Set.mem_toFinset.mp he).1
      case away =>
        intro e he off
        have empty : overFlat U F e Q = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hp ↦
            off (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp he,(inside hp).2⟩)
        simp [empty]
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,card,flatCost]
      exact Nat.mul_le_mul_right _ size

end Loss

theorem lossBounds_of_formula [Fintype 𝕜] (h : Collide 𝕜) (l : LossFormula 𝕜) : LossBounds 𝕜 := by
  intro E _ U j F D level rep
  let A := above U j F
  let c (Q : Set E) := ∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)
  have formula : totalLoss U F D =
      (∑ P ∈ F.toFinset, (D ∩ P).ncard) + ∑ Q ∈ A.toFinset, c Q := by
    rw [← Loss.incidences]
    unfold c
    rw [sum_comm (s := A.toFinset),← sum_add_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    have eq := l U j F e level (rep_live rep (Set.mem_toFinset.mp he))
    unfold A
    omega
  have lo (Q) (hq : Q ∈ A.toFinset) : 1 ≤ c Q := by
    obtain ⟨e,he,big⟩ := (h U j F D level rep Q).mp (Set.mem_toFinset.mp hq)
    exact (show 1 ≤ (overFlat U F e Q).ncard - 1 by omega).trans
      (single_le_sum (f := fun i ↦ (overFlat U F i Q).ncard - 1)
        (fun _ _ ↦ Nat.zero_le _) (Set.mem_toFinset.mpr he))
  rw [formula]
  constructor
  · refine le_trans ?_ (Nat.le_add_left _ _)
    simpa only [sum_const,smul_eq_mul,mul_one,Loss.card,A]
      using sum_le_sum lo
  refine Nat.add_le_add ?_ ?_
  · have up (P) (hP : P ∈ F.toFinset) : (D ∩ P).ncard ≤ Fintype.card 𝕜 ^ j := by
      obtain ⟨flat,rank⟩ := level _ (Set.mem_toFinset.mp hP)
      exact (reps_bound rep flat).trans_eq (by rw [rank])
    simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm]
      using sum_le_sum up
  have up (Q) (hq : Q ∈ A.toFinset) : c Q ≤ flatCost 𝕜 (j+1) :=
    Loss.fiber_bound level rep (Set.mem_toFinset.mp hq)
  simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm,A]
    using sum_le_sum up

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
