import GeneralDeltaIP.Paper3.StrandsHull
import GeneralDeltaIP.Paper3.StrandsClass

/-!
# Simplification and the exponential bound for points under a line exclusion
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type} [Fintype E] {U : Rank E}
    {S T X Y Z C D F A B P Q H J : Set E} {x y e : E} {t q : ℕ}


structure Simplifies (U : Rank E) (D : Set E) : Prop where
  live : ∀ i ∈ D, i ∉ hull U ∅
  distinct : ∀ i ∈ D, ∀ j ∈ D, hull U {i} = hull U {j} → i = j
  cover : ∀ x, x ∈ hull U ∅ ∨ ∃ e ∈ D, hull U {x} = hull U {e}

theorem simplifies (U : Rank E) : ∃ D, Simplifies U D := by
  obtain ⟨r,read,_⟩ := point_reps U Set.univ
  refine ⟨Set.range r,?_,?_,?_⟩
  · rintro _ ⟨P,rfl⟩
    apply rank_one_iff.mp
    rw [← rank_hull U {r P},(read P).2,P.property.2.1]
  · rintro _ ⟨P,rfl⟩ _ ⟨Q,rfl⟩ eq
    rw [(read P).2,(read Q).2] at eq
    exact congrArg r (Subtype.ext eq)
  intro i
  by_cases loop : i ∈ hull U ∅
  · exact .inl loop
  let P : Points U Set.univ := ⟨hull U {i},singleton_point (sub_hull U _ (Set.mem_univ i)) loop⟩
  exact .inr ⟨r P,Set.mem_range_self _,(read P).2.symm⟩

theorem Simplifies.simple (rep : Simplifies U D) : Simple U.rk D := by
  refine ⟨fun i hi ↦ rank_one_iff.mpr (rep.live i hi),?_⟩
  intro i hi j hj ne
  have rj := rank_one_iff.mpr (rep.live _ hj)
  have lo := U.mono (Set.subset_insert i {j})
  have hi' := U.pair i j
  have no : rk U {i,j} ≠ rk U {j} := by
    intro eq
    have pt := singleton_point (sub_hull U {j} rfl) (rep.live _ hj)
    exact ne (rep.distinct _ hi _ hj (point_eq_hull pt eq (rep.live _ hi)))
  omega

theorem Simple.all (h : Simple U.rk Set.univ) : Simplifies U Set.univ := by
  refine ⟨fun i hi ↦ rank_one_iff.mp (h.1 i hi),?_,fun i ↦ .inr ⟨i,Set.mem_univ _,rfl⟩⟩
  intro i hi j hj eq
  by_contra ne
  have hi' : rk U {i,j} = rk U {j} := eq.subset (sub_hull U {i} rfl)
  rw [h.2 i hi j hj ne,h.1 j hj] at hi'
  contradiction

theorem Simple.sub (h : Simple U.rk D) (sub : X ⊆ D) : Simple U.rk X :=
  ⟨fun i hi ↦ h.1 i (sub hi),fun i hi j hj ↦ h.2 i (sub hi) j (sub hj)⟩

theorem rep_live (rep : Simplifies U D) (hi : e ∈ D) : e ∉ hull U ∅ := rep.live e hi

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
    · exact (live dead).elim
    have read := same.symm.trans eq
    have mem := read.subset (sub_hull U {e} rfl)
    have inside : e ∈ F := (show hull U F = F from flat).subset (hp.2.2 mem)
    exact ⟨⟨e,he,inside⟩,Subtype.ext read⟩
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

theorem size_cover (B : Set (Set E)) (X : Set E) (k : ℕ)
    (bound : ∀ P ∈ B, (X ∩ P).ncard ≤ k) :
    (X ∩ ⋃₀ B).ncard ≤ B.ncard * k := by
  induction B, Set.toFinite B using Set.Finite.induction_on with
  | empty => simp
  | @insert P B off _ ih =>
    rw [Set.sUnion_insert,Set.inter_union_distrib_left,Set.ncard_insert_of_notMem off,
      Nat.succ_mul,Nat.add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound P (Set.mem_insert _ _))
      (ih (fun A ha ↦ bound A (Set.mem_insert_of_mem _ ha))))

theorem pts_le_pow (U : Rank E) (F : Set E) (h : Avoids t q U.rk) :
    pts U F ≤ (q+2) ^ rk U F := by
  generalize hr : rk U F = n
  induction n generalizing U F with
  | zero =>
    have emp : Points U F = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun P hp ↦ ?_
      have le := U.mono hp.2.2
      rw [hp.2.1,rank_hull,hr] at le
      contradiction
    simp [pts,emp]
  | succ n ih =>
    obtain ⟨D,rep⟩ := simplifies U
    let X := D ∩ hull U F
    have simple : Simple U.rk X := rep.simple.sub Set.inter_subset_left
    have card : X.ncard = pts U F := by
      have := reps_in_flat rep (flat_hull U F)
      simpa only [pts,Points,show hull U (hull U F) = hull U F from flat_hull U F] using this
    obtain ⟨e,he⟩ := (Set.ncard_pos X.toFinite).mp
      (by have := rank_le_pts U F; omega)
    let V := center U {e}
    let B := Points V (hull U F)
    have count : B.ncard ≤ (q+2)^n := by
      apply ih V (hull U F) (h.pin _)
      have g := center_inside U (Set.singleton_subset_iff.mpr he.2)
      rw [simple.1 _ he,rank_hull,hr] at g
      exact Nat.add_right_cancel g
    have cover : X \ {e} ⊆ X ∩ ⋃₀ B := by
      rintro j ⟨hj,off⟩
      have live : V.rk {j} = 1 := by
        have g := pin_rank U {e} {j}
        rw [Set.singleton_union,simple.2 j hj e he off,simple.1 _ he] at g
        exact Nat.add_right_cancel g
      exact ⟨hj,_,singleton_point (sub_hull V _ hj.2) (rank_one_iff.mp live),
        sub_hull V {j} rfl⟩
    have bound (P) (hp : P ∈ B) : (X ∩ P).ncard ≤ q+1 := by
      refine h.now.1 _ (simple.sub Set.inter_subset_left) ?_
      have eq := pin_rank U {e} P
      rw [show rk (center U {e}) P = 1 from hp.2.1,simple.1 e he] at eq
      exact (U.mono (Set.inter_subset_right.trans Set.subset_union_left)).trans_eq eq.symm
    have le := (Set.ncard_le_ncard cover).trans ((size_cover B X _ bound).trans
      (Nat.mul_le_mul_right _ count))
    have size := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he)
    rw [Set.ncard_singleton] at size
    have pos := Nat.pow_pos (n := n) (show 0 < q+2 by omega)
    rw [pow_succ,Nat.mul_succ _ (q+1)]
    omega

theorem reps_bound (h : Avoids t q U.rk) (rep : Simplifies U D) (flat : Flat U F) :
    (D ∩ F).ncard ≤ (q+2) ^ rk U F :=
  (reps_in_flat rep flat).trans_le (pts_le_pow U F h)

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
