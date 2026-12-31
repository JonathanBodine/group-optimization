import GeneralDeltaChallenges.MaximalUp
import GeneralDeltaIP.CubeDegree.Results
import GeneralDeltaIP.CubeReturn.Results
import GeneralDeltaIP.RowProfiles.Results
import Mathlib.Tactic.Linarith

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {L R : Finset (Finset V)} {B P : Finset V}
  {F : Finset V → ℚ} {M : ℚ}

/-- A minimal cover of the omitted vertices chooses one representative
of each maximal omitted profile. -/
private structure Frontier (R : Finset (Finset V)) (B P : Finset V) : Prop where
  omitted : P ⊆ sky R \ B
  cover : ∀ x ∈ sky R \ B, ∃ p ∈ P, higher R x p
  unique : ∀ p ∈ P, ∀ q ∈ P, higher R p q → p = q

private theorem frontier (R : Finset (Finset V)) (B : Finset V) :
    ∃ P, Frontier R B P := by
  let T := sky R \ B
  let covers (P : Finset V) := ∀ x ∈ T, ∃ p ∈ P, higher R x p
  let C := T.powerset.filter covers
  have self : T ∈ C := mem_filter.mpr
    ⟨mem_powerset_self _, fun x hx ↦ ⟨x, hx, higher.refl R x⟩⟩
  obtain ⟨P, hp, least⟩ := C.exists_min_image card ⟨T, self⟩
  obtain ⟨sub, cover⟩ := mem_filter.mp hp
  refine ⟨P, mem_powerset.mp sub, cover, ?_⟩
  intro p hp q hq le
  by_contra ne
  apply (card_erase_lt_of_mem hp).not_ge (least (P.erase p) ?_)
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)), ?_⟩
  intro x hx
  obtain ⟨y, hy, xy⟩ := cover x hx
  by_cases eq : y = p
  · subst y
    exact ⟨q, mem_erase.mpr ⟨Ne.symm ne, hq⟩, xy.trans le⟩
  exact ⟨y, mem_erase.mpr ⟨eq, hy⟩, xy⟩

private def enlarge (R : Finset (Finset V)) (B P S : Finset V) :=
  B ∪ (sky R).filter fun x ↦ ∃ p ∈ P, p ∈ S ∧ higher R p x

private theorem enlarged_up (up : Up R B) (P S : Finset V) : Up R (enlarge R B P S) := by
  apply up.union
  refine ⟨filter_subset _ _, ?_⟩
  intro x hx y xy
  obtain ⟨mem, p, hp, ps, px⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(up_sky R).2 x mem y xy, p, hp, ps, px.trans xy⟩

/-- Each vertex outside the upset can be added by at most one switch. -/
private theorem unary (h : Frontier R B P) : UnaryMap (enlarge R B P) := by
  intro x
  by_cases hx : x ∈ B
  · exact ⟨∅, by simp, fun X Y _ ↦ by simp [enlarge, hx]⟩
  by_cases mem : x ∈ sky R
  · obtain ⟨q, hq, xq⟩ := h.cover x (mem_sdiff.mpr ⟨mem, hx⟩)
    have test (S : Finset V) :
        x ∈ enlarge R B P S ↔ q ∈ S ∧ higher R q x := by
      constructor
      · intro xs
        obtain ⟨_, p, hp, ps, px⟩ := mem_filter.mp ((mem_union.mp xs).resolve_left hx)
        have eq := h.unique p hp q hq (px.trans xq)
        exact eq ▸ (show p ∈ S ∧ higher R p x from ⟨ps, px⟩)
      exact fun H ↦ mem_union.mpr (.inr (mem_filter.mpr ⟨mem, q, hq, H⟩))
    refine ⟨{q}, by simp, fun X Y agree ↦ ?_⟩
    rw [test, test, agree q (mem_singleton_self _)]
  exact ⟨∅, by simp, fun X Y _ ↦ by simp [enlarge, mem]⟩

private def retained (R : Finset (Finset V)) (P : Finset V) :=
  (sky R).filter fun x ↦ ∀ p ∈ P, ¬ higher R x p

private theorem retained_eq (up : Up R B) (h : Frontier R B P) : retained R P = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨mem, avoid⟩ := mem_filter.mp hx
    by_contra miss
    obtain ⟨p, hp, xp⟩ := h.cover x (mem_sdiff.mpr ⟨mem, miss⟩)
    exact avoid p hp xp
  intro hx
  exact mem_filter.mpr ⟨up.1 hx, fun p hp xp ↦
    (mem_sdiff.mp (h.omitted hp)).2 (up.2 x hx p xp)⟩

private theorem price (h : Reward L F) (cap : ∀ X ∈ L, F X ≤ M) (P : Finset V) :
    retained (rows L F) P ∈ L ∧ -(P.card : ℚ) * M ≤ F (retained (rows L F) P) := by
  induction P using Finset.induction_on with
  | empty => simpa [retained] using h.sky.2
  | @insert p P fresh ih =>
    have eq : retained (rows L F) (insert p P) =
        retained (rows L F) P ∩ outside (rows L F) p := by
      ext x
      simp [retained, and_left_comm, and_comm]
    rw [eq, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
    obtain ⟨mem, nonneg⟩ := (h.outside p).2
    refine ⟨h.inter ih.1 mem, ?_⟩
    linarith only [h.sup ih.1 mem, ih.2, nonneg, cap _ (h.union ih.1 mem)]

theorem maximalUp : MaximalUp := by
  intro K _ _ d
  obtain ⟨n, repeatAt⟩ := repeatCube K d
  refine ⟨n, ?_⟩
  intro V _ _ L F M f h nonneg cap deg
  let R := rows L F
  let C := L.filter fun B ↦ Up R B ∧ f B = f ∅
  have empty : ∅ ∈ C := mem_filter.mpr ⟨h.empty, by simp [Up], rfl⟩
  obtain ⟨B, hb, maximal⟩ := C.exists_max_image card ⟨∅, empty⟩
  obtain ⟨_, up, value⟩ := mem_filter.mp hb
  obtain ⟨P, hp⟩ := frontier R B
  have small : P.card ≤ n := by
    by_contra! big
    obtain ⟨S, sub, ne, same⟩ := repeatAt P big.le _ (substitution deg (unary hp))
    have eq : enlarge R B P ∅ = B := by simp [enlarge]
    have raised := enlarged_up up P S
    have good : enlarge R B P S ∈ C :=
      mem_filter.mpr ⟨h.up_mem raised, raised, same.trans ((congrArg f eq).trans value)⟩
    have back : B = enlarge R B P S := eq_of_subset_of_card_le subset_union_left (maximal _ good)
    obtain ⟨x, hx⟩ := ne
    obtain ⟨mem, miss⟩ := mem_sdiff.mp (hp.omitted (sub hx))
    apply miss
    rw [back]
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem, x, sub hx, hx, higher.refl _ _⟩))
  refine ⟨B, P, up, value, ?_, small, ?_⟩
  · have bd := (price h cap P).2
    rw [retained_eq up hp] at bd
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr small)) nonneg).trans bd
  intro X hx dis x mem
  by_contra miss
  obtain ⟨p, hP, xp⟩ := hp.cover x (mem_sdiff.mpr ⟨mem_sky.mpr ⟨X, hx, mem⟩, miss⟩)
  exact disjoint_left.mp dis (xp X hx mem) hP

end GroupOptimization.GeneralDeltaIP.PolyHit
