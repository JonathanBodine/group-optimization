import GeneralDeltaIP.Paper3.SparseStrip

/-!
# Pinning a square reading matrix forces a light triangle for every pair
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Switch (PairIndex StripLabels foot tip fold)
open Subdivision (diff)

private theorem read_pairs {V J : Type} [Fintype V] (C : PairIndex J → Word K V) (x : Word K V) :
    readings (pairRows C) x =
      Sum.elim (readings C x) (fun j ↦ readings C x (j,true) - readings C x (j,false)) := by
  funext i
  rcases i with i | j
  · rfl
  exact sub_dotProduct (C (j,true)) (C (j,false)) x

/-- Pinning the last coordinates forces the auxiliary variables to be the
transformed row readings, leaving both the individual and paired outputs. -/
theorem stripMinor [Fintype V] (a z : E → V)
    (A C : PairIndex J → Word K V) (M : Word K (PairIndex J) →ₗ[K] Word K (PairIndex J))
    (inj : Injective M) (transform : ∀ x, (-M) (readings C x) = readings A x) :
    HasMinor (strip a z A M) (system a z (pairRows C)) := by
  let P : Set ((E ⊕ StripLabels J) ⊕ PairIndex J) := Set.range Sum.inr
  have off (i : E ⊕ StripLabels J) : Sum.inl i ∉ P := by
    rintro ⟨j,eq⟩
    exact Sum.inr_ne_inl eq
  have cancel (x : Word K V) (u : Word K (PairIndex J)) (j : PairIndex J) :
      readings A x j + M u j = 0 ↔ M (readings C x) j = M u j := by
    rw [← transform x,LinearMap.neg_apply,Pi.neg_apply,neg_add_eq_zero]
  refine (Grid.readMinor _ _).mpr ⟨P,Sum.inl,Sum.inl_injective,off,?_⟩
  ext y
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨⟨x,u⟩,rfl⟩,zero,rfl⟩
    have eq : readings C x = u := by
      apply inj
      exact funext fun j ↦ (cancel _ _ _).mp (zero _ (Set.mem_range_self j))
    subst u
    refine ⟨x,?_⟩
    exact congrArg (Sum.elim _) (read_pairs C x)
  rintro ⟨x,rfl⟩
  refine ⟨_,⟨(x,readings C x),rfl⟩,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact (cancel _ _ _).mpr rfl
  exact congrArg (Sum.elim _) (read_pairs C x).symm


private theorem evenPairs [Fintype V] {C : PairIndex J → Word K V}
    (even : Even C) : Even (pairRows C) := by
  rintro (i | j)
  · exact even i
  change ∑ v, (C (j,true) v - C (j,false) v) = 0
  rw [Finset.sum_sub_distrib,even,even,sub_self]

theorem stripLimit [Fintype V] [Fintype J] (sparse : SparseLimit m c h k)
    (a z : E → V) (A : PairIndex J → Word K V) (S : Set V)
    (M : Word K (PairIndex J) →ₗ[K] Word K (PairIndex J))
    (bij : Bijective M) (even : Even A) (ind : LinearIndependent K (restrictions A S))
    (mob : Switch.Mobile a z S h) (safe : Safe (strip a z A M) C m) (cost : C.card ≤ c) :
    Fintype.card J ≤ 4*k := by
  have neg : Bijective (-M) := by
    constructor
    · exact fun _ _ e ↦ bij.1 (neg_injective e)
    intro y
    obtain ⟨x,hx⟩ := bij.2 (-y)
    exact ⟨x,by simp [hx]⟩
  obtain ⟨B,ev,indB,transform⟩ := exchangeRows A S (-M) neg even ind
  have minor := stripMinor a z A B M bij.1 transform
  obtain ⟨U,rank,close⟩ := sparse (evenPairs ev) (safe.below (unsigned minor)) cost mob
  obtain ⟨W,dim,hit⟩ := reduce U
  refine (transversal W (restrictions B S) indB ?_).trans
    (dim.trans (Nat.mul_le_mul_left _ rank))
  intro j
  exact hit _ _ (close (.inl (j,true))) (close (.inl (j,false))) (close (.inr j))

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
