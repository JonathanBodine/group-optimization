import GeneralDeltaIP.Paper3.SparseCover

/-!
# The deep-site correction and characteristic-zero column deletion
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


def SparseLimit (m c h k : ℕ) :=
  ∀ {E V I K : Type} [Field K] [Fintype V] [Fintype I] {C : Finset K}
    {a z : E → V} {A : I → Word K V} {S : Set V},
    Even A → Safe (system a z A) C m → C.card ≤ c → Switch.Mobile a z S h →
      SmallCorrection A S k

set_option maxHeartbeats 700000 in
theorem sparsify (bound : Limit m c h n) : SparseLimit m c h (3*n) := by
  intro E V I K _ _ _ C a z A S even safe size mob
  let M : Matrix I S K := Matrix.of (restrictions A S)
  have few (D : Set I) (X Y : Set S) (card : D.ncard = n+1) (apart : Disjoint X Y)
      (hx : (M.submatrix (Subtype.val : D → I) (Subtype.val : X → S)).rank = n+1)
      (hy : (M.submatrix (Subtype.val : D → I) (Subtype.val : Y → S)).rank = n+1) : False := by
    let B := A ∘ (Subtype.val : D → I)
    have inj (Z : Set S)
        (rank : (M.submatrix (Subtype.val : D → I) (Subtype.val : Z → S)).rank = n+1) :
        Injective (restrictions B (Subtype.val '' Z)) := by
      rw [← card,← Set.fintypeCard_eq_ncard, row_rank] at rank
      intro i j eq
      apply rank.injective
      funext l
      exact congrFun eq ⟨l.val.val,Set.mem_image_of_mem _ l.property⟩
    have rich : Rich B S :=
      ⟨Subtype.val '' X,Subtype.val '' Y,by rintro _ ⟨v,_,rfl⟩; exact v.property,
        by rintro _ ⟨v,_,rfl⟩; exact v.property,
        Set.disjoint_image_of_injective Subtype.val_injective apart,inj X hx,inj Y hy⟩
    have sm : Safe (system a z B) C m :=
      safe.below (unsigned (rowMinor a z A _ Subtype.val_injective))
    have := bound (A := B) (fun i : D ↦ even i.val) sm size mob rich
    rw [Set.fintypeCard_eq_ncard] at this
    omega
  obtain ⟨D,rank,light⟩ := prediction M (n+1) few
  refine ⟨Submodule.span K (Set.range D.row),?_,fun i ↦
    ⟨D.row i,Submodule.subset_span (Set.mem_range_self i),light i⟩⟩
  rwa [← Matrix.rank_eq_finrank_span_row]

variable [Fintype V] [Fintype I] {M : Matrix I V K} {S : Set V}

theorem repair (small : SmallCorrection M.row S k) : Repair M S k := by
  obtain ⟨U,rank,close⟩ := small
  choose f mem wt using close
  let D := Matrix.of fun i ↦ -(f i)
  refine ⟨D,(rank_bound (U := U) (fun i ↦ U.neg_mem (mem i))).trans rank,?_⟩
  intro i
  change (Function.support (restrictions M.row S i + -f i)).ncard ≤ 1
  rw [← sub_eq_add_neg]
  exact wt i

theorem clear [CharZero K] (even : Even M.row) (pal : Palette (system a z M.row) C)
    (mob : Switch.Mobile a z S h) (size : C.card+2 ≤ h)
    (small : SmallCorrection M.row S k) : Clear M S ((C.card+1)*k) := by
  obtain ⟨U,rank,close⟩ := small
  obtain ⟨D,bound,cover⟩ := cover U (C.card+1)
  let B := (Subtype.val : S → V) '' D
  refine ⟨B,by rintro _ ⟨v,_,rfl⟩; exact v.property,
    (Set.ncard_image_le (f := (Subtype.val : S → V)) (s := D)).trans (bound.trans (Nat.mul_le_mul_left _ rank)),?_⟩
  intro i
  obtain ⟨y,hy,light⟩ := close i
  let x := restrictions M.row S i
  have thin : wt x ≤ C.card := by
    rw [wt,← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ S)))]
    refine (Set.ncard_le_ncard ?_).trans (few even pal mob size i)
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v.property,hv⟩
  have small : wt y ≤ C.card+1 := by
    have := wt_sub x (x-y)
    rw [sub_sub_cancel] at this
    exact this.trans (Nat.add_le_add thin light)
  have hit := cover y hy small
  refine (Set.ncard_le_ncard ?_).trans
    ((Set.ncard_image_le (f := (Subtype.val : S → V)) (s := support (x-y))).trans light)
  rintro v ⟨⟨hv,off⟩,nz⟩
  let w : S := ⟨v,hv⟩
  have zero : y w = 0 := by_contra fun ne ↦ off ⟨w,hit ne,rfl⟩
  refine ⟨w,?_,rfl⟩
  change x w - y w ≠ 0
  rw [zero,sub_zero]
  exact nz

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
