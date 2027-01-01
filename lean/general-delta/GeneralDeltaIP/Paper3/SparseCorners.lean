import GeneralDeltaIP.Paper3.SparseArrange
import GeneralDeltaIP.Paper3.SparseObstruction

/-!
# Discarding at most four shallow corner sites
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}

open Grid (Vertex)
open Interior (left right)
open Finset
open BoxGrid (Bridge Tied Distinct)
open Wall (Site Link lo hi kept)
open Tracks (col row Mark owner inside)
open Perimeter (spacing stripWidth usable ratio)
open Subdivision (source target Steps)


theorem corners {Y : Set (Vertex n)} (sep : separated L Y) (large : m ≤ L) :
    ∃ Z ⊆ Y, Y.ncard ≤ Z.ncard + 4 ∧ ∀ v ∈ Z, ready m v := by
  let Z := {v ∈ Y | ready m v}
  let tag (p : Vertex n) := (decide (p.1.val < m),decide (p.2.val < m))
  have inj : Set.InjOn tag (Y \ Z) := by
    rintro x ⟨hx,ox⟩ y ⟨hy,oy⟩ eq
    have a : ¬ready m x := fun h ↦ ox ⟨hx,h⟩
    have b : ¬ready m y := fun h ↦ oy ⟨hy,h⟩
    by_contra ne
    have gap := sep x hx y hy ne
    unfold ready at a b
    simp [tag] at eq
    omega
  have ub : (Y \ Z).ncard ≤ 4 :=
    (Set.ncard_le_ncard_of_injOn tag (Set.mapsTo_univ _ _) inj).trans (by simp)
  have sub : Z ⊆ Y := fun _ h ↦ h.1
  have eq := Set.ncard_sdiff_add_ncard Y Z
  rw [Set.union_eq_self_of_subset_right sub] at eq
  exact ⟨Z,sub,by omega,fun _ h ↦ h.2⟩

def threshold (k : ℕ) := ratio k (4*(3*k)+1)

variable [Fintype I] {A : I → Word K (Vertex n)} {S T : Set (Vertex n)} {C : Finset K}

set_option maxHeartbeats 700000 in
theorem twoSets (limit : Limit m c h k) (wide : room h t ≤ L)
    (size : L ≤ n) (big : 2 * (threshold k + 5) ≤ t)
    (even : Even A) (safe : Safe (system left right A) C m) (cost : C.card ≤ c)
    (dis : Disjoint S T) (sep : separated L (S ∪ T)) (inner : ∀ v ∈ S, deep L v)
    (hs : LinearIndependent K (restrictions A S)) (it : LinearIndependent K (restrictions A T))
    (num : Fintype.card I = threshold k + 5) : False := by
  obtain ⟨Y,sub,card,rightY⟩ := basis it
  have low := (scale_bounds h t).2.2.2.trans wide
  obtain ⟨Z,zy,remain,outer⟩ := corners (Y := Y)
    (fun u hu v hv ↦ sep u (.inr (sub hu)) v (.inr (sub hv))) low
  obtain ⟨f,inj,ind⟩ := basisColumns A Y (Subtype.val : Z → Vertex n) rightY card.symm
    Subtype.val_injective (by rwa [Subtype.range_coe])
  let B := A ∘ f
  let M : Matrix Z Z K := Matrix.of (restrictions B Z)
  have cols : LinearIndependent K M.col := ind
  have rows : LinearIndependent K M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
      ← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,finrank_span_eq_card cols]
  have leftS : LinearIndependent K (restrictions B S) := hs.comp f inj
  obtain ⟨X,xs,cx,leftX⟩ := basis leftS
  rw [Set.fintypeCard_eq_ncard] at cx
  have large : ratio k (4*(3*k)+1) < Z.ncard := by change threshold k < _; omega
  have zt := zy.trans sub
  have apart := dis.mono xs zt
  have subset := Set.union_subset_union xs zt
  have cap : (X ∪ Z).ncard ≤ t := by
    rw [Set.ncard_union_eq apart]
    have := Set.ncard_le_ncard zy
    omega
  obtain ⟨r,q,model,fixed,flex⟩ := flexible wide size cap
    (fun u hu v hv ↦ sep u (subset hu) v (subset hv))
    (fun v hv ↦ inner _ (xs hv)) outer apart cx large
  have safeB := safe.below (unsigned (rowMinor left right A f inj))
  have safe' := safeB.below (contract B left right _ _ _ model)
  have inj' : Set.InjOn q Z := fun _ _ _ hv eq ↦ fixed _ (.inr hv) _ eq
  have num' : Fintype.card Z = (q '' Z).ncard := by
    rw [inj'.ncard_image,Set.fintypeCard_eq_ncard]
  have dis' : Disjoint (q '' X) (q '' Z) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    exact Set.disjoint_left.mp apart hu ((fixed _ (.inl hu) _ e) ▸ hv)
  exact obstruct limit ((collectRows B q).2 (fun i ↦ even (f i))) safe' cost
    (transfer B q X (fun u hu ↦ fixed _ (.inl hu)) leftX)
    (transfer B q Z (fun u hu ↦ fixed _ (.inr hu)) rows) num' dis' flex

theorem separateGrid (limit : Limit m c h k) (wide : room h t ≤ L)
    (size : L ≤ n) (big : 2 * (threshold k + 5) ≤ t)
    (even : Even A) (safe : Safe (system left right A) C m) (cost : C.card ≤ c)
    (dis : Disjoint S T) (sep : separated L (S ∪ T)) (inner : ∀ v ∈ S, deep L v) :
    Separate (Matrix.of A) S T (threshold k + 4) := by
  apply separate
  intro D hs it
  by_contra! fail
  obtain ⟨J,sub,_,eq⟩ := Set.exists_subset_ncard_eq
    (show threshold k + 5 ≤ D.ncard by omega)
  let f := (Subtype.val : J → I)
  exact twoSets (A := A ∘ f) limit wide size big (fun i ↦ even (f i))
    (safe.below (unsigned (rowMinor _ _ _ f Subtype.val_injective))) cost
    dis sep inner (hs.mono sub) (it.mono sub) (by rwa [Set.fintypeCard_eq_ncard])

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
