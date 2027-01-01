import GeneralDeltaIP.AstraPacking.Books
import GeneralDeltaChallenges.BalancedMatchings
import GeneralDeltaIP.GraphPorts.Network
import GeneralDeltaIP.PortTree.Slots
import GeneralDeltaIP.LaneRealization.Low

/-! # Lane representation of a graphic book

Adapt Packing.Lanes to one-sided pages. Only the shared lane
is added within the local page. All other arcs remain separate.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

open Packing Finset Assembly StarRefinement GraphPorts
open scoped Classical

abbrev Channel (I : Type) (k : ℕ) := I × Option (Fin (k+1)) × Fin 3

structure Network {I G : Type} [AddCommGroup G] {a : ℕ}
    (P : Book I a G) (k : ℕ) (A : Type) where
  slot : A → I
  lane : A → Option (Fin (k+1))
  src : A → Fin 3
  dst : A → Fin 3
  tag : A → G
  allow : ∀ e, (P.entry (slot e)).allow (root (src e) (dst e)) (tag e)
  low : ∀ e, lane e = none ↔ root (src e) (dst e) ∉ (P.entry (slot e)).high

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Book I a G} (N : Network P k A)

def channels (D : Graph v a) : Channels (Channel I k) (Option (Fin v)) A where
  first e := (N.slot e, N.lane e, N.src e)
  last e := (N.slot e, N.lane e, N.dst e)
  vertex c := endpoint D (P.slot c.1) c.2.2

def transfers (S : Finset A) (i : I) : Transfer :=
  ∑ e ∈ S.filter (fun e ↦ N.slot e = i), root (N.src e) (N.dst e)

def totals (S : Finset A) (i : I) : G :=
  ∑ e ∈ S.filter (fun e ↦ N.slot e = i), N.tag e

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

open Packing Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Packing Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Book I a G} {D : Graph v a} {N : Network P k A}

theorem as_root {T : Page G} {t : Transfer} {b : G} (ok : T.allow t b) :
    ∃ j l, t = root j l := by
  by_cases h : t = 0
  · exact ⟨0, 0, by funext j; simp [h, root]⟩
  obtain ⟨j,l,_,e⟩ := tiny_root (T.small _ _ ok) (T.balanced _ _ ok) h
  exact ⟨j,l,e⟩

def Represents (N : Network P k A) (z : Fin a → ℤ) (τ : I → G) : Prop :=
  ∀ j : Fin (k+1), ∃ f : I → A, ∀ i, N.slot (f i) = i ∧
    root (N.src (f i)) (N.dst (f i)) = P.read z i ∧ N.tag (f i) = τ i ∧
      (N.lane (f i) = none ∨ N.lane (f i) = some j)

theorem present {H : Type} (k : ℕ) (z : H → Fin a → ℤ) (τ : H → I → G)
    (ok : ∀ h i, (P.entry i).allow (P.read (z h) i) (τ h i)) :
    ∃ N : Network P k (H × I × Fin (k+1)), ∀ h, Represents N (z h) (τ h) := by
  choose s d eq using fun h i ↦ as_root (ok h i)
  let N : Network P k (H × I × Fin (k+1)) := {
    slot := fun e ↦ e.2.1
    lane := fun e ↦ if P.read (z e.1) e.2.1 ∈ (P.entry e.2.1).high then some e.2.2 else none
    src := fun e ↦ s e.1 e.2.1
    dst := fun e ↦ d e.1 e.2.1
    tag := fun e ↦ τ e.1 e.2.1
    allow := fun e ↦ by rw [← eq]; exact ok _ _
    low := fun e ↦ by rw [← eq]; split <;> rename_i h <;> simp [h]
  }
  refine ⟨N, fun h j ↦ ⟨fun i ↦ (h,i,j), fun i ↦ ⟨rfl, (eq h i).symm, rfl, ?_⟩⟩⟩
  simp only [N]
  split <;> simp

theorem free_lane (X : Finset (Channel I k)) (small : X.card ≤ k) :
    ∃ j : Fin (k+1), ∀ c ∈ X, c.2.1 ≠ some j := by
  by_contra! cover
  have sub : (univ.image (some : Fin (k+1) → Option _)) ⊆ X.image (fun c ↦ c.2.1) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, eq⟩ := cover j
    exact mem_image.mpr ⟨c,hc,eq⟩
  have h := (card_le_card sub).trans (card_image_le.trans small)
  rw [card_image_of_injective _ (fun _ _ e ↦ Option.some.inj e), card_univ, Fintype.card_fin] at h
  omega

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

open Packing Finset Assembly GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k : ℕ} {P : Book I a G}

private theorem fits (N : Network P k A) (S : Finset A) (i : I) :
    P.Fits i (transfers N S i) := by
  unfold transfers
  generalize he : S.filter (fun e ↦ N.slot e = i) = U
  have same : ∀ e ∈ U, N.slot e = i := by
    rw [← he]
    exact fun e h ↦ (mem_filter.mp h).2
  clear he
  induction U using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0, Hub.slot_zero _⟩
  | @insert e U ne ih =>
    obtain ⟨x, hx⟩ := ih (fun f hf ↦ same f (mem_insert_of_mem hf))
    have fit := P.fits _ _ _ (N.allow e)
    rw [same e (mem_insert_self ..)] at fit
    obtain ⟨y, hy⟩ := fit
    refine ⟨y + x, ?_⟩
    rw [sum_insert ne, ← hy, ← hx, Slots.read, Hub.slot_add]
    rfl

theorem realize_readings (N : Network P k A) (S : Finset A) :
    ∃ z, P.read z = transfers N S := by
  choose owner belongs using P.cover
  choose w hw using fits N S
  let z := fun l ↦ w (owner l) l
  have eq (i l) (hl : l ∈ (P.slot i).uses) : z l = w i l := by
    have he : owner l = i := by
      by_contra hn
      exact Set.disjoint_left.mp (P.apart _ _ hn) (belongs l) hl
    simp [z, he]
  refine ⟨z, funext fun i ↦ ?_⟩
  rw [← hw i]
  unfold Slots.read
  cases hs : P.slot i with
  | empty => rfl
  | single l => simp [Slot.trace, eq i l (by simp [hs, Slot.uses])]
  | triple f =>
    have he (p) := eq i (f p) (by rw [hs]; exact Set.mem_range_self p)
    simp [Slot.trace, he]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

open Packing Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] [Fintype I] {a k v : ℕ}
    {P : Book I a G} (N : Network P k A) {D : Graph v a}

/-- The incidence identity uses only the geometry of the slots.
Apply it to ports on these slots allowing just the zero transfer. -/
private theorem balance (hs : P.Shape (.graphic v D)) (z : Fin a → ℤ) :
    Kernel (.graphic v D) z ↔ ∀ φ, net (fun i ↦ endpoint D (P.slot i)) (P.read z) φ = 0 := by
  let Q : Ports I a 1 := ⟨P.slot, fun _ _ ↦ 0, fun _ t ↦ t = 0⟩
  have impossible (x) (hx : Q.Feasible (.graphic v D) x) : False := by
    obtain ⟨i, ne⟩ := hx.2.2
    exact ne (hx.2.1 i)
  have valid : Q.Valid (.graphic v D) 0 (fun _ ↦ False) := by
    refine ⟨hs, P.distinct, P.apart, P.cover, fun _ ↦ rfl, ?_, ?_,
      fun _ h ↦ h.elim, fun x hx ↦ (impossible x hx).elim, ?_⟩
    · intro _ s t h g
      exact (congrArg₂ (· + ·) (show s = 0 from h) (show t = 0 from g)).trans (add_zero _)
    · intro i t h
      exact ⟨0, (Hub.slot_zero (P.slot i)).trans (show t = 0 from h).symm⟩
    intro m x hx _
    by_contra! h
    exact impossible _ (hx ⟨0, h⟩)
  exact GraphPorts.balance valid z

private theorem net_transfers (S : Finset A) (φ : Option (Fin v) → ℤ) :
    net (fun i ↦ endpoint D (P.slot i)) (transfers N S) φ =
      (∑ e ∈ S, φ ((channels N D).vertex ((channels N D).first e))) -
        ∑ e ∈ S, φ ((channels N D).vertex ((channels N D).last e)) := by
  have eq : transfers N S = ∑ e ∈ S, single (N.slot e) (root (N.src e) (N.dst e)) := by
    funext i
    simp [transfers, sum_filter, Finset.sum_apply, single]
  rw [eq, net_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ ↦ net_single _ _ _ _

theorem kernel_iff (hs : P.Shape (.graphic v D)) (S : Finset A) :
    (∀ φ : Option (Fin v) → ℤ,
      (∑ e ∈ S, φ ((channels N D).vertex ((channels N D).first e))) =
        ∑ e ∈ S, φ ((channels N D).vertex ((channels N D).last e))) ↔
    ∃ z, Kernel (.graphic v D) z ∧ P.read z = transfers N S := by
  constructor
  · intro h
    obtain ⟨z, eq⟩ := realize_readings N S
    refine ⟨z, (balance hs z).mpr (fun φ ↦ ?_), eq⟩
    rw [eq, net_transfers, sub_eq_zero]
    exact h φ
  rintro ⟨z, ker, eq⟩ φ
  have test := (balance hs z).mp ker φ
  rwa [eq, net_transfers, sub_eq_zero] at test

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic.Realization

open Packing Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Book I a G} {D : Graph v a} {N : Network P k A} {S : Finset A}

theorem allow_sum {T : Page G} {src dst : A → Fin 3} {tag : A → G}
    (left : Set.InjOn src S) (right : Set.InjOn dst S)
    (allow : ∀ e ∈ S, T.allow (root (src e) (dst e)) (tag e)) :
    T.allow (∑ e ∈ S, root (src e) (dst e)) (∑ e ∈ S, tag e) := by
  induction S using Finset.induction_on with
  | empty => simpa using T.zero
  | @insert e S he ih =>
    have sub : S ⊆ insert e S := subset_insert _ _
    have rest := ih (left.mono sub) (right.mono sub) (fun d hd ↦ allow d (sub hd))
    have tiny := Lanes.Realization.tiny_sum left right
    rw [sum_insert he] at tiny
    rw [sum_insert he, sum_insert he]
    exact T.add _ _ _ _ (allow e (mem_insert_self _ _)) rest tiny

theorem per_lane (h : (channels N D).Valid S) (i : I) (l : Option (Fin (k+1))) (L : Finset A)
    (rows : ∀ e ∈ L, e ∈ S ∧ N.slot e = i ∧ N.lane e = l) :
    (P.entry i).allow (∑ e ∈ L, root (N.src e) (N.dst e)) (∑ e ∈ L, N.tag e) := by
  apply allow_sum
  · intro e he d hd eq
    obtain ⟨se, ie, le⟩ := rows e he
    obtain ⟨sd, id, ld⟩ := rows d hd
    exact h.1 se sd (by simp [channels, ie, le, id, ld, eq])
  · intro e he d hd eq
    obtain ⟨se, ie, le⟩ := rows e he
    obtain ⟨sd, id, ld⟩ := rows d hd
    exact h.2.1 se sd (by simp [channels, ie, le, id, ld, eq])
  intro e he
  rw [← (rows e he).2.1]
  exact N.allow e

theorem requests [Fintype A] (h : (channels N D).Valid S) (i : I) :
    (P.entry i).Request (3*(k+2)) (transfers N S i) (totals N S i) := by
  let R := S.filter fun e ↦ N.slot e = i
  let L := R.filter fun e ↦ N.lane e = none
  let U := R.filter fun e ↦ ¬N.lane e = none
  have rows (e) (he : e ∈ R) : e ∈ S ∧ N.slot e = i := mem_filter.mp he
  have low := per_lane h i none L (fun e he ↦ by
    obtain ⟨hr,eq⟩ := mem_filter.mp he
    exact ⟨(rows e hr).1,(rows e hr).2,eq⟩)
  refine ⟨_,_,low,A,inferInstance,U,fun e ↦ root (N.src e) (N.dst e),N.tag,?_,?_,?_,?_,?_⟩
  · let f (e) := (N.src e, N.lane e)
    have inj : Set.InjOn f U := by
      intro e he d hd eq
      obtain ⟨se,ie⟩ := rows e (mem_filter.mp he).1
      obtain ⟨sd,id⟩ := rows d (mem_filter.mp hd).1
      obtain ⟨s,l⟩ := Prod.mk.inj eq
      exact h.1 se sd (by simp [channels,ie,id,s,l])
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp)
  · intro e he
    rw [← (rows e (mem_filter.mp he).1).2]
    exact N.allow e
  · intro e he
    rw [← (rows e (mem_filter.mp he).1).2]
    exact by_contra fun no ↦ (mem_filter.mp he).2 ((N.low e).mpr no)
  · exact (sum_filter_add_sum_filter_not R (fun e ↦ N.lane e = none)
      (fun e ↦ root (N.src e) (N.dst e))).symm
  · exact (sum_filter_add_sum_filter_not R (fun e ↦ N.lane e = none) N.tag).symm

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Graphic.Realization
