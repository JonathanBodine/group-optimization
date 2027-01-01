import GeneralDeltaIP.Paper3.KpToggleLinks
import GeneralDeltaIP.Paper3.KpTogglePiece

/-!
# Splitting even territories into odd connected shores with exterior contact
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


variable {V : Type} [Fintype V] {G : Net V} {A B S R : Set V} {z : V} {w : V → ZMod 2}

def split (G : Net V) (w : V → ZMod 2) (R : Set V) : Prop :=
  ∃ A B, A ∪ B = R ∧ Disjoint A B ∧ Connected G A ∧ Connected G B ∧
    touch G A Rᶜ ∧ touch G B Rᶜ ∧ weight w A ≠ 0 ∧ weight w B ≠ 0

theorem split_of_even (even : weight w R = 0) (cover : A ∪ B = R) (d : Disjoint A B)
    (ca : Connected G A) (cb : Connected G B) (ta : touch G A Rᶜ) (tb : touch G B Rᶜ)
    (odd : weight w A ≠ 0) : split G w R := by
  refine ⟨A,B,cover,d,ca,cb,ta,tb,odd,?_⟩
  intro eq
  rw [← cover,weight_union _ d,eq,add_zero] at even
  exact odd even

theorem puncture_odd (even : weight w R = 0) (hz : z ∈ R) (mark : w z ≠ 0) :
    weight w (R \ {z}) ≠ 0 := by
  have cover : {z} ∪ (R \ {z}) = R := by grind
  have d : Disjoint ({z} : Set V) (R \ {z}) := Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
  intro eq
  have sum := weight_union w d
  rw [cover,even,weight_single,eq,add_zero] at sum
  exact mark sum.symm

theorem split_disconnected (cut : Connected G {z}ᶜ) (c : Connected G R) (outside : Rᶜ.Nonempty)
    (hz : z ∈ R) (even : weight w R = 0) (odd : weight w (R \ {z}) ≠ 0)
    (disc : ¬Connected G (R \ {z})) : split G w R := by
  obtain ⟨x,hx,o⟩ := odd_piece (G := G) odd
  have sub : piece G (R \ {z}) x ⊆ R := piece_sub.trans Set.sdiff_subset
  exact split_of_even even (Set.union_sdiff_cancel sub) Set.disjoint_sdiff_right
    (piece_conn hx) (rest_conn c hz) (piece_exposed cut hz outside hx)
    (rest_exposed cut hz outside hx disc) o

theorem split_exterior (cut : Connected G {z}ᶜ) (outside : Rᶜ.Nonempty)
    (hz : z ∈ R) (even : weight w R = 0) (mark : w z ≠ 0)
    (conn : Connected G (R \ {z})) (tz : touch G {z} Rᶜ) : split G w R := by
  have ne : (R \ {z}).Nonempty := by
    by_contra empty
    have odd := puncture_odd even hz mark
    rw [Set.not_nonempty_iff_eq_empty.mp empty] at odd
    simp [weight] at odd
  exact split_of_even even (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hz))
    Set.disjoint_sdiff_right (conn_single z) conn tz
    (exposed cut hz outside ne Set.Subset.rfl (fun _ _ _ h _ _ ↦ h))
    (by simpa only [weight_single] using mark)

theorem split_arms (hz : z ∈ R) (even : weight w R = 0)
    (a : Arm G R z A) (b : Arm G R z B) (d : Disjoint A B)
    (cover : A ∪ B = R \ {z}) (odd : weight w A ≠ 0) : split G w R := by
  have all : A ∪ (B ∪ {z}) = R := by rw [← Set.union_assoc,cover]; grind
  have apart : Disjoint A (B ∪ {z}) := d.sup_right
    (Set.disjoint_singleton_right.mpr fun h ↦ (a.1 h).2 rfl)
  exact split_of_even even all apart a.2.1
    (b.2.2.1.symm.join b.2.1 (conn_single z)) a.2.2.2
    (b.2.2.2.mono Set.subset_union_left Set.Subset.rfl) odd

omit [Fintype V] in
theorem grow_arm (a : Arm G R z A) (sub : A ⊆ B) (c : Connected G B) (le : B ⊆ R \ {z}) :
    Arm G R z B :=
  ⟨le,c,a.2.2.1.mono Set.Subset.rfl sub,a.2.2.2.mono sub Set.Subset.rfl⟩

omit [Fintype V] in
theorem arm_ne (a : Arm G R z A) : A.Nonempty := by
  obtain ⟨_,_,_,x,hx,_⟩ := a.2.2.1
  exact ⟨x,hx⟩

/-- If the deleted root leaves a connected set, grow two disjoint linkage
arms to a partition. One has odd weight and the root is given to the other.
If deletion disconnects the territory, one odd component already suffices. -/
theorem split_even (c : Connected G Set.univ) (cut : ∀ v, Connected G {v}ᶜ)
    (con : Connected G R) (outside : Rᶜ.Nonempty) (hz : z ∈ R) (mark : w z ≠ 0)
    (even : weight w R = 0) : split G w R := by
  have odd := puncture_odd even hz mark
  by_cases conn : Connected G (R \ {z})
  · by_cases tz : touch G {z} Rᶜ
    · exact split_exterior (cut z) outside hz even mark conn tz
    obtain ⟨U,T,au,at',d⟩ := arms c cut hz outside tz
    obtain ⟨X,Y,ux,ty,cx,cy,xy,cover⟩ :=
      extendPair conn (arm_ne au) (arm_ne at') au.1 at'.1 au.2.1 at'.2.1 d
    have ax := grow_arm au ux cx (Set.subset_union_left.trans cover.subset)
    have ay := grow_arm at' ty cy (Set.subset_union_right.trans cover.subset)
    by_cases nz : weight w X ≠ 0
    · exact split_arms hz even ax ay xy cover nz
    refine split_arms hz even ay ax xy.symm ((Set.union_comm _ _).trans cover) ?_
    intro eq
    rw [← cover,weight_union _ xy,not_ne_iff.mp nz,eq,add_zero] at odd
    exact odd rfl
  exact split_disconnected (cut z) con outside hz even odd conn

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
