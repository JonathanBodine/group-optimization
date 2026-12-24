import TrimodularIP.Caps.Leaves
import TrimodularIP.Linkage.Large

/-! # Deletion tests and the support line of Claim 7.E -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {l : ι} {a b e : T} {r s : κ} {c : Form n}


def tested (T : Finset ι) : Finset (Option T) := univ.erase none

omit [Fintype ι] in
@[simp] theorem tested_mem (a : T) : some a ∈ tested T := by simp [tested]

omit [Fintype ι] in
theorem tested_card (T : Finset ι) : (tested T).card = T.card := by
  simp [tested,card_erase_of_mem]

omit [Fintype ι] in
theorem tripleIndices (ht : T.card = 3) :
    ∃ a b e : T, a ≠ b ∧ a ≠ e ∧ b ≠ e := by
  obtain ⟨a,b,e,hab,hae,hbe,_⟩ := card_eq_three.mp
    (show (univ : Finset T).card = 3 by simpa)
  exact ⟨a,b,e,hab,hae,hbe⟩

omit [Fintype ι] in
theorem trio (ht : T.card = 3) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    ({a.val,b.val,e.val} : Finset ι) = T :=
  eq_of_subset_of_card_le
    (insert_subset a.property (insert_subset b.property (singleton_subset_iff.mpr e.property)))
    (by simp [ht,Subtype.val_injective.ne hab,Subtype.val_injective.ne hae,Subtype.val_injective.ne hbe])

/-- Actual lift values, in addition to universal incidence. -/
structure PrivateAt (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I T : Finset ι) (l : ι) (u : Option T → Fin n → ℝ) : Prop where
  family : LiftFamily D I (leafIndex T l) u
  spoke : ∀ a : T, ∃ r, Spoke D F I T l a.val r ∧
    ∀ b : T, b ≠ a → centered F r (u (some b)) = -1/3

theorem Leaves.selection (L : Leaves D F I T l) (h : LocalData D F γ I) (hx : Excludes D F γ) :
    ∃ c u, Generic D c ∧ Selected D I (leafIndex T l) u c ∧ PrivateAt D F I T l u := by
  have hi : ∀ i, leafIndex T l i ∈ I := by
    rintro (_|i)
    · exact L.center
    exact L.inside i.property
  obtain ⟨c,u,hs⟩ := simultaneous h hx L.intersecting hi L.distinct
  refine ⟨c,u,hs.1,hs.2.1,hs.2.1.1,fun a ↦ ?_⟩
  obtain ⟨r,hw⟩ := L.spokes a.val a.property
  have hr : r ∈ leafRows D F I T l := mem_filter.mpr ⟨mem_univ _,_,a.property,hw⟩
  exact ⟨r,hw,fun b hba ↦ missedAtMinimum h (hs.2.1.1.lifts (some b))
    (hs.2.2 _ hr _) (hw.privateLeaf _ b.property (Subtype.val_injective.ne hba))⟩

namespace PrivateAt

omit [Fintype κ] in
theorem traces (U : PrivateAt D F I T l u) (hab : a ≠ b) (hae : a ≠ e) :
    ∃ r, PrivateTrace F u (some a) (some b) (some e) none r := by
  obtain ⟨r,hw,hm⟩ := U.spoke a
  exact ⟨r,universalLift hw.leaf (U.family.lifts (some a)),hm b hab.symm,hm e hae.symm,
    universalLift hw.center (U.family.lifts none)⟩

theorem tests (U : PrivateAt D F I T l u) (h : LocalData D F γ I) (hx : Excludes D F γ)
    (ht : T.card = 3) (hg : Generic D c) (hs : Selected D I (leafIndex T l) u c) :
    Tests D I c (leafIndex T l) u (tested T) := by
  refine ⟨U.family,hg,?_⟩
  rintro (_|a) ha
  · simp [tested] at ha
  have tf : TripleFree D I (T.erase a.val) := by
    intro J hj hm
    have he := card_le_card hj
    rw [hm.1,card_erase_of_mem a.property,ht] at he
    omega
  have he := spokeTripleFree (l := l) h hx tf (by
    intro i hi
    obtain ⟨r,w,_⟩ := U.spoke ⟨i,(mem_erase.mp hi).2⟩
    exact ⟨r,w.free,w.center,w.leaf,fun j hj ↦ w.privateLeaf j (mem_erase.mp hj).2⟩)
  apply hs.optimal h
  apply TripleFree.noMulti _ h hx
  apply he.mono
  intro i hi
  obtain ⟨_|b,hb,rfl⟩ := mem_image.mp hi
  · exact mem_insert_self _ _
  have hba : b ≠ a := fun e ↦ ((@mem_erase _ (Classical.typeDecidableEq _) _ _ _).mp hb).1 (congrArg some e)
  exact mem_insert_of_mem (mem_erase.mpr ⟨Subtype.val_injective.ne hba,b.property⟩)

theorem line (U : PrivateAt D F I T l u) (h : LocalData D F γ I) (hx : Excludes D F γ)
    (ht : T.card = 3) (hg : Generic D c) (hs : Selected D I (leafIndex T l) u c)
    (hr : ∀ i ∈ T, Through D F I r i) :
    ∃ d, Witness D I c (leafIndex T l) u (tested T) d ∧
      (∀ i, CommonZero D u i → position D i d = 0) ∧ centered F r d = 1 := by
  obtain ⟨a,b,e,hab,hae,hbe⟩ := tripleIndices ht
  have hhit (a : T) := universalLift (hr _ a.property) (U.family.lifts (some a))
  have nv : ¬ Vertex D (leafIndex T l) u := by
    obtain ⟨_,ha⟩ := U.traces hab hae
    obtain ⟨_,hb⟩ := U.traces hab.symm hbe
    obtain ⟨_,he⟩ := U.traces hae.symm hbe.symm
    exact fun hv ↦ spokeExclusion h.rows (vertexJoint (U.family.unit h) hv)
      ha hb he r (hhit a) (hhit b) (hhit e)
  have he := U.tests h hx ht hg hs
  have hne := (Option.some_injective T).ne hab
  obtain ⟨d,hd⟩ := he.witness h (by rw [tested_card,ht])
    (fun ho ↦ nv (optimalVertex h U.family hg ho))
    (.inr (.inl ⟨r,_,tested_mem a,_,tested_mem b,hne,hhit a,hhit b⟩))
  refine ⟨d,hd,fun i hi ↦ hd.fixed nv i (.inr hi),?_⟩
  exact hd.edge.pair h hd.improves.1 (.hit r) (hd.hits _ (tested_mem a))
    (hd.hits _ (tested_mem b)) hne (by linarith [hhit a,hhit b])

end PrivateAt

end GroupOptimization.TrimodularIP.Caps
