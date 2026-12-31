import GeneralDeltaIP.CliqueBranches.Assign
import GeneralDeltaIP.CliquePinClasses.Paths
import GeneralDeltaIP.SignedEars.Basic

/-! # Connecting the pin classes and realizing every clique edge -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Function Relations Signed
open scoped Classical

namespace Branches

variable {M E C : Type} {n : ℕ} {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {q : Edge n → E} {p : M → M} {r : Fin n → M}

theorem contact_pair {w : Bits E} {a b : M} {c : C} (hw : w ∈ A)
    (sub : support w ⊆ tag ⁻¹' {c}) (fw : f w = pair a b) (ne : a ≠ b) :
    a ∈ boundary A tag f c ∧ b ∈ boundary A tag f c := by
  have mem : w ∈ privateSpace A tag c := Wing.mem_center_iff.mpr
    ⟨hw,fun _ he ↦ by_contra fun nz ↦ he (sub nz)⟩
  have hit : pair a b ∈ (privateSpace A tag c).map f := ⟨w,mem,fw⟩
  exact ⟨⟨_,hit,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩,⟨_,hit,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩⟩

variable [Fintype M]

/-- Identifications supply walks through reserved centers. Every intermediate
ordinary vertex is in the same class by the pin trace criterion. -/
theorem follow (cl : Classes A P tag f p) (r : Fin n → M) (t : Edge n → C)
    (i : Fin n) {x : M} (path : Relation.ReflTransGen (Identifies A P tag f) (r i) x) :
    Joined (stars (boundary A tag f)) (branch (boundary A tag f) p (p ∘ r) t i)
      (.inl (r i)) (.inl x) := by
  induction path with
  | refl => exact Signed.Joined.refl rfl
  | @tail a b earlier edge ih =>
    by_cases same : a = b
    · exact same ▸ ih
    have pa : p a = p (r i) := ((cl.same _ _).mpr (Pins.trace earlier)).symm
    have pb : p b = p (r i) := ((cl.same _ _).mpr (Pins.trace (earlier.tail edge))).symm
    obtain ⟨c,w,hw,sub,fw⟩ := edge
    obtain ⟨ha,hb⟩ := contact_pair hw (sub.trans Set.inter_subset_right) fw same
    have owner : Own (boundary A tag f) p (p ∘ r) t i c :=
      .inl ⟨a,ha,b,hb,same,pa,pb⟩
    have first := ih.extend (z := Sum.inr c) (b := 0)
      (show (stars (boundary A tag f)).adj (.inl a) (.inr c) 0 from ⟨ha,trivial⟩) owner
    exact first.extend (z := Sum.inl b) (b := 0) ⟨hb,trivial⟩ pb

theorem connected (cl : Classes A P tag f p) (r : Fin n → M)
    (t : Edge n → C) (i : Fin n) :
    Connected (stars (boundary A tag f)) (branch (boundary A tag f) p (p ∘ r) t i) := by
  have reach (v) (hv : v ∈ branch (boundary A tag f) p (p ∘ r) t i) :
      Joined (stars (boundary A tag f)) (branch (boundary A tag f) p (p ∘ r) t i)
        (.inl (r i)) v := by
    cases v with
    | inl x => exact follow cl r t i (cl.connected _ _ (show p x = p (r i) from hv).symm)
    | inr c =>
      obtain ⟨x,hx,px⟩ := Own.hit (show Own (boundary A tag f) p (p ∘ r) t i c from hv)
      exact (follow cl r t i (cl.connected _ x px.symm)).extend (b := 0) ⟨hx,trivial⟩ hv
  exact fun x hx y hy ↦ (reach x hx).symm.trans (reach y hy)

theorem cross (m : ClassModel A P tag f q p r) (size : ∀ c, (boundary A tag f c).ncard ≤ 3)
    (e : Edge n) :
    Joins (stars (boundary A tag f))
      (branch (boundary A tag f) p (p ∘ r) (tag ∘ q) e.val.1)
      (branch (boundary A tag f) p (p ∘ r) (tag ∘ q) e.val.2) 0 := by
  obtain ⟨w,a,b,hw,fw,pa,pb⟩ := m.pairs e
  have ne : a ≠ b := fun eq ↦ e.property.ne (m.sep (pa.symm.trans (eq.symm ▸ pb)))
  obtain ⟨ha,hb⟩ := contact_pair hw.1 (hw.2.2.trans Set.inter_subset_right) fw ne
  rcases covers (t := tag ∘ q) (p := p) (T := boundary A tag f) m.sep e (size _) ha hb pa pb
      with owner|owner
  · exact ⟨.inr (tag (q e)),owner,.inl b,pb,hb,trivial⟩
  exact ⟨.inl a,pa,.inr (tag (q e)),owner,ha,trivial⟩

end Branches

theorem classBranches : ClassBranches := by
  intro E M C _ _ _ n A P tag f q p r m size
  refine ⟨Branches.branch (boundary A tag f) p (p ∘ r) (tag ∘ q),
    ⟨fun i ↦ ⟨.inl (r i),rfl⟩,Branches.apart size m.sep m.labels,
      Branches.connected m.classes r (tag ∘ q),?_⟩,fun _ _ ↦ Iff.rfl⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨0,Branches.cross m size ⟨(i,j),lt⟩⟩
  obtain ⟨x,hx,y,hy,adj⟩ := Branches.cross m size ⟨(j,i),gt⟩
  exact ⟨0,y,hy,x,hx,(stars _).symm adj⟩

end GroupOptimization.GeneralDeltaIP.Clique
