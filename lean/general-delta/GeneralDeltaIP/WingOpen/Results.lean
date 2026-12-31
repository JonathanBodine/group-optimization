import GeneralDeltaIP.WingOpen.Step

/-! # Restoring a family of good triangle blocks

Keep all marker triples throughout the induction, even those already
used for gluing. The final coordinate reading discards every marker.
This is the good-block restoration step of 98c6ed174daf279d.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Block Replication
open scoped Classical

namespace OpenPorts

variable {ι C : Type} [Fintype ι]
    {B W : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {T : Finset C}
    {I J : Set ι} {g : ↥T → Ports ι}

theorem release (hp : Pivots B p I) (dis : Disjoint J (region p T))
    (good : ∀ c : ↥T, GoodPorts B (fiber p c.val) (g c))
    (bw : ∀ c : ↥T, Between B W (fiber p c.val)) (L : Finset C) (sub : L ⊆ T) :
    Expansion (packet (center W (J ∪ (I ∩ region p L))) g) (packet (center W J) g) := by
  induction L using Finset.induction_on with
  | empty =>
    have eq : J ∪ (I ∩ region p ∅) = J := by ext; simp [region]
    rw [eq]
    exact .refl
  | @insert c L fresh ih =>
    let a : ↥T := ⟨c,sub (Finset.mem_insert_self ..)⟩
    have others (d : ↥T) (ne : d ≠ a) : Local (fiber p c)ᶜ (g d) := by
      intro x y agree
      refine (good d).2.1 x y fun i hi ↦ agree i ?_
      exact fun hc ↦ ne (Subtype.ext ((show p i = d.val from hi).symm.trans hc))
    have separate : Disjoint (fiber p c) (J ∪ (I ∩ region p L)) := by
      refine Set.disjoint_left.mpr ?_
      rintro i (eq : p i = c) (hj | ⟨_,hl⟩)
      · exact Set.disjoint_left.mp dis hj (show p i ∈ T from eq.symm ▸ a.property)
      exact fresh (eq ▸ (show p i ∈ L from hl))
    have eq : J ∪ (I ∩ region p (insert c L)) =
        J ∪ (I ∩ region p L) ∪ (fiber p c ∩ I) := by
      ext i
      simp only [region,fiber,Set.mem_union,Set.mem_inter_iff,Set.mem_preimage,
        Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
      tauto
    rw [eq]
    exact (step (hp c) (bw a) (good a) others separate .refl).trans
      (ih (Finset.Subset.trans (Finset.subset_insert c L) sub))

end OpenPorts

theorem openPorts : OpenPorts := by
  intro ι C _ _ B W p T I J g hp dis good bw
  have h := OpenPorts.release hp dis good bw T le_rfl
  have eq : copies (packet (center W J) g) Sum.inl = center W J := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy
    intro hx
    exact mem_copies.mpr ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact eq ▸ h.read Sum.inl

end GroupOptimization.GeneralDeltaIP.Wing
