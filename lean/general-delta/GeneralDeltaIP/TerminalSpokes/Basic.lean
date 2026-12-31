import GeneralDeltaChallenges.TerminalSpokes
import GeneralDeltaIP.TerminalNear.Draw

/-! # Labelling the points outside the rank-three boundary -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Spokes

open Module Relations Function Near
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M : Type} [Fintype M] {X : Set K} {B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M}

theorem span_eq (str : Strong X B) (rank : finrank (ZMod 2) B = 3)
    (a : outside X B) : lin (outside X B) = lin X := by
  have diff : whole (X \ outside X B) B = B := Near.complement ..
  have low := str (outside X B) Set.sdiff_subset (by
    rw [diff]
    intro h
    have mem : a.val ∈ whole X B := member a.property.1
    rw [← h] at mem
    exact a.property.2 mem)
  rw [boundary,diff,← rank] at low
  have incl : B ≤ lin (outside X B) :=
    inf_eq_right.mp (Submodule.eq_of_le_of_finrank_le inf_le_right low)
  apply le_antisymm (Submodule.span_mono Set.sdiff_subset)
  apply Submodule.span_le.mpr
  intro x hx
  by_cases mem : x ∈ B
  · exact incl mem
  exact Submodule.subset_span ⟨hx,mem⟩

omit [Fintype M] in
private theorem cancel_center (i j c : M) :
    pair i c + pair j c = pair i j := by
  rw [pair,pair,pair,add_add_add_comm]
  change _ + pair c c = _
  rw [self_pair,add_zero]

/-- Translation sends the chosen outside point to zero, and sends every other
outside point to a pair with the same center. The other endpoints distinguish
the points because the translation is injective on their coset. -/
theorem label (h : Interface X B t) (a : outside X B)
    (dim : finrank (ZMod 2) (whole X B) ≤ finrank (ZMod 2) B + 1) :
    ∃ f : outside X B → M, Injective f ∧ ∀ x y : outside X B,
      x.val + y.val ∈ B ∧ t (x.val + y.val) = pair (f x) (f y) := by
  obtain ⟨χ,ker⟩ := Near.functional a.property.1 a.property.2 dim
  let r := t + χ.smulRight (t a.val)
  have val (x) : r x = t x + χ x • t a.val := rfl
  have agree (x) (hx : x ∈ B) : r x = t x := by
    have incl : B ≤ whole X B := le_sup_left
    rw [val,(ker x (incl hx)).mpr hx,zero_smul,add_zero]
  have bit (x) (hx : x ∈ outside X B) : χ x = 1 := nz_one (mt (ker x (member hx.1)).mp hx.2)
  have sum (x y) (hx : x ∈ outside X B) (hy : y ∈ outside X B) : x+y ∈ B := by
    apply (ker _ ((whole X B).add_mem (member hx.1) (member hy.1))).mp
    rw [map_add,bit x hx,bit y hy,double_zero]
  have translate (x) (hx : x ∈ outside X B) : r x = t (x+a.val) := by
    rw [val,bit _ hx,one_smul,map_add]
  have one : ∀ z ∈ r '' outside X B, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    rw [translate x hx]
    exact h.traces.two h.pub hx.1 a.property.1 hx.2 (sum _ _ hx a.property)
  have two : ∀ z ∈ r '' outside X B, ∀ w ∈ r '' outside X B, Simple (z+w) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_add,agree _ (sum x y hx hy)]
    exact h.traces.two h.pub hx.1 hy.1 hx.2 (sum x y hx hy)
  obtain ⟨c,center⟩ := star _ one two
    (Near.rank h.pub h.strong a.property.1 a.property.2 r agree)
  choose f read using fun x : outside X B ↦ center _ ⟨x.val,x.property,rfl⟩
  refine ⟨f,?_,fun x y ↦ ⟨sum _ _ x.property y.property,?_⟩⟩
  · intro x y eq
    apply Subtype.ext
    apply add_right_cancel (b := a.val)
    apply h.pub.inj (sum _ _ x.property a.property) (sum _ _ y.property a.property)
    rw [← translate _ x.property,← translate _ y.property,read x,read y,eq]
  rw [← agree _ (sum _ _ x.property y.property),map_add,read x,read y,cancel_center]

end GroupOptimization.GeneralDeltaIP.Terminal.Spokes
