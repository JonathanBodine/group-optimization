import GeneralDeltaIP.CliqueFoldFocus.Connections

/-! # Distinct retained contacts of a folded component share an old cell -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Signed

variable {M E : Type} {T : E → Set M} {B : Set (M ⊕ E)} {Y : Set M}
    {i j : E} {u v : M}

private theorem first_contact {y : M ⊕ E} {b : ZMod 2} {S : Set (M ⊕ E)}
    (path : Signed.Path (stars T) (.inr i) y b S) (ne : Sum.inr i ≠ y) :
    ∃ x, Sum.inl x ∈ S := by
  unfold Signed.Path at path
  generalize (0 : ℕ) = d at path
  cases path with
  | nil => exact (ne rfl).elim
  | @step _ z _ _ _ _ _ adj _ tail =>
    cases z with
    | inl x => exact ⟨x,.inr tail.left⟩
    | inr _ => exact False.elim adj

/-- Adjoining the two distinct contacts makes a simple path between
vertices of the closed region. Every ordinary vertex on the old path
would have to belong both to the region and to its exterior. -/
theorem Coupled.focus (path : Coupled T (publicPart B ∪ Y)ᶜ i j)
    (sub : B ⊆ retained Y) (closed : Closed (stars T) (retained Y) B)
    (hu : u ∈ T i ∩ publicPart B) (hv : v ∈ T j ∩ publicPart B) (ne : u ≠ v) :
    i = j := by
  obtain ⟨b,S,ext,p⟩ := path
  have outside (x : M) (hx : Sum.inl x ∈ S) : x ∉ publicPart B ∪ Y := ext hx
  have keep : S ⊆ retained Y := by
    rintro _ h ⟨x,hx,rfl⟩
    exact outside x h (.inr hx)
  have start : Sum.inl u ∉ S := fun h ↦ outside u h (.inl hu.2)
  have stop : Sum.inl v ∉ insert (Sum.inl u) S := by
    rintro (eq|h)
    · exact ne (Sum.inl.inj eq.symm)
    exact outside v h (.inl hv.2)
  have left := Signed.Path.step
    (show (stars T).adj (.inl u) (.inr i) 0 from ⟨hu.1,trivial⟩) start p
  have full := Signed.Path.step
    (show (stars T).adj (.inl v) (.inr j) 0 from ⟨hv.1,trivial⟩) stop left.reverse
  have all := closed (.inl v) hv.2 (.inl u) hu.2 _ _ full
    (Set.insert_subset_iff.mpr ⟨sub hv.2,Set.insert_subset_iff.mpr ⟨sub hu.2,keep⟩⟩)
  by_contra diff
  obtain ⟨x,hx⟩ := first_contact p (fun h ↦ diff (Sum.inr.inj h))
  exact outside x hx (.inl (all (.inr (.inr hx))))

theorem foldFocus : FoldFocus := by
  intro E M _ A tag t f Y B split pieces sub closed e e' same u hu v hv ne
  have path := foldConnections A tag t f _ split pieces e e' same
  exact path.focus sub closed hu hv ne

end GroupOptimization.GeneralDeltaIP.Clique
