import GeneralDeltaChallenges.CliqueArms

/-! # Projecting the ends of each arm to ordinary vertices -/

namespace GroupOptimization.GeneralDeltaIP.Clique.ArmPattern

open Relations Signed

variable {M C : Type} {n : ℕ} {T : C → Set M} {r : C → M} {w : C → Bits M}
  {H : Net (M ⊕ C)} {p : Bits (M ⊕ C)} {B : Node n → Set (M ⊕ C)}
  {x y : M ⊕ C} {a : ZMod 2} {j : Node n}

def base (r : C → M) : M ⊕ C → M := Sum.elim id r

theorem inside (data : ArmData T H p B w r) (hx : x ∈ B j) :
    Sum.inl (base r x) ∈ B j := by
  cases x with
  | inl => exact hx
  | inr i => exact (data.internal j i hx).1

private theorem root_value (data : ArmData T H p B w r) {i : C}
    (hi : Sum.inr i ∈ B j) : w i (r i) = p (.inr i) + p (.inl (r i)) := by
  obtain ⟨v,c,ends,_,val⟩ := data.edge (data.internal j i hi).2
  simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, false_and, false_or] at ends
  obtain ⟨rfl,rfl⟩ := ends
  simpa using val

/-- A non-collapsed arm gives a wire. Its bit is the sum of the two arm
labels at the center, so the contribution of that center cancels. -/
theorem wire (data : ArmData T H p B w r) {j' : Node n}
    (hx : x ∈ B j) (hy : y ∈ B j') (edge : H.adj x y a)
    (ne : base r x ≠ base r y) :
    ∃ e : Wire T r,
      ((e.source = base r x ∧ e.target = base r y) ∨
       (e.source = base r y ∧ e.target = base r x)) ∧
      e.bit w = a + p (.inl e.source) + p (.inl e.target) := by
  obtain ⟨v,i,ends,hit,val⟩ := data.edge edge
  have arm (neq : v ≠ r i) {l : Node n} (hi : Sum.inr i ∈ B l) :
      Wire.bit w (⟨(i,v),hit,neq⟩ : Wire T r) = a + p (.inl (r i)) + p (.inl v) := by
    change w i (r i) + w i v = _
    rw [root_value data hi,val]
    exact (show ∀ c d a b : ZMod 2, c + d + (c + a + b) = a + d + b by decide) _ _ _ _
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨⟨(i,v),hit,ne⟩,.inr ⟨rfl,rfl⟩,arm ne hy⟩
  · exact ⟨⟨(i,v),hit,ne.symm⟩,.inl ⟨rfl,rfl⟩,arm ne.symm hx⟩

theorem crossing (model : SimpleExtra H B) (data : ArmData T H p B w r) (s : Link n) :
    ∃ e : Wire T r, Between Wire.source Wire.target
      (Sum.inl ⁻¹' B (src s)) (Sum.inl ⁻¹' B (dst s)) e ∧
      e.bit w + p (.inl e.source) + p (.inl e.target) = flag s := by
  have ne : src s ≠ dst s := by cases s <;> simp [src,dst]
  have link : Joins H (B (src s)) (B (dst s)) (flag s) := by
    cases s with
    | inl => exact model.link _ _ ne
    | inr i => exact model.extra i
  obtain ⟨x,hx,y,hy,edge⟩ := link
  have ax := inside data hx
  have by' := inside data hy
  have diff : base r x ≠ base r y := by
    intro eq
    rw [eq] at ax
    exact Set.disjoint_left.mp (model.apart ne) ax by'
  obtain ⟨e,ends,val⟩ := wire data hx hy edge diff
  refine ⟨e,?_,?_⟩
  · rcases ends with ⟨left,right⟩|⟨left,right⟩
    · exact .inl ⟨left.symm ▸ ax,right.symm ▸ by'⟩
    · exact .inr ⟨right.symm ▸ ax,left.symm ▸ by'⟩
  rw [val]
  exact (show ∀ a b c : ZMod 2, a + b + c + b + c = a by decide) _ _ _

end GroupOptimization.GeneralDeltaIP.Clique.ArmPattern
