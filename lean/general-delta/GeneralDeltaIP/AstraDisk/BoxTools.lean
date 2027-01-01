import GeneralDeltaChallenges.AstraDiskBoxMove
import GeneralDeltaIP.PerimeterBox.Results

/-! # Wall rectangles and bridges between neighboring rectangles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

abbrev rect (r l u b t : ℕ) := Perimeter.box (col (r := r)) row l u b t

abbrev contact (X Y : Set (Site r)) := Bridge (lo r) (hi r) X Y
abbrev joined (X : Set (Site r)) := Tied (lo r) (hi r) X

lemma contact.rev (h : contact X Y) : contact Y X := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

lemma contact.expand {X' Y' : Set (Site r)} (h : contact X Y)
    (s : X ⊆ X') (t : Y ⊆ Y') : contact X' Y' := by
  obtain ⟨e,z|z⟩ := h
  · exact ⟨e,.inl ⟨s z.1,t z.2⟩⟩
  exact ⟨e,.inr ⟨t z.1,s z.2⟩⟩

lemma wallPoint (hx : 1 ≤ x) (hu : x ≤ 2*r) (hy : 1 ≤ y) (ht : y ≤ r)
    (safe : (2 ≤ x ∧ x < 2*r) ∨ (2 ≤ y ∧ y < r)) :
    ∃ P : Site r, col P = x ∧ row P = y := by
  apply (wallPoints r).2.1
  unfold Point
  split_ifs <;> omega

lemma horLink (hx : 1 ≤ x) (hu : x < 2*r) (hy : 2 ≤ y) (ht : y < r)
    (h : ∀ P : Site r, col P = x → row P = y → P ∈ X)
    (k : ∀ P : Site r, col P = x+1 → row P = y → P ∈ Y) : contact X Y := by
  obtain ⟨P,p,q⟩ := wallPoint hx hu.le (by omega) ht.le (.inr ⟨hy,ht⟩)
  obtain ⟨Q,s,z⟩ := wallPoint (x := x+1) (by omega) hu (by omega) ht.le (.inr ⟨hy,ht⟩)
  obtain ⟨e,a,d⟩ := (wallSteps r P Q).mpr (.inl ⟨by omega,by omega⟩)
  exact ⟨e,.inl ⟨a.symm ▸ h _ p q,d.symm ▸ k _ s z⟩⟩

lemma verLink (hx : 2 ≤ x) (hu : x+1 < 2*r) (hy : 1 ≤ y) (ht : y < r)
    (h : ∀ P : Site r, x ≤ col P → col P ≤ x+1 → row P = y → P ∈ X)
    (k : ∀ P : Site r, x ≤ col P → col P ≤ x+1 → row P = y+1 → P ∈ Y) :
    contact X Y := by
  have c : ∃ a, x ≤ a ∧ a ≤ x+1 ∧ (a+y)%2 = 1 := by
    by_cases q : (x+y)%2 = 1
    · exact ⟨x,le_rfl,by omega,q⟩
    exact ⟨x+1,by omega,le_rfl,by omega⟩
  obtain ⟨a,l,u,o⟩ := c
  obtain ⟨P,p,q⟩ := wallPoint (x := a) (by omega) (by omega) hy ht.le (.inl ⟨by omega,by omega⟩)
  obtain ⟨Q,s,z⟩ := wallPoint (x := a) (by omega) (by omega) (by omega) ht
    (.inl ⟨by omega,by omega⟩)
  obtain ⟨e,a,d⟩ := (wallSteps r P Q).mpr (.inr ⟨by omega,by omega,by omega⟩)
  exact ⟨e,.inl ⟨a.symm ▸ h _ (by omega) (by omega) q,d.symm ▸ k _ (by omega) (by omega) z⟩⟩

def rowConvex (X : Set (Site r)) :=
  ∀ P ∈ X, ∀ Q ∈ X, row P = row Q → ∀ T, row T = row P →
    min (col P) (col Q) ≤ col T → col T ≤ max (col P) (col Q) → T ∈ X

lemma joined.line (tied : joined Y) (sub : Y ⊆ X) (cn : rowConvex X)
    (across : ∀ P ∈ X, ∃ Q ∈ Y, row P = row Q) : joined X := by
  intro w f P m Q n
  obtain ⟨p,hp,k⟩ := across _ m
  obtain ⟨q,hq,l⟩ := across _ n
  exact (wallLine r P p X w k (cn _ m _ (sub hp) k) f).trans
    ((tied w (fun e a b ↦ f e (sub a) (sub b)) p hp q hq).trans
      (wallLine r Q q X w l (cn _ n _ (sub hq) l) f).symm)

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk
