import GeneralDeltaChallenges.RailGrid
import GeneralDeltaIP.RailGridSide.Results
import GeneralDeltaIP.InteriorStars.Basic

/-! # Realizing the prescribed network by grid edge contractions -/

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Grid SquareTest Arcs Relations Interior

variable {F : Type} {n p : ℕ}

private theorem link_value {a b : Rim n} {S : Set (Vertex n)} (link : cable a b S) :
    ∃ e : Edge n, ∀ x, flat (insert (rimCell (min a b)) S) x →
      difference n x e = x (rimCell a) + x (rimCell b) := by
  obtain ⟨u, _, ⟨e, edge⟩, tie⟩ := link
  refine ⟨e, fun x h ↦ ?_⟩
  have ordered : x (rimCell (min a b)) + x (rimCell (max a b)) =
      x (rimCell a) + x (rimCell b) := by
    rcases le_total a b with le | le
    · rw [min_eq_left le, max_eq_right le]
    · rw [min_eq_right le, max_eq_left le, add_comm]
  rw [value, ← ordered, tie x h]
  rcases edge with ⟨l,r⟩ | ⟨l,r⟩
  · rw [l,r]
  · rw [l,r,add_comm]

private def pinsOf (s : F → Set (Vertex n)) : Set (Edge n) :=
  {e | ∃ i, left e ∈ s i ∧ right e ∈ s i}

private theorem quiet_union {I : Type} (s : F → Set (Vertex n)) (t : I → Set (Vertex n))
    (x : Bits (Vertex n)) :
    quiet (pinsOf s ∪ pinsOf t) x ↔ (∀ i, flat (s i) x) ∧ ∀ i, flat (t i) x := by
  have eq (e : Edge n) : difference n x e = 0 ↔ x (left e) = x (right e) := by
    rw [value]
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) _ _
  constructor
  · intro h
    exact ⟨fun i e l r ↦ (eq e).mp (h e (.inl ⟨i,l,r⟩)),
      fun i e l r ↦ (eq e).mp (h e (.inr ⟨i,l,r⟩))⟩
  · rintro ⟨hs,ht⟩ e (⟨i,l,r⟩ | ⟨i,l,r⟩)
    · exact (eq e).mpr (hs i e l r)
    · exact (eq e).mpr (ht i e l r)

theorem networkOf (draw : Draw) (fill : Fill) : Network := by
  intro F n p f dir g lines pins
  obtain ⟨w,h⟩ := draw lines pins
  let r (i : Joint p) := rimCell (min (f (terminal i false)) (f (terminal i true)))
  let t (i : Joint p) := insert (r i) (w i)
  choose j hj using fun i ↦ link_value (h.links i)
  refine ⟨pinsOf (slotSet g) ∪ pinsOf t, j, ?_, ?_⟩
  · intro x q
    obtain ⟨slots,paths⟩ := (quiet_union _ _ _).mp q
    exact ⟨fun i ↦ sidePin (h.sideEq i) x (slots i), fun i ↦ hj i x (paths i)⟩
  · intro y z
    let u (i : Joint p) := if f (terminal i false) ≤ f (terminal i true) then
      y (terminal i false) else y (terminal i true)
    obtain ⟨x,nodes,slots,paths⟩ := fill h y z u
    have read (i : Joint p) (v : Vertex n) (hv : v ∈ t i) : x v = u i := by
      rcases hv with rfl | mem
      · simp only [r, min_def, u]
        split <;> exact nodes _
      · exact paths i v mem
    refine ⟨x, (quiet_union _ _ _).mpr ?_, nodes, ?_⟩
    · exact ⟨fun i _ l r ↦ (slots i _ l).trans (slots i _ r).symm,
        fun i _ l r ↦ (read i _ l).trans (read i _ r).symm⟩
    · intro i b
      apply slots
      exact ⟨g i b, by cases b <;> simp, rfl⟩

end GroupOptimization.GeneralDeltaIP.RailGrid
