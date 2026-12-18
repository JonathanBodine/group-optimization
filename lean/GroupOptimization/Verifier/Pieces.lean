import GroupOptimization.Verifier.Shape

/-!
# Local signings and reversals

A piece represents an integral local solution in the common label
coordinates, undoing the signs in the display. Reversing all signs
in a bag is always possible.
-/

namespace GroupOptimization.Verifier

open StarRefinement Polyhedra

variable {x : Vector} {T : SumTree} {n : ℕ}

theorem Matches.neg {a b : ℤ} (h : Matches a b) : Matches (-a) b := by
  obtain ⟨ha,hb⟩ := h
  unfold Matches Ternary at *
  omega

theorem Matches.zero {a b : ℤ} (h : Matches a b) (hb : b % 2 ≠ 1) : a = 0 := by
  obtain ⟨ha,he⟩ := h
  unfold Ternary at ha
  omega

theorem Matches.opposite {a b c : ℤ} (h : Matches a c) (k : Matches b c)
    (hne : a ≠ b) : a = -b := by
  simp only [Matches,Ternary] at h k
  omega

theorem Matches.sign {a b : ℤ} (h : Matches a b) (s : Bool) :
    Matches (signed s a) (signed s b) := by
  cases s
  · exact h
  simp only [signed, ite_true]
  obtain ⟨h₁,h₂⟩ := h
  unfold Matches Ternary at *
  omega

theorem matches_mod (a : ℤ) : Matches (a % 2) a := by
  have h₁ := Int.emod_nonneg a (by decide : (2 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos a (by decide : 0 < (2 : ℤ))
  unfold Matches Ternary
  omega

def Pieces (T : SumTree) (x : Vector) (z : Bag → Vector) : Prop :=
  ∀ b ∈ T.bags, Local b.rep (coords b (z b)) ∧ ∀ a ∈ b.labels, Matches (z b a) (x a)

theorem Shape.pieces (h : Shape T n) (hx : Ker T x) : ∃ z, Pieces T x z := by
  classical
  have hp (b : Bag) (hb : b ∈ T.bags) :
      ∃ y, Local b.rep (coords b y) ∧ ∀ a ∈ b.labels, Matches (y a) (x a) := by
    obtain ⟨u, hu, hv⟩ := (hx b hb).round (h.valid b hb)
    let y : Vector := Function.extend b.label (fun i ↦ signed (b.neg i) (u i)) 0
    have he i : y (b.label i) = signed (b.neg i) (u i) := (h.inj b hb).extend_apply ..
    have hc : coords b y = u := by funext i; rw [coords, he, sign_invol]
    refine ⟨y, hc.symm ▸ hv, ?_⟩
    rintro _ ⟨i,rfl⟩
    rw [he]
    have hi := (hu i).sign (b.neg i)
    rw [coords, sign_invol] at hi
    exact hi
  choose f hf using hp
  refine ⟨fun b ↦ if hb : b ∈ T.bags then f b hb else 0, fun b hb ↦ ?_⟩
  simp only [dite_eq_left hb]
  exact hf b hb

def reverse (z : Bag → Vector) (c : ℕ → Bool) (b : Bag) :=
  if c b.id then -z b else z b

theorem Pieces.reverse {z : Bag → Vector} (hz : Pieces T x z) (c : ℕ → Bool) :
    Pieces T x (Verifier.reverse z c) := by
  intro b hb
  obtain ⟨hh,hm⟩ := hz b hb
  unfold Verifier.reverse
  split
  · have h := hh.scale (-1)
    rw [← coords_smul, neg_one_smul] at h
    exact ⟨h, fun a ha ↦ (hm a ha).neg⟩
  exact ⟨hh,hm⟩

end GroupOptimization.Verifier
