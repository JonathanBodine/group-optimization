import GeneralDeltaIP.Motions.Price
import GeneralDeltaIP.MixedLabels.Results

/-!
# Mixing small transfers with priced motions

When the small transfer is in the space, compare its actual tag with
the quoted tag by adding the opposite motion. In the single-line case,
the mixed-label lemma also allows small transfers off the line.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Motions

open Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {m r J : ℕ}

private theorem inside (quiet : A.Quiet) (H : AddSubgroup Transfer) (p : Transfer →+ Tag G)
    (linear : ∀ x ∈ H, Box (2*J+2) x → A.Attains x (p x).1 (p x).2)
    {s x : Transfer} {a : G} {v : ℤ} (hs : s ∈ H) (tiny : Tiny s) (low : A.Attains s a v)
    (hx : x ∈ H) (box : Box J x) :
    ∃ c, A.Attains (s+x) c (v + (p x).2) ∧ c - (a + (p x).1) ∈ A.privateGroup := by
  have neg : Box (2*J+2) (-s) := by
    intro i
    rw [Pi.neg_apply, abs_neg]
    exact (tiny i).trans (by omega)
  have sum : Box (2*J+2) (s + x) := by
    intro i
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (tiny i) (box i)).trans (by omega))
  obtain ⟨label, val⟩ := low.opposite (linear _ (H.neg_mem hs) neg) quiet
  rw [map_neg, Prod.fst_neg, ← sub_eq_add_neg] at label
  rw [map_neg, Prod.snd_neg] at val
  have att := linear _ (H.add_mem hs hx) sum
  rw [map_add, Prod.fst_add, Prod.snd_add] at att
  refine ⟨(p s).1 + (p x).1, ?_, ?_⟩
  · rw [show v = (p s).2 by omega]
    exact att
  rw [add_sub_add_right_eq_sub, ← neg_sub]
  exact A.privateGroup.neg_mem label

theorem Frame.make (D : Frame A m) (quiet : A.Quiet) (large : J + 2 ≤ m)
    (p : Transfer →+ Tag G)
    (linear : ∀ x ∈ D.space, Box (2*J+2) x → A.Attains x (p x).1 (p x).2) :
    Nonempty (Motion A m J) := by
  refine ⟨⟨D.space, p, D.capture, linear, ?_⟩⟩
  intro s a v tiny low x hx box
  by_cases z : D.s = 0
  · have expand : x D.a • D.t = x := by simpa [z] using D.expand hx
    have size : |x D.a| + 2 ≤ (m : ℤ) := by
      have := box D.a
      omega
    have big : Box (2*J+2) x := fun i ↦ (box i).trans (by omega)
    have lift : A.Attains (x D.a • D.t) (p x).1 (p x).2 := by
      rw [expand]
      exact linear x hx big
    simpa only [expand] using mixedLabels A quiet m D.t s D.rt D.ht tiny (x D.a)
      size _ _ _ _ low lift
  have hs : s ∈ D.space := by
    obtain ⟨u, hu, rfl, _⟩ := low
    exact ⟨A.balance u hu.ker, fun e ↦ (z e).elim⟩
  exact inside quiet D.space p linear hs tiny low hx box

end GroupOptimization.GeneralDeltaIP.Packing.Motions
