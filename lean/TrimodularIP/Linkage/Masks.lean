import TrimodularIP.Linkage.Weak

/-! # Lemma 6.4, masks at a minimum of a triple-sum certificate

Each occurrence is tested by placing that summand first, with no
distinctness assumption on the three centered row indices.
The sum of the three readings is the mask cardinality minus one. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}

structure Obstruction (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (P : Form n) : Prop where
  noTwo : NoTwo D I
  free : Free D I P
  pair : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ Lower D I P i 1 ∧ Lower D I P j 1 ∧ ¬ Single D F I {i,j}

theorem Obstruction.weak (ho : Obstruction D F I P) (h : LocalData D F γ I)
    (hi : i ∈ I) (h₁ : Lower D I P i 1) : WeakAt D F I P i := by
  obtain ⟨a,ha,b,hb,hab,ha',hb',hn⟩ := ho.pair
  exact (no_single h ho.noTwo ho.free ha hb hab ha' hb' hn).propagate h ho.noTwo ho.free ha hi ha' h₁

theorem WeakAt.decrease (hw : WeakAt D F I P i) (h : LocalData D F γ I)
    (hi : i ∈ I) (h₁ : Lower D I P i 1) (hx : Best D I P i x)
    (hp : P = triple F k l m) (hk : centered F k x = 2/3) :
    ∃ d, Turn D I x d ∧ P d = 0 ∧ centered F k d = -1 := by
  have hd := down_of_not_strong h hx.1 hk (hw k l m hp)
  obtain ⟨d,ht,hn⟩ := hd.at_turn (hx.corner h hi)
  have hb : Below D x x := fun _ hx ↦ hx
  have hh := h₁ _ (hx.mem h)
  rcases hits_two h hx.1 ((hp.trans (triple.swap _ _ _ _)).trans (triple.last _ _ _ _)) hh
      with hl|hm
  · obtain ⟨he,_,_,hz⟩ := ht.rise h (hx.optimal h) (hx.mem h).1 hp hn hi hx.1 hb hk hl
    exact ⟨d,ht,hz,he⟩
  obtain ⟨he,_,_,hz⟩ := ht.rise h (hx.optimal h) (hx.mem h).1 (hp.trans (triple.last _ _ _ _)) hn hi hx.1 hb hk hm
  exact ⟨d,ht,hz,he⟩

theorem masks (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hi : i ∈ I) (hj : j ∈ I) (h₁ : Lower D I P i 1) (h₂ : Lower D I P j 1)
    (hp : P = triple F k l m) (hs : Pair D I P i j x y) :
    P x = 1 ∧ P y = 1 ∧
    (centered F k x = 2/3 ↔ centered F k y = 2/3) ∧
    (centered F k x = 2/3 → ∃ d, Turn D I x d ∧ P d = 0 ∧ centered F k d = -1) ∧
    (centered F k y = 2/3 → ∃ d, Turn D I y d ∧ P d = 0 ∧ centered F k d = -1) := by
  have hw := ho.weak h hi h₁
  have ha := hw.agree h hi hj _ _ hs
  have hx := hs.first.1
  have hy := hs.second.1
  have hx' := h₁ _ (hs.first.mem h)
  have hy' := h₂ _ (hs.second.mem h)
  exact ⟨ha.one h hx hy hx' hy' hp,ha.swap.one h hy hx hy' hx' hp,
    ⟨ha.transfer h hx hy hx' hy' hp,ha.swap.transfer h hy hx hy' hx' hp⟩,
    hw.decrease h hi h₁ hs.first hp,(ho.weak h hj h₂).decrease h hj h₂ hs.second hp⟩

theorem masks_min (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (h₁ : Lower D I P i 1)
    (h₂ : Lower D I P j 1) (hp : P = triple F k l m) :
    UnitMin D I P i 1 := by
  obtain ⟨x,hx⟩ := best_exists h ho.free hi
  obtain ⟨y,hs⟩ := choosePair h ho.noTwo ho.free hi hj hne hx
  obtain ⟨r,hr,rfl⟩ := hx.1
  exact ⟨h₁,r,hr,(masks h ho hi hj h₁ h₂ hp hs).1⟩

end GroupOptimization.TrimodularIP.Linkage
