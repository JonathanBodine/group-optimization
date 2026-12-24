import TrimodularIP.Linkage.MarkedCost

/-! # Prescribing one lift in a simultaneous minimizing selection -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}


def Simultaneous (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (p : τ → ι)
    (u : τ → Fin n → ℝ) (P : Form n) :=
  Selected D I p u P ∧ ∃ c, Generic D c ∧ Selected D I p u c

def Refines (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (c P : Form n) :=
  ∀ i ∈ I, ∀ x, Best D I c i x → Best D I P i x

theorem Refines.refl (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) :
    Refines D I P P := fun _ _ _ h ↦ h

theorem Refines.trans {Q : Form n} (h : Refines D I c P) (h' : Refines D I P Q) :
    Refines D I c Q := fun i hi x hx ↦ h' i hi x (h i hi x hx)

theorem Selected.best (hu : Selected D I p u P) (s : τ) : Best D I P (p s) (u s) :=
  ⟨hu.1.lifts s,hu.2.2 s⟩

theorem Simultaneous.coarser (hu : Simultaneous D I p u c) (hr : Refines D I c P)
    (hf : Free D I P) : Simultaneous D I p u P :=
  ⟨⟨hu.1.1,hf,fun t ↦ (hr _ (hu.1.1.inside t) _ (hu.1.best t)).2⟩,hu.2⟩

theorem Simultaneous.pair (hu : Simultaneous D I p u P) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hne : s ≠ t) : Pair D I P (p s) (p t) (u s) (u t) := by
  obtain ⟨hs,c,hg,hc⟩ := hu
  have hi := hs.1.inside s
  have hj := hs.1.inside t
  have hne' := hs.1.distinct.ne hne
  refine ⟨hs.best s,hs.best t,?_,Best.pair h hn hs.2.1 hi hj hne' (hs.best s) (hs.best t)⟩
  apply (Best.pair h hn hc.2.1 hi hj hne' (hc.best s) (hc.best t)).corner hg
  rw [mulVec_add]
  exact add_nonneg ((hs.best s).mem h).1 ((hs.best t).mem h).1

theorem prescribe (h : LocalData D F γ I) (hp : ∀ t, p t ∈ I) (hi : Injective p)
    (hf : Free D I P) (hx : Best D I P (p s) x) :
    ∃ u, Simultaneous D I p u P ∧ u s = x := by
  obtain ⟨c,hg,hc,hx',ht⟩ := refineLift h hf (hp s) hx
  have he (t : τ) : ∃ y, Best D I c (p t) y ∧ (t = s → y = x) := by
    by_cases hts : t = s
    · subst t
      exact ⟨x,hx',fun _ ↦ rfl⟩
    obtain ⟨y,hy⟩ := best_exists h hc (hp t)
    exact ⟨y,hy,fun hh ↦ (hts hh).elim⟩
  choose u hu he using he
  have hsel : Selected D I p u c := ⟨⟨hp,hi,fun t ↦ (hu t).1⟩,hc,fun t ↦ (hu t).2⟩
  exact ⟨u,⟨⟨hsel.1,hf,fun t ↦ (ht _ (hp t) _ (hu t)).2⟩,c,hg,hsel⟩,he _ rfl⟩

end GroupOptimization.TrimodularIP.Linkage
