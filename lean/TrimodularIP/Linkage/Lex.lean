import TrimodularIP.Linkage.Simultaneous

/-! # Constancy of synchronized readings by successive position refinements

For a synchronized reading, one lift determines the reading everywhere.
When breaking ties by a position, some lift in each selection already has
zero there. Prescribe that lift after breaking the tie. Thus the range of
the synchronized reading is unchanged. After all positions have been used
the minimizing lifts are unique.
-/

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

variable {Q : Form n} {v : τ → Fin n → ℝ}

def Synchronized (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (p : τ → ι)
    (P Q : Form n) :=
  ∀ u, Simultaneous D I p u P →
    (∀ s t, Q (u s) = Q (u t)) ∧ (∀ i, ¬∀ t, position D i (u t) = 1)

open Filter Topology

theorem refine_position (h : LocalData D F γ I) (hf : Free D I P) (i : ι) :
    ∃ f, Free D I f ∧ Refines D I f P ∧
      (∀ j ∈ I, ∀ x, Best D I P j x → position D i x = 0 → Best D I f j x) ∧
      ∀ j ∈ I, ∀ x y, Best D I f j x → Best D I f j y → position D i x = position D i y := by
  obtain ⟨a,ha,hpos⟩ := ((small_refine h hf (position D i)).and self_mem_nhdsWithin).exists
  have ha' : 0 < a := hpos
  refine ⟨_,combine_free hf (show Increasing D (position D i) from fun _ hy ↦ hy i) ha'.le,ha,?_,?_⟩
  · intro j _ x hx he
    refine ⟨hx.1,fun y hy ↦ add_le_add (hx.2 _ hy) (mul_le_mul_of_nonneg_left ?_ ha'.le)⟩
    change position D i x ≤ position D i y
    rw [he]
    exact hy.1 i
  intro j hj x y hx hy
  have he := le_antisymm (hx.2 _ (hy.mem h)) (hy.2 _ (hx.mem h))
  have he' := le_antisymm ((ha _ hj _ hx).2 _ (hy.mem h)) ((ha _ hj _ hy).2 _ (hx.mem h))
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he'] at he
  exact mul_left_cancel₀ ha'.ne' (add_left_cancel he)

theorem Synchronized.restrict (hh : Synchronized D I p P Q) (hf : Free D I P)
    (hr : Refines D I c P) : Synchronized D I p c Q :=
  fun u hu ↦ hh u (hu.coarser hr hf)

theorem Synchronized.refine (hh : Synchronized D I p P Q) (h : LocalData D F γ I)
    (hf : Free D I P) (J : Finset ι) :
    ∃ f, Free D I f ∧ Refines D I f P ∧
      (∀ i ∈ J, ∀ j ∈ I, ∀ x y, Best D I f j x → Best D I f j y →
        position D i x = position D i y) ∧
      ∀ u, Simultaneous D I p u P → ∃ v, Simultaneous D I p v f ∧ ∀ t, Q (u t) = Q (v t) := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨P,hf,.refl _ _ _,by simp,fun u hu ↦ ⟨u,hu,fun _ ↦ rfl⟩⟩
  | @insert i J _ ih =>
    obtain ⟨g,hg,hr,he,hl⟩ := ih
    obtain ⟨f,hf',hr',hz,he'⟩ := refine_position h hg i
    refine ⟨f,hf',hr'.trans hr,?_,?_⟩
    · intro a ha j hj x y hx hy
      rcases mem_insert.mp ha with rfl | ha
      · exact he' _ hj _ _ hx hy
      exact he _ ha _ hj _ _ (hr' _ hj _ hx) (hr' _ hj _ hy)
    intro u hu
    obtain ⟨v,hv,hq⟩ := hl u hu
    obtain ⟨hev,hn⟩ := hh _ (hv.coarser hr hf)
    obtain ⟨s,hs⟩ := not_forall.mp (hn i)
    have hzero := (hv.1.1.binary h s i).resolve_right hs
    have hbest := hz _ (hv.1.1.inside s) _ (hv.1.best s) hzero
    obtain ⟨w,hw,hw'⟩ := prescribe h hv.1.1.inside hv.1.1.distinct hf' hbest
    refine ⟨w,hw,fun t ↦ ?_⟩
    rw [hq t,hev t s,← hw']
    exact (hh _ (hw.coarser (hr'.trans hr) hf)).1 s t

theorem Synchronized.constant (hh : Synchronized D I p P Q) (h : LocalData D F γ I)
    (hu : Simultaneous D I p u P) (hv : Simultaneous D I p v P) (s t : τ) :
    Q (u s) = Q (v t) := by
  obtain ⟨f,_,_,he,hl⟩ := hh.refine h hu.1.2.1 univ
  obtain ⟨a,ha,hqa⟩ := hl _ hu
  obtain ⟨b,hb,hqb⟩ := hl _ hv
  have hab : a t = b t := by
    ext j
    obtain ⟨i,hi⟩ := h.rows.identityRows j
    rw [← hi (a t),← hi (b t)]
    exact he i (mem_univ _) _ (hu.1.1.inside t) _ _ (ha.1.best t) (hb.1.best t)
  rw [(hh _ hu).1 s t,hqa,hqb,hab]

end GroupOptimization.TrimodularIP.Linkage
