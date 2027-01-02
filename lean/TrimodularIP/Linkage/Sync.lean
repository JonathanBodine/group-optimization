import TrimodularIP.Linkage.SyncPath
import TrimodularIP.Linkage.Gap

/-! # Mask synchronization on a marked triple -/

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

variable {k l m : κ} [Fintype τ]

theorem Simultaneous.nosplit (hu : Simultaneous D I p u P)
    (h : LocalData D F γ I) (hn : NoTwo D I)
    (hm : Projection.Marked D I (univ.image p)) (hne : s ≠ t)
    (hc : Certified D F I P (p s) (p t)) : NoSplit D F u := by
  obtain ⟨c,hg,hs⟩ := hu.2
  exact gap_selection h hn hm hne hc hg hs hu.1

structure TripleMask (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (p : τ → ι) (P : Form n) (s t : τ) : Prop where
  inside : ∀ t, p t ∈ I
  distinct : Injective p
  marked : Projection.Marked D I (univ.image p)
  ne : s ≠ t
  obstacle : Obstruction D F I P
  first : Lower D I P (p s) 1
  second : Lower D I P (p t) 1

namespace TripleMask
variable (hm : TripleMask D F I p P s t) (h : LocalData D F γ I)
include hm h

theorem split (hp : P = triple F k l m) (hu : Simultaneous D I p u P) : NoSplit D F u := by
  subst P
  exact hu.nosplit h hm.obstacle.noTwo hm.marked hm.ne
    (certified_sum h hm.obstacle.free hm.first hm.second)

theorem le (hp : P = triple F k l m) (hu : Simultaneous D I p u P) (a : τ) :
    centered F k (u s) ≤ centered F k (u a) := by
  rcases lift_value h (hu.1.1.lifts s) k with e|e
  · have hh := masks h hm.obstacle (hm.inside s) (hm.inside t) hm.first hm.second hp
      (hu.pair h hm.obstacle.noTwo hm.ne)
    exact (e.trans ((hm.split h hp hu).hit k s t hm.ne e (hh.2.2.1.mp e) a).symm).le
  rcases lift_value h (hu.1.1.lifts a) k with f|f <;> linarith

theorem positive (hp : P = triple F k l m) (hu : Simultaneous D I p u P) (a : τ) :
    Lower D I P (p a) 1 := by
  intro x hx
  refine le_trans (hm.first _ ((hu.1.best s).mem h)) (le_trans ?_ (hu.1.2.2 a x hx))
  have hk := hm.le h hp hu a
  have hl := hm.le h (hp.trans (triple.swap _ _ _ _)) hu a
  have hm' := hm.le h ((hp.trans (triple.last _ _ _ _)).trans (triple.swap _ _ _ _)) hu a
  rw [hp]
  exact add_le_add (add_le_add hk hl) hm'

theorem synchronized (hp : P = triple F k l m) :
    Synchronized D I p P (centered F k) := by
  intro u hu
  refine ⟨?_,(hm.split h hp hu).position⟩
  have he (a : τ) : centered F k (u s) = centered F k (u a) := by
    by_cases hne : s = a
    · rw [hne]
    have hh := (masks h hm.obstacle (hm.inside s) (hm.inside a) hm.first
      (hm.positive h hp hu a) hp (hu.pair h hm.obstacle.noTwo hne)).2.2.1
    by_cases hs : centered F k (u s) = 2/3
    · exact hs.trans (hh.mp hs).symm
    exact ((lift_value h (hu.1.1.lifts s) k).resolve_left hs).trans
      ((lift_value h (hu.1.1.lifts a) k).resolve_left (mt hh.mpr hs)).symm
  exact fun a b ↦ (he a).symm.trans (he b)

theorem universal (hp : P = triple F k l m) {x : Fin n → ℝ} (hx : Best D I P (p s) x)
    (he : centered F k x = 2/3) (a : τ) : Universal D I (centered F k) (p a) := by
  obtain ⟨u,hu,rfl⟩ := prescribe h hm.inside hm.distinct hm.obstacle.free hx
  intro r hr
  by_contra hn
  have hb := missing_best h (hm.positive h hp hu a) hp ⟨_,hr,rfl⟩ hn
  obtain ⟨v,hv,hv'⟩ := prescribe h hm.inside hm.distinct hm.obstacle.free hb
  exact hn (by rw [← hv',(hm.synchronized h hp).constantByPath h hv hu a s,he])

end TripleMask

end GroupOptimization.TrimodularIP.Linkage
