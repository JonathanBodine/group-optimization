import TrimodularIP.Linkage.Continuation
import TrimodularIP.Linkage.Large

/-! # Uniform lower slope for certificates on a tested pair -/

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


inductive PairCost (F : Matrix κ (Fin n) ℝ) (x y : Fin n → ℝ) : Form n → Prop
  | single (k : κ) (hx : centered F k x = 2/3) (hy : centered F k y = 2/3) :
    PairCost F x y (centered F k)
  | diff (k l : κ) (hx : 1 ≤ (centered F k - centered F l) x)
      (hy : 1 ≤ (centered F k - centered F l) y) :
    PairCost F x y (centered F k - centered F l)
  | sum (k l m : κ) (hx : 1 ≤ triple F k l m x) (hy : 1 ≤ triple F k l m y) :
    PairCost F x y (triple F k l m)

theorem diff_value (h : LocalData D F γ I) (hx : x ∈ Lifts D I i)
    {k l : κ} (hp : 1 ≤ (centered F k - centered F l) x) :
    centered F k x = 2/3 ∧ centered F l x = -1/3 := by
  rw [LinearMap.sub_apply] at hp
  rcases lift_value h hx k with e|e <;> rcases lift_value h hx l with f|f <;>
    constructor <;> linarith

theorem apart (h : LocalData D F γ I) (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I j)
    (k : κ) (ha : ¬ (centered F k x = 2/3 ∧ centered F k y = 2/3)) :
    centered F k x + centered F k y ≤ 1/3 := by
  rcases lift_value h hx k with e|e <;> rcases lift_value h hy k with f|f
  · exact (ha ⟨e,f⟩).elim
  all_goals linarith

theorem PairCost.shared (hc : PairCost F x y P) (h : LocalData D F γ I)
    (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I j) :
    ∃ k, centered F k x = 2/3 ∧ centered F k y = 2/3 := by
  cases hc with
  | single k e f => exact ⟨k,e,f⟩
  | diff k l e f => exact ⟨k,(diff_value h hx e).1,(diff_value h hy f).1⟩
  | sum k l m e f =>
    by_contra hn
    have hh (k : κ) := apart h hx hy k (fun he ↦ hn ⟨k,he⟩)
    simp only [triple,LinearMap.add_apply] at e f
    linarith [hh k,hh l,hh m]

variable [Fintype τ]

theorem Witness.interval (hw : Witness D I c p u univ d) (h : LocalData D F γ I)
    (hu : LiftFamily D I p u) (hne : s ≠ t) (k : κ) :
    centered F k (u s) + centered F k (u t) - 1/3 ≤ centered F k d ∧
    centered F k d ≤ centered F k (u s) + centered F k (u t) + 2/3 := by
  have hs := hw.hits s (mem_univ _)
  obtain ⟨i,_,hi⟩ := hs
  obtain ⟨z,hz⟩ := (Reading.hit k).integral h hw.improves.1 (hw.edge.pivot hi)
  have hb := abs_le.mp ((hw.edge.bordered h.rows ⟨s,mem_univ _⟩ hw.hits
    (subset_univ ({s,t} : Finset τ))).hit k)
  rw [sum_pair hne,map_sub,map_add] at hb
  have he : ∃ w : ℤ, centered F k (u s) + centered F k (u t) = (w:ℝ) + 1/3 := by
    rcases lift_value h (hu.lifts s) k with e|e <;> rcases lift_value h (hu.lifts t) k with f|f
    · exact ⟨1,by push_cast;linarith⟩
    · exact ⟨0,by push_cast;linarith⟩
    · exact ⟨0,by push_cast;linarith⟩
    · exact ⟨-1,by push_cast;linarith⟩
  obtain ⟨w,hw'⟩ := he
  have hl : w - 1 < z := by exact_mod_cast (show (w:ℝ)-1 < z by linarith)
  have hr : z < w+2 := by exact_mod_cast (show (z:ℝ) < w+2 by linarith)
  have hl' : (w:ℝ) ≤ z := by exact_mod_cast (show w ≤ z by omega)
  have hr' : (z:ℝ) ≤ w+1 := by exact_mod_cast (show z ≤ w+1 by omega)
  constructor <;> linarith

theorem Witness.slope (hw : Witness D I c p u univ d) (h : LocalData D F γ I)
    (hu : LiftFamily D I p u) (hne : s ≠ t) (hc : PairCost F (u s) (u t) P) :
    1 ≤ P d := by
  have hh := hw.interval h hu hne
  cases hc with
  | single k e f => linarith [(hh k).1]
  | diff k l e f =>
    simp only [LinearMap.sub_apply] at e f ⊢
    linarith [(hh k).1,(hh l).2]
  | sum k l m e f =>
    simp only [triple,LinearMap.add_apply] at e f ⊢
    linarith [(hh k).1,(hh l).1,(hh m).1]

theorem Selected.tests (hu : Selected D I p u c) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hg : Generic D c) (ht : Fintype.card τ = 3) :
    Tests D I c p u univ := by
  refine ⟨hu.1,hg,fun t _ ↦ hu.optimal h ?_⟩
  have hlt : ((univ.erase t).image p).card < 3 := by
    apply lt_of_le_of_lt card_image_le
    rw [card_erase_of_mem (mem_univ _),card_univ,ht]
    decide
  exact small hn hlt.le (fun hm ↦ hlt.ne hm.1)

theorem Selected.witness (hu : Selected D I p u c) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hg : Generic D c) (ht : Fintype.card τ = 3)
    (hunder : Under D I p c) (hne : s ≠ t) (hc : PairCost F (u s) (u t) P) :
    ∃ d, Witness D I c p u univ d := by
  obtain ⟨k,he,he'⟩ := hc.shared h (hu.1.lifts s) (hu.1.lifts t)
  exact (hu.tests h hn hg ht).witness h (by simp [ht]) (hunder.improves h hu.1)
    (.inr (.inl ⟨k,s,mem_univ _,t,mem_univ _,hne,he,he'⟩))

end GroupOptimization.TrimodularIP.Linkage
