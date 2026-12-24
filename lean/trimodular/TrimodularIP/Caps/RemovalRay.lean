import TrimodularIP.Caps.Persist

/-! # The ray used to remove a marked triple (Claim 7.E) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}


theorem PrivateAt.universal (U : PrivateAt D F I T l u) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hm : Marked D I T)
    (hf : Free D I (centered F r)) (hr : ∀ i ∈ T, Through D F I r i)
    (hg : Generic D c) (hu : Selected D I (leafIndex T l) u c)
    (hs : ∀ a : T, centered F s (u (some a)) = 2/3) :
    ∀ i ∈ T, Through D F I s i := by
  intro i hi w hw
  let t := some (⟨i,hi⟩ : T)
  obtain ⟨f,hgen,hfree,_,hpin⟩ := prescribeLift h (c := 0) (fun _ _ ↦ le_rfl)
    (hu.1.inside t) ⟨w,hw,rfl⟩ (fun _ _ ↦ le_rfl)
  obtain ⟨v,hv⟩ := selectLifts h hu.1.inside hu.1.distinct hfree
  have he := hpin _ (hv.1.lifts t) (hv.2.2 t)
  rw [← he]
  exact (U.retained h hx hm hf hr hg hu hgen hv).allHits s hs ⟨i,hi⟩

structure RemovalRay (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I T : Finset ι) (r : κ) (q : Fin n → ℤ) : Prop where
  ray : PositionRay D q
  kernel : realVec q ∈ Projection.kernel D I
  one : centered F r (realVec q) = 1
  support : ∀ j, position D j (realVec q) = 1 →
    ∃ i ∈ T, ∃ x ∈ Lifts D I i, position D j x = 1
  zero : ∀ s, Free D I (centered F s) → (¬ ∀ i ∈ T, Through D F I s i) →
    centered F s (realVec q) = 0

theorem PrivateAt.ray (U : PrivateAt D F I T l u) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hm : Marked D I T)
    (hf : Free D I (centered F r)) (hr : ∀ i ∈ T, Through D F I r i)
    (hg : Generic D c) (hu : Selected D I (leafIndex T l) u c) :
    ∃ q, RemovalRay D F I T r q := by
  obtain ⟨d,hd,hz,h1⟩ := U.line h hx hm.1 hg hu hr
  obtain ⟨a,_,_,_,_,_⟩ := tripleIndices hm.1
  obtain ⟨j,_,hj⟩ := hd.hits _ (tested_mem a)
  obtain ⟨q,hq,rfl⟩ := (hd.edge.pivot hj).ray h.rows (U.nonnegative h hm.1 hd hz)
  refine ⟨q,hq,hd.improves.1,h1,?_,?_⟩
  · intro i hi
    obtain ⟨b,hb⟩ := U.support h hm.1 hd hz hi
    exact ⟨_,b.property,_,hu.1.lifts (some b),hb⟩
  intro s fs hn
  have hm' : ¬ ∀ b : T, centered F s (u (some b)) = 2/3 :=
    fun he ↦ hn (U.universal h hx hm hf hr hg hu he)
  obtain ⟨b,hb⟩ := not_forall.mp hm'
  have he := (lift_value h (hu.1.lifts (some b)) s).resolve_left hb
  have hl := fs (realVec q) ⟨hq.nonneg,fun i hi ↦ by
    rw [mem_kernel.mp hd.improves.1 i hi];simp [bit]⟩
  have hi := abs_le.mp ((hd.edge.bordered h.rows ⟨_,tested_mem a⟩ hd.hits
    (singleton_subset_iff.mpr (tested_mem b))).hit s)
  rw [sum_singleton,map_sub,he] at hi
  obtain ⟨w,hw⟩ := (Reading.hit s).integral h hd.improves.1 (hd.edge.pivot hj)
  have hw' : w < 1 := by exact_mod_cast (show (w:ℝ) < 1 by linarith)
  exact le_antisymm (by rw [hw];exact_mod_cast (show w ≤ 0 by omega)) hl

end GroupOptimization.TrimodularIP.Caps
