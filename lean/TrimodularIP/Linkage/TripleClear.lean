import TrimodularIP.Linkage.Upper

/-! # A free triple cannot persist on an inclusion-maximal cover -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {μ : Fin n → ℝ}

theorem triple_omitted (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hs : S ⊆ I) (hi : i ∈ S) (hj : j ∈ S) (hu : ¬ Hit h {i,j})
    (hf : Free D I P) (hg : P = triple F k l m)
    (hp : ∀ b ∈ S, Lower D I P b 1) (ha : a ∈ I) (hn : ¬ Covered h (insert a S))
    (hm : NoMulti D I (insert a S)) : UnitMin D I P a (-1) := by
  obtain ⟨q,hq,hb,he⟩ := local_cover h (insert_subset ha hs) hm
    (mem_insert_of_mem hi) (mem_insert_of_mem hj)
    (unlinked_single h (no_two h hex) (hs hi) (hs hj) hu)
    (.inr (.inr ⟨k,l,m,hg⟩)) hf (hp _ hi) (hp _ hj)
  have hsub : S ⊆ positiveSet h q := by
    intro b hbs
    refine mem_filter.mpr ⟨hs hbs,le_antisymm (abs_le.mp (normal_bound h hq _)).2 ?_⟩
    rw [normal_in h q (hs hbs)]
    obtain ⟨v,hv⟩ := minimum h (hs hbs) hf
    refine le_trans ?_ (he ⟨b,hs hbs⟩ (mem_insert_of_mem hbs) _ hv)
    obtain ⟨_,t,ht,rfl⟩ := hv
    exact hp b hbs _ (lift_mem h ht)
  have hno : ¬ Covered h (insert a (positiveSet h q)) :=
    fun hc ↦ hn (hc.mono (insert_subset_insert a hsub))
  have hneg : normal h q a = -1 := by
    rcases anchor_choice h (hs hi) (hs hj) hu with A|A
    · exact negative_off A hex hq hb (hsub hi) (hsub hi) ha hno
    exact negative_off A hex hq hb (hsub hi) (hsub hj) ha hno
  obtain ⟨v,hv⟩ := minimum h ha hf
  have hv' := he ⟨a,ha⟩ (mem_insert_self _ _) _ hv
  rw [normal_in h q ha] at hneg
  have hge : -1 ≤ v := by
    obtain ⟨_,t,ht,rfl⟩ := hv
    rw [hg]
    simp only [triple,LinearMap.add_apply]
    rcases centered_lift h ht k with e|e <;> rcases centered_lift h ht l with f|f <;>
      rcases centered_lift h ht m with g|g <;> linarith
  rwa [show v = -1 by linarith] at hv

theorem triple_clear (h : LocalData D F γ I) (hex : Excludes D F γ)
    (ho : Obstruction D F I P) (hg : P = triple F k l m)
    (hk : Free D I (centered F k)) (hl : Free D I (centered F l))
    (hs : S ⊆ I) (hp : ∀ b ∈ S, Lower D I P b 1) (a : ι) :
    NoMulti D I (insert a S) := by
  have hno (i j b) (hi : i ∈ S) (hj : j ∈ S) (hm : Projection.Marked D I {i,j,b}) : False := by
    obtain ⟨x,hx⟩ := best_exists h ho.free (hs hi)
    have hw := ho.weak h (hs hi) (hp i hi)
    have ht := three_of_marked hm
    rcases hits_two h hx.1 hg (hp i hi _ (hx.mem h)) with h₁|h₂
    · exact hw _ _ _ hg ⟨hk,(spans_sum_hit h ho ht (hp _ hi) (hp _ hj) hg hx h₁).1⟩
    have he := hg.trans (triple.swap _ _ _ _)
    exact hw _ _ _ he ⟨hl,(spans_sum_hit h ho ht (hp _ hi) (hp _ hj) he hx h₂).1⟩
  intro r hr hr'
  by_contra! hge
  obtain ⟨T,ht,hm⟩ := markedTriple h hex hr hge
  obtain ⟨i,j,b,hij,hib,hjb,rfl⟩ := card_eq_three.mp hm.1
  have mem (z : ι) (hz : z ∈ ({i,j,b} : Finset ι)) (hne : z ≠ a) :=
    (mem_insert.mp (hr' (ht hz))).resolve_left hne
  by_cases hi : i = a
  · subst a
    rw [insert_comm i j,show ({i,b} : Finset ι) = {b,i} by ext; simp [or_comm]] at hm
    exact hno j b i (mem _ (by simp) hij.symm) (mem _ (by simp) hib.symm) hm
  by_cases hj : j = a
  · subst a
    rw [show ({j,b} : Finset ι) = {b,j} by ext; simp [or_comm]] at hm
    exact hno i b j (mem _ (by simp) hi) (mem _ (by simp) hjb.symm) hm
  exact hno i j b (mem _ (by simp) hi) (mem _ (by simp) hj) hm

end GroupOptimization.TrimodularIP.Linkage
