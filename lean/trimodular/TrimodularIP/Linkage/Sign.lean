import TrimodularIP.Linkage.NoMatch
import TrimodularIP.Sites.Local
import TrimodularIP.Sites.Maximal

/-! # Signs at an omitted site and propagation through a marked triple -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem diff_min (h : LocalData D F γ I) (hi : i ∈ I)
    (hp : Lower D I (centered F k - centered F l) i 1) :
    UnitMin D I (centered F k - centered F l) i 1 := by
  obtain ⟨r,hr⟩ := lift_exists h hi
  obtain ⟨e,f⟩ := diff_value h ⟨_,hr,rfl⟩ (hp _ (lift_mem h hr))
  exact ⟨hp,r,hr,by rw [LinearMap.sub_apply,e,f];norm_num⟩

theorem diff_negative (h : LocalData D F γ I) (hi : i ∈ I)
    (hf : Free D I (centered F k - centered F l))
    (hp : ¬ Lower D I (centered F k - centered F l) i 0) :
    UnitMin D I (centered F k - centered F l) i (-1) := by
  rw [lift_lower h hi hf] at hp
  push Not at hp
  obtain ⟨r,hr,hlt⟩ := hp
  refine ⟨(lift_lower h hi hf).mpr ?_,r,hr,?_⟩
  · intro t ht
    rw [LinearMap.sub_apply]
    rcases centered_lift h ht k with e|e <;> rcases centered_lift h ht l with f|f <;> linarith
  rw [LinearMap.sub_apply] at hlt ⊢
  rcases centered_lift h hr k with e|e <;> rcases centered_lift h hr l with f|f <;> linarith

variable [Fintype κ]

theorem unlinked_single (h : LocalData D F γ I) (hn : NoTwo D I)
    (hi : i ∈ I) (hj : j ∈ I) (hu : ¬ Hit h {i,j}) : ¬ Single D F I {i,j} := by
  have hc : ({i,j} : Finset ι).card ≤ 2 := by
    simpa using card_insert_le i ({j} : Finset ι)
  exact fun hs ↦ hu (single_hit h (insert_subset hi (singleton_subset_iff.mpr hj))
    (small hn (by omega) (fun ht ↦ by have := ht.1; omega)) hs)

theorem local_sign (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hs : S ⊆ I) (hi : i ∈ S) (hj : j ∈ S) (hu : ¬ Hit h {i,j})
    (hf : Free D I (centered F k - centered F l))
    (hp : ∀ b ∈ S, Lower D I (centered F k - centered F l) b 1)
    (ha : a ∈ I) (hn : ¬ Covered h (insert a S))
    (hm : NoMulti D I (insert a S)) :
    ¬ Lower D I (centered F k - centered F l) a 0 := by
  intro h₀
  obtain ⟨q,hq,hb,he⟩ := local_cover h (insert_subset ha hs) hm
    (mem_insert_of_mem hi) (mem_insert_of_mem hj)
    (unlinked_single h (no_two h hex) (hs hi) (hs hj) hu)
    (.inr (.inl ⟨k,l,rfl⟩)) hf (hp _ hi) (hp _ hj)
  have hsub : S ⊆ positiveSet h q := by
    intro b hbs
    refine mem_filter.mpr ⟨hs hbs,le_antisymm (abs_le.mp (normal_bound h hq _)).2 ?_⟩
    rw [normal_in h q (hs hbs)]
    exact he _ (mem_insert_of_mem hbs) _ (diff_min h (hs hbs) (hp b hbs))
  have hno : ¬ Covered h (insert a (positiveSet h q)) :=
    fun hc ↦ hn (hc.mono (insert_subset_insert a hsub))
  have hneg : normal h q a = -1 := by
    rcases anchor_choice h (hs hi) (hs hj) hu with A|A
    · exact negative_off A hex hq hb (hsub hi) (hsub hi) ha hno
    exact negative_off A hex hq hb (hsub hi) (hsub hj) ha hno
  obtain ⟨v,hv⟩ := minimum h ha hf
  have hv' := he ⟨a,ha⟩ (mem_insert_self _ _) _ hv
  obtain ⟨_,t,ht,rfl⟩ := hv
  rw [normal_in h q ha] at hneg
  linarith [h₀ _ (lift_mem h ht)]

theorem forced_hit (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hs : S ⊆ I) (hi : i ∈ S) (hj : j ∈ S) (hu : ¬ Hit h {i,j})
    (hf : Free D I (centered F k - centered F l))
    (hp : ∀ b ∈ S, Lower D I (centered F k - centered F l) b 1)
    (ha : a ∈ I) (hn : ¬ Covered h (insert a S))
    (h₀ : Lower D I (centered F k - centered F l) a 0)
    (hno : ∀ T ⊆ S, ¬ Projection.Marked D I T) : Universal D I (centered F k) a := by
  by_contra hmiss
  apply local_sign h hex hs hi hj hu hf hp ha hn _ h₀
  intro r hr hr'
  by_contra! hge
  obtain ⟨T,ht,hm⟩ := markedTriple h hex hr hge
  have hsub := ht.trans hr'
  have hat : a ∈ T := by
    by_contra hna
    exact hno _ (fun i hi ↦ (mem_insert.mp (hsub hi)).resolve_left
      (fun he ↦ hna (he ▸ hi))) hm
  have her : T.erase a ⊆ S := fun i hi ↦ (mem_insert.mp (hsub (mem_erase.mp hi).2)).resolve_left
    (mem_erase.mp hi).1
  obtain ⟨b,c,_,he⟩ := card_eq_two.mp (show (T.erase a).card = 2 by
    rw [card_erase_of_mem hat,hm.1])
  have he' := insert_erase hat
  rw [he] at her he'
  rw [← he',insert_comm a b,show ({a,c} : Finset ι) = {c,a} by ext; simp [or_comm]] at hm
  exact hmiss ((spans_diff h (no_two h hex) hf (hp b (her (by simp))) (hp c (her (by simp)))).2.2 a hm)

end GroupOptimization.TrimodularIP.Linkage
