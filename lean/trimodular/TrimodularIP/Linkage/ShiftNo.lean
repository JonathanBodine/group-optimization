import TrimodularIP.Linkage.Sign

/-! # Triples in the second chart -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


variable {ι' κ' : Type} [Fintype ι'] [Fintype κ] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'}
  {s : SitesMap D F D' F' (thirdStep r) I I'}


theorem corresponding {v : Fin n → ℝ} (s : SitesMap D F D' F' v I I') (hs : S ⊆ I) :
    ∃ S', s.Correspond S S' ∧ S.card = S'.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, SitesMap.Correspond.empty s,rfl⟩
  | @insert a S hn ih =>
    obtain ⟨S',hc,he⟩ := ih ((subset_insert _ _).trans hs)
    let u : I := ⟨a,hs (mem_insert_self _ _)⟩
    have hno : (s.e u).val ∉ S' := mt (hc.2.2 u).mp hn
    refine ⟨insert (s.e u).val S',?_,by rw [card_insert_of_notMem hn,card_insert_of_notMem hno,he]⟩
    simpa [u] using (SitesMap.Correspond.single s u).union hc

theorem shifted_no (h : LocalData D F γ I) (hex : Excludes D F γ)
    (h' : LocalData D' F' γ' I')
    {S' : Finset ι'} (hc : s.Correspond S S')
    {k' l' : κ'} (hv : (centered F k - centered F l) (thirdStep r) = 0)
    (he : ∀ z, (centered F' k' - centered F' l') z = (centered F k - centered F l) (s.L z))
    (hf : Free D I (centered F k - centered F l))
    (hp : ∀ b ∈ S, Lower D I (centered F k - centered F l) b 1)
    (hno : ∀ T ⊆ S, ¬ Projection.Marked D I T) :
    ∀ T' ⊆ S', ¬ Projection.Marked D' I' T' := by
  rintro T' ht' ⟨h₃,q,hq,heq⟩
  obtain ⟨T,ht,hn⟩ := corresponding s.inverse (ht'.trans hc.2.1)
  have hs : T ⊆ S := by
    intro b hb
    have e := ht.symm.2.2 ⟨b,ht.2.1 hb⟩
    exact (hc.2.2 _).mp (ht' (e.mpr hb))
  have hm : NoMulti D I S := Admissible.noMulti (P := centered F k)
    ⟨hc.1,fun _ hi ↦ diff_universal h (hp _ hi),hno⟩ h hex
  have ht0 : s.Correspond T T' := ht.symm
  have hbound : 3 ≤ (centered F' k' - centered F' l') (realVec q) := by
    refine (ht0.values hv he 3).mp ?_ _ ((ray_fiber h' hq ht.1).mpr heq)
    intro y hy
    obtain ⟨v,hv,u,hu,rfl⟩ := (minkowski h ht.2.1
      (fun _ hr ha ↦ hm _ hr (ha.trans hs))).mp hy
    have hle := sum_le_sum (s := T) fun i hi ↦ hp _ (hs hi) _ (hull_subset h i (hu i hi))
    rw [sum_const,← hn,h₃] at hle
    norm_num only [nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hle
    rw [map_add,map_sum]
    exact le_add_of_nonneg_of_le (hf _ hv) hle
  change 3 ≤ -(F' *ᵥ realVec q) k' - -(F' *ᵥ realVec q) l' at hbound
  linarith [abs_le.mp (h'.rows.loose_le hq k'),abs_le.mp (h'.rows.loose_le hq l')]

theorem shifted_hit (h : LocalData D F γ I) (hex : Excludes D F γ)
    (h' : LocalData D' F' γ' I') (hex' : Excludes D' F' γ')
    (hs : S ⊆ I) (i j : I) (hi : i.val ∈ S) (hj : j.val ∈ S) (hu : ¬ Hit h {i.val,j.val})
    (hf : Free D I (centered F k - centered F l))
    (hp : ∀ b ∈ S, Lower D I (centered F k - centered F l) b 1)
    (a : I) (hn : ¬ Covered h (insert a.val S))
    (h₀ : Lower D I (centered F k - centered F l) a.val 0)
    (hno : ∀ T ⊆ S, ¬ Projection.Marked D I T)
    {k' l' : κ'} (hv : (centered F k - centered F l) (thirdStep r) = 0)
    (he : ∀ z, (centered F' k' - centered F' l') z = (centered F k - centered F l) (s.L z)) :
    Universal D' I' (centered F' k') (s.e a).val := by
  obtain ⟨S',hc,_⟩ := corresponding s hs
  have hpair := ((SitesMap.Correspond.single s i).union (SitesMap.Correspond.single s j)).hit h h'
  have hins := ((SitesMap.Correspond.single s a).union hc).covered h h'
  simp only [singleton_union] at hpair hins
  refine forced_hit h' hex' hc.2.1 ((hc.2.2 i).mpr hi) ((hc.2.2 j).mpr hj)
    (mt hpair.mpr hu) ((s.free hv he).mp hf) ?_ (s.e a).property (mt hins.mpr hn)
    ((s.lower hv he a 0).mp h₀) (shifted_no h hex h' hc hv he hf hp hno)
  intro b hb
  obtain ⟨t,ht⟩ := s.e.surjective (⟨b,hc.2.1 hb⟩ : I')
  have ht' : (s.e t).val = b := congrArg Subtype.val ht
  rw [← ht'] at hb ⊢
  exact (s.lower hv he t 1).mp (hp _ ((hc.2.2 t).mp hb))

end GroupOptimization.TrimodularIP.Linkage
