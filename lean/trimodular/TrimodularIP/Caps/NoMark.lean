import TrimodularIP.Caps.Score

/-! # A joint pair of columns excludes marked triples (Claim 7.H) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}


omit [Fintype ι] in
theorem heavyJoint (ht : T ⊆ I) (hi : i ∈ T) (hk : k ∈ I) (hk' : k ∉ T)
    (he : Over D I x (heavySites T k)) (hv : Corner D I x)
    (hu : Over D I y (bit {k})) (hb : Below D y x)
    (heq : ∀ z, Below D z x → ∀ j ∈ T, position D j z = position D i z) :
    Joint D ![y,x - (4:ℝ) • y] := by
  have hik : i ≠ k := by rintro rfl;exact hk' hi
  have hyk : position D k y = 1 := by rw [position_apply,hu _ hk];simp [bit]
  have hyi : position D i y = 0 := by rw [position_apply,hu _ (ht hi)];simp [bit,hik]
  have hxk : position D k x = 4 := by rw [position_apply,he _ hk];simp [heavySites,bit,hk']
  have hxi : position D i x = 1 := by rw [position_apply,he _ (ht hi)];simp [heavySites,bit,hi,hik]
  refine ⟨![k,i],?_,?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [hyk,hyi,hxk,hxi]
  intro z hz hp
  have hb' : Below D z x := by
    intro j hj
    apply hz
    intro a
    fin_cases a <;> simp [hj,hb _ hj]
  apply hv z _ hb'
  refine mem_kernel.mpr fun j hj ↦ ?_
  by_cases hjk : j = k
  · subst j; exact hp 0
  by_cases hj' : j ∈ T
  · exact (heq z hb' j hj').trans (hp 1)
  exact hb' j (by rw [position_apply,he _ hj];simp [heavySites,bit,hjk,hj'])

theorem markedConflict (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hm : Marked D I T) (ht : T ⊆ I) (hk : k ∈ I) (hk' : k ∉ T)
    (fr : Free D I (centered F r)) (fs : Free D I (centered F s))
    (hr : Through D F I r k) (hs : Through D F I s k)
    (hr' : ∀ i ∈ T, Through D F I r i) (hs' : ∀ i ∈ T, ¬ Through D F I s i)
    (ha : ∀ i ∈ T, ¬ Marked D I (insert k (T.erase i))) : False := by
  obtain ⟨x,y,hn,he,hv,hy,hb,ho,hp⟩ := heavyOptimalIntegral h hk fr fs hr hs
    (fun j _ ↦ heavyNN T k j) (by
      intro j _
      refine ⟨(if j ∈ T then 1 else 0) + (if j = k then 4 else 0), ?_⟩
      simp [heavySites,bit]) (heavyLarge ht hm.1 hk')
  have adm (i) (hi : i ∈ T) : Admissible D I (centered F r) (insert k (T.erase i)) := by
    refine ⟨insert_subset hk ((erase_subset _ _).trans ht),fun j hj ↦ ?_,fun U hu hm' ↦ ?_⟩
    · rcases mem_insert.mp hj with rfl|hj'
      · exact hr
      exact hr' _ (mem_erase.mp hj').2
    have heq := eq_of_subset_of_card_le hu (by
      have hc := card_insert_le k (T.erase i)
      rw [card_erase_of_mem hi,hm.1] at hc
      rw [hm'.1];omega)
    exact ha _ hi (heq ▸ hm')
  have val (i) (hi : i ∈ T) := heavyThree h hx fr ho hn he ht hm hk hk' hi (adm i hi)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by rw [hm.1];norm_num)
  have hj := heavyJoint ht hi hk hk' he hv (liftFiber h hy).2 hb
    (fun z hz j hj ↦ by linarith only [(val i hi).2 _ hz,(val j hj).2 _ hz])
  have h1 := (val i hi).1
  have h2 := heavyOne h hx fs hp hn he ht hm.1 hk hk' hs hs'
  have h3 := universalLift hr hy
  have h4 := universalLift hs hy
  have bd := centeredMinor h.rows hj ![r,s] ![0,1]
  norm_num [Matrix.det_fin_two,h1,h2,h3,h4] at bd

end GroupOptimization.TrimodularIP.Caps
