import TrimodularIP.Linkage.Crossing

/-! # Lemma 6.6(b), a simultaneous minimizing selection yields a crossing -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem Pattern.step (ht : Pattern D F I x y z d e k l m) (h : LocalData D F γ I)
    {q : κ} (hx : centered F q x = 2/3) (hy : centered F q y = 2/3) :
    ∃ w, Turn D I z w ∧ centered F q w = -1 ∧
      ((centered F k w = -1) ∨ centered F l w = -1) := by
  rcases ht.decreases h hx hy with he|he
  · exact ⟨_,ht.neighbor.first,he.1,.inl ht.kd⟩
  exact ⟨_,ht.neighbor.second,he.2,.inr ht.le⟩

theorem empty_miss (h : LocalData D F γ I) (hx : x ∈ Lifts D I i)
    (hp : P = triple F k l m) (he : P x = -1) : centered F k x = -1/3 := by
  rw [hp] at he
  simp only [triple,LinearMap.add_apply] at he
  rcases lift_value h hx k with e|e <;> rcases lift_value h hx l with f|f <;>
    rcases lift_value h hx m with g|g <;> linarith

variable {p : Fin 3 → ι} {u : Fin 3 → Fin n → ℝ} {q a' b' : κ}

theorem force_ray (h : LocalData D F γ I) (hu : Selected D I p u Q)
    (hn : NoMulti D I (univ.image p)) (ho : Obstruction D F I Q)
    (h₁ : Lower D I Q (p 0) 1) (h₂ : Lower D I Q (p 2) 1)
    (hq : Q = triple F q a' b') (hx : centered F q (u 0) = 2/3)
    (hy : centered F q (u 2) = 2/3) (he : centered F q (u 1) = -1/3)
    (ht : Turn D I (∑ t, u t) d) (hd : centered F q d = -1)
    (hl : centered F k d = -1) (hm : centered F k (u 2) = -1/3) :
    0 ≤ realMat D *ᵥ d := by
  by_contra hb
  obtain ⟨v,hv⟩ := hu.1.jump h hn ht hb
  have hv₁ := hv.fixed h (show centered F q d < 0 by linarith) he
  have hv₂ := hv.fixed h (show centered F k d < 0 by linarith) hm
  have hv₀ : v 0 ≠ u 0 := by
    obtain ⟨t,hh⟩ := hv.changed
    fin_cases t
    · exact hh
    · exact (hh hv₁).elim
    exact (hh hv₂).elim
  apply hv.block (s := 0) (t := 2) h ht (by decide) ho h₁ h₂ hq hx hy hd hv₀ hv₂
  obtain ⟨r,hr,hr'⟩ := hv.finish.lifts 0
  exact hu.2.2 0 _ (hr' ▸ lift_mem h hr)

theorem adjacent_b (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hp : P = triple F k l m) (hq : Q = triple F q a' b')
    (h₀ : Lower D I P (p 0) 1) (h₁ : Lower D I P (p 1) 1)
    (h₂ : UnitMin D I P (p 2) (-1))
    (g₀ : Lower D I Q (p 0) 1) (g₁ : UnitMin D I Q (p 1) (-1))
    (g₂ : Lower D I Q (p 2) 1) (hs : ¬ Single D F I {p 0,p 2})
    (hn : ¬ Projection.Marked D I (univ.image p))
    (hu : Simultaneous D I p u P) (hv : Selected D I p u Q) :
    ∃ d, Crossing D F I (p 1) (p 2) (u 1) (u 2) d := by
  have hf := hv.1
  have hi := hf.inside
  have hne := hf.distinct.ne (by decide : (0 : Fin 3) ≠ 2)
  have hm := small ho.noTwo (le_trans card_image_le (by simp)) hn
  obtain ⟨c,hg,hc⟩ := hu.2
  have hz := hf.sum_nonneg h univ
  have hcorner := (hc.optimal h hm).corner hg hz
  have hx := hu.1.best 0
  have hy := hu.1.best 2
  obtain ⟨k,l,m,hp,hk,hl⟩ := ordered h hx.1 hp (h₀ _ (hx.mem h))
  obtain ⟨d,e,ht,_,_⟩ := find_pattern h ho (hi 0) (hi 2) hne h₀ hp hx.1 hy.1
    (hf.below h 0) (hf.below h 2) hk hl (hx.value h (ho.min h hp (hi 0) h₀))
    (hy.value h h₂) hcorner hz (hu.1.optimal h hm)
  have pair := hu.pair h ho.noTwo (by decide : (0 : Fin 3) ≠ 1)
  have hk' := (masks h ho (hi 0) (hi 1) h₀ h₁ hp pair).2.2.1.mp hk
  have hl' := (masks h ho (hi 0) (hi 1) h₀ h₁ (hp.trans (triple.swap _ _ _ _)) pair).2.2.1.mp hl
  have ho' : Obstruction D F I Q := ⟨ho.noTwo,hv.2.1,p 0,hi 0,p 2,hi 2,hne,g₀,g₂,hs⟩
  obtain ⟨q,a,b,hq,hqx,hqy⟩ := shared_summand h hx.1 hy.1 hq
    (g₀ _ (hx.mem h)) (g₂ _ (hy.mem h))
  have hq' := empty_miss h (hf.lifts 1) hq ((hv.best 1).value h g₁)
  obtain ⟨w,hw,hqw,hw'⟩ := ht.step h hqx hqy
  have hex : ∃ k, centered F k (u 1) = 2/3 ∧ centered F k (u 2) = -1/3 ∧ centered F k w = -1 :=
    hw'.elim (fun e ↦ ⟨_,hk',ht.ky,e⟩) (fun e ↦ ⟨_,hl',ht.ly,e⟩)
  obtain ⟨j,hj,hj',hj''⟩ := hex
  have hn' := force_ray h hv hm ho' g₀ g₂ hq hqx hqy hq' hw hqw hj'' hj'
  refine ⟨w,⟨c,hg,hc.2.1,hc.best 1,hc.best 2⟩,hw.restrict ?_ hn',hn',
    ⟨_,hj,hj',hj''⟩,⟨_,hqy,hq',hqw⟩⟩
  intro i hi
  rw [map_add,hf.below h _ i hi,hf.below h _ i hi,zero_add]

end GroupOptimization.TrimodularIP.Linkage
