import TrimodularIP.Sites.Failure

/-! # Lemma 5.8(b),(d), omitted coefficients and extensions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

theorem failure_exists (L : Leaves I p l U) (hf : ¬ Covered h (anchors p l U)) :
    ∃ S ⊆ U, Failure h p l S := by
  let T := U.powerset.filter fun V ↦ ¬ Covered h (anchors p l V)
  obtain ⟨S,hS,hm⟩ := exists_min_image T Finset.card
    (show T.Nonempty from ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hf⟩⟩)
  obtain ⟨hs,hc⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  refine ⟨S,hs',L.subset hs',hc,fun R hr ↦ ?_⟩
  by_contra h'
  exact (card_lt_card hr).not_ge (hm R
    (mem_filter.mpr ⟨mem_powerset.mpr (hr.1.trans hs'),h'⟩))

theorem Failure.nonempty (H : Failure h p l U) (A : Anchors h p l)
    (hex : Excludes D F γ) : U.Nonempty := by
  by_contra! hn
  apply H.miss
  simpa [anchors,hn] using A.cover hex

theorem Failure.omit_bound (H : Failure h p l U) (A : Anchors h p l)
    {b c : ℝ} (B : Boundary h p l U v y b c)
    (hi : i ∈ U) (hq : Cancellation D F I q) (hb : beta q = 1)
    (he : ∀ j ∈ anchors p l (U.erase i), normal h q j = 1) :
    wt D I y ≤ 1 - normal h q i := by
  have hle := B.cover hq hb (he _ (by simp [anchors])) (he _ (by simp [anchors]))
  have hv (j) (hj : j ∈ U.erase i) : normal h q j = 1 :=
    he j (by simp [anchors,hj])
  rw [← add_sum_erase _ _ hi,sum_congr rfl hv,sum_const,nsmul_eq_mul,mul_one,
    card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one] at hle
  rw [B.total A H.leaves.sub]
  linarith

theorem Failure.omitted (H : Failure h p l U) (A : Anchors h p l) (hex : Excludes D F γ)
    (hi : i ∈ U) (hq : Cancellation D F I q) (hb : beta q = 1)
    (he : ∀ j ∈ anchors p l (U.erase i), normal h q j = 1) :
    normal h q i = -1 := by
  obtain ⟨v,y,b,c,B,_⟩ := H.boundary A hex (Or.inl rfl)
  linarith [H.omit_bound A B hi hq hb he,B.height,(abs_le.mp (normal_bound h hq i)).1]

theorem Failure.weight (H : Failure h p l U) (A : Anchors h p l) (hex : Excludes D F γ)
    {b c : ℝ} (B : Boundary h p l U v y b c) : wt D I y = 2 := by
  obtain ⟨i,hi⟩ := H.nonempty A hex
  obtain ⟨_,q,hq,hb,he⟩ := (covered_def _ _).mp (H.proper _ (erase_ssubset hi))
  linarith [H.omit_bound A B hi hq hb he,B.height,(abs_le.mp (normal_bound h hq i)).1]

theorem Failure.not_hit (H : Failure h p l U) (A : Anchors h p l) (hex : Excludes D F γ) :
    ¬ Hit h (insert p U) := by
  intro hh
  obtain ⟨_,q,hq,hb,he⟩ := (hit_def _ _).mp hh
  have hp := he p (mem_insert_self _ _)
  have hl := A.hit_miss hq hb hp
  obtain ⟨v,y,b,c,B,_⟩ := H.boundary A hex (Or.inl rfl)
  have ht := B.tangent.admitted h B.chart B.vertex q hq (by
    rw [dot_point,hp,hl,hb];norm_num)
  rw [over_dot h B.sites,spread_dot,hp,hl,
    sum_congr rfl (fun i hi ↦ he i (mem_insert_of_mem hi)),sum_const,nsmul_eq_mul] at ht
  linarith [B.height,B.total A H.leaves.sub,(abs_le.mp B.right).2]

omit [Fintype ι] in
theorem erase_leaves (hs : S ⊆ I) (p l : ι) :
    Leaves I p l ((S.erase p).erase l) :=
  ⟨(erase_subset _ _).trans ((erase_subset _ _).trans hs),
   fun hp ↦ notMem_erase _ _ (mem_erase.mp hp).2,notMem_erase _ _⟩

omit [Fintype ι] in
theorem anchors_erase (p l : ι) (S : Finset ι) :
    insert l S ⊆ anchors p l ((S.erase p).erase l) := by
  intro i hi
  simp only [anchors,mem_insert,mem_erase] at hi ⊢
  tauto

theorem Anchors.extend (A : Anchors h p l) (hex : Excludes D F γ) (hh : Hit h S)
    (hp : p ∈ S) : Covered h (insert l S) := by
  by_contra hn
  obtain ⟨U,hU,H⟩ := failure_exists (erase_leaves hh.1 p l)
    (fun hc ↦ hn (hc.mono (anchors_erase _ _ _)))
  exact H.not_hit A hex (hh.mono (insert_subset hp
    (hU.trans ((erase_subset _ _).trans (erase_subset _ _)))))

end Projection
end GroupOptimization.TrimodularIP.Sites
