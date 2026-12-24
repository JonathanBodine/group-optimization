import TrimodularIP.Sites.Maximal

/-! # Lemma 5.9(a), unlinked partners -/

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

theorem Failure.partners (H : Failure h p l U) (A : Anchors h p l)
    (hex : Excludes D F γ) (hp : Hit h {p}) (hm : Misses h p U)
    (hu : 2 ≤ U.card) (hc : Covered h (insert p U)) : False := by
  obtain ⟨v,y,b,c,B,he⟩ := H.boundary A hex (Or.inr ⟨rfl,hm⟩)
  have hw := H.weight A hex B
  have hx := B.total A H.leaves.sub
  obtain ⟨_,q,hq,hb,hq'⟩ := (hit_def _ _).mp hp
  have hg := hq' _ (mem_singleton_self _)
  have hl := A.hit_miss hq hb hg
  have hz : ∑ i ∈ U, normal h q i = (U.card:ℝ) * (-1/3) := by
    rw [sum_congr rfl (fun _ hi ↦ misses_value A H.leaves.sub hm hq hb hg hi),sum_const,
      nsmul_eq_mul]
  have ht := he q hq (by rw [dot_point,hg,hl,hb];norm_num)
    (by rw [movement_dot,hg,hl,hz];ring)
  rw [spread_dot,hg,hl,hz] at ht
  have hc' := (abs_le.mp B.right).1
  have hcard : (U.card:ℝ) < 3 := by linarith
  have hcard' : U.card < 3 := by exact_mod_cast hcard
  have h2 : U.card = 2 := by omega
  rw [h2] at ht hx
  norm_num at ht hx
  have eb : b = 2/3 := by linarith
  have ec : c = -2/3 := by linarith
  obtain ⟨z,hz,hd,hn⟩ := B.tangent.witness
  have hstep := half h B.chart ((over_wt B.vertex).trans (weight_point A.left A.right))
    hz hd hn hw
  obtain ⟨_,t,ht,hbt,he⟩ := (covered_def _ _).mp hc
  have hscore : ∑ i ∈ U, normal h t i = 2 := by
    rw [sum_congr rfl (fun i hi ↦ he i (mem_insert_of_mem hi)),sum_const,nsmul_eq_mul,h2]
    norm_num
  have hle := (feasible_iff h (realMat D *ᵥ (v + (1/2:ℝ) • y))).mp
    ⟨_,hstep,fun _ _ ↦ rfl⟩ t ht
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,
    over_dot h B.vertex,over_dot h B.sites,dot_point,spread_dot,
    he p (mem_insert_self _ _),hscore,hbt,eb,ec] at hle
  linarith

theorem single_cover (h : LocalData D F γ I) (hp : p ∈ I) : Covered h {p} := by
  let a : Index ι κ := (.inl p,true)
  have he : realVec (atom a) ∈ orth (freeSpace D F I) := by
    rintro _ ⟨x,hx,rfl⟩
    change reading D F (atom a) x = 0
    rw [atom_read]
    exact mem_kernel.mp hx _ hp
  obtain ⟨t,ht,hle,hn⟩ := summand h (atom_nn _) he (-rhs) (by
    rw [dotProduct_neg];change -beta (atom a) < 0;rw [atom_beta];norm_num [a,rhs])
  have ho (i) (hi : i ≠ a) : t i = 0 := by
    refine le_antisymm ?_ (ht.2 i)
    exact (hle i).trans (by simp [atom,hi])
  have hb : t a = 1 := (binary h ht a).resolve_left fun e ↦ ht.1.elementary.ne (by
    ext i
    by_cases hi : i = a
    · simp [hi,e]
    simp [ho i hi])
  have eq : t = atom a := by
    ext i
    by_cases hi : i = a
    · simp [atom,hi,hb]
    simp [atom,hi,ho i hi]
  subst t
  have h1 : normal h (atom a) p = 1 := by
    rw [normal_in h _ hp,coeff,atom_read]
    exact ((unit_eval h _).2 p hp).trans (ite_eq_left rfl)
  exact (covered_def _ _).mpr ⟨singleton_subset_iff.mpr hp,_,ht,atom_beta a,by simpa using h1⟩

theorem partners (h : LocalData D F γ I) (hex : Excludes D F γ) (hp : Hit h {p})
    (hs : S ⊆ I) (hm : Misses h p S)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Covered h {p,i,j}) :
    Covered h (insert p S) := by
  by_contra hn
  have hi : p ∈ I := hp.1 (mem_singleton_self _)
  have hnp : p ∉ S := fun e ↦ hm _ e (by simpa using hp)
  let Q := S.powerset.filter fun U ↦ ¬ Covered h (insert p U)
  obtain ⟨R,hR,hmin⟩ := exists_min_image Q Finset.card
    (show Q.Nonempty from ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hn⟩⟩)
  have hr := mem_powerset.mp (mem_filter.mp hR).1
  have hf := (mem_filter.mp hR).2
  have proper (U) (hu : U ⊂ R) : Covered h (insert p U) := by
    by_contra h'
    exact (card_lt_card hu).not_ge
      (hmin U (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans hr),h'⟩))
  have hne : R.Nonempty := by
    by_contra! e
    exact hf (by rw [e];exact single_cover h hi)
  obtain ⟨l,hl⟩ := hne
  have hnl : ¬ Hit h {p,l} := hm l (hr hl)
  have A : Anchors h p l := ⟨hi,hs (hr hl),hnl,fun _ ↦ hp⟩
  let U := R.erase l
  have hu := erase_ssubset hl
  have hU : U ⊆ S := hu.1.trans hr
  have H : Failure h p l U := by
    refine ⟨⟨hU.trans hs,fun e ↦ hnp (hU e),notMem_erase _ _⟩,?_,fun T ht ↦ ?_⟩
    · simpa [anchors,U,insert_erase hl] using hf
    apply proper
    refine ⟨insert_subset hl (ht.1.trans hu.1),fun hsub ↦ ht.2 ?_⟩
    intro i hi
    exact (mem_insert.mp (hsub (hu.1 hi))).resolve_left (mem_erase.mp hi).1
  obtain ⟨i,hii⟩ := H.nonempty A hex
  have hc' : 2 ≤ U.card := by
    by_contra! he
    have hi' := card_pos.mpr (show U.Nonempty from ⟨_,hii⟩)
    obtain ⟨j,hj⟩ := card_eq_one.mp (show U.card = 1 by omega)
    have hj' : j ∈ U := by rw [hj];simp
    apply H.miss
    rw [hj]
    exact hc l (hr hl) j (hU hj') (Ne.symm (mem_erase.mp hj').1)
  exact H.partners A hex hp (fun i h ↦ hm i (hU h)) hc' (proper U hu)

end Projection
end GroupOptimization.TrimodularIP.Sites
