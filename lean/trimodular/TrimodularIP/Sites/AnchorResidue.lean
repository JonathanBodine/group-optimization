import TrimodularIP.Sites.AnchorGrid

/-! # The displacement character at a height-one vertex -/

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

def Slope (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (a : ι ⊕ κ) (s : ℤ) : Form n := (3*(s:ℝ)) • row (stacked D F a)

def Oriented (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v : Fin n → ℝ) (a : ι ⊕ κ) (s : ℤ) :=
  (read D F v a = 1/3 ∧ s = 1) ∨ (read D F v a = 2/3 ∧ s = -1)

variable {s : ℤ}

omit [Fintype ι] [Fintype κ] in
theorem slope_eval (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (a : ι ⊕ κ)
    (s : ℤ) (d : Fin n → ℝ) :
    Slope D F a s d = 3 * (s:ℝ) * (stacked D F *ᵥ d) a := rfl

omit [Fintype ι] [Fintype κ] in
theorem Oriented.interior (ha : Oriented D F v a s) : 0 < read D F v a ∧ read D F v a < 1 := by
  rcases ha with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num

theorem oriented_exists (h : LocalData D F γ I) (hc : Chart D F γ v 3)
    (hw : wt D I v = 1) : ∃ a s, Oriented D F v a s := by
  obtain ⟨a,ha|ha⟩ := anchor_loose h hc hw
  · exact ⟨a,1,.inl ⟨ha,rfl⟩⟩
  exact ⟨a,-1,.inr ⟨ha,rfl⟩⟩

theorem slope_integral (hc : Chart D F γ v 3) (hd : LatticeStep (T D F v d))
    (a : ι ⊕ κ) (s : ℤ) : ∃ m : ℤ, Slope D F a s d = m := by
  obtain ⟨k,hk⟩ := hc.steps _ hd a
  norm_num at hk
  refine ⟨s*k,?_⟩
  rw [slope_eval,Int.cast_mul,← hk];ring

theorem slope_bound (hc : Chart D F γ v 3) (ha : Oriented D F v a s)
    (hz : Circuit (T D F v).range z) (hd : T D F v d = realVec z) :
    |Slope D F a s d| ≤ 3 := by
  have hb := hc.one_bound hz hd a
  rw [slope_eval,abs_mul]
  rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num <;> linarith

omit [Fintype ι] [Fintype κ] in
theorem target_step (h : MassRows D F γ) (hr : TargetResidue γ r) (v : Fin n → ℝ) :
    LatticeStep (T D F v (realVec r-v)) := by
  choose k hk using integral_read h hr
  refine ⟨fun i ↦ if read D F v i = 0 then k i else if read D F v i = 1 then 1-k i else 0,?_⟩
  ext i
  have he : (stacked D F *ᵥ (realVec r-v)) i = (k i:ℝ) - read D F v i := by
    rw [← hk];simp [Positive.read,mulVec_sub]
  rw [T_eval,he,realVec_apply,inward]
  split_ifs <;> simp_all

theorem step_plus (hc : Chart D F γ v 3) (ha : Oriented D F v a s)
    (hd : LatticeStep (T D F v d)) {k : ℤ} (hk : Slope D F a s d = 3*(k:ℝ)-1) :
    ∃ u, realVec u = v+d ∧ TargetResidue γ u := by
  refine hc.test d hd a ha.interior.1 ha.interior.2 ?_
  rw [Positive.read_add]
  rw [slope_eval] at hk
  rcases ha with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact ⟨k,by norm_num at hk;linarith⟩
  exact ⟨1-k,by norm_num at hk;push_cast;linarith⟩

theorem step_neutral (h : LocalData D F γ I) (hc : Chart D F γ v 3)
    (ha : Oriented D F v a s) (hd : LatticeStep (T D F v d))
    {k : ℤ} (hk : Slope D F a s d = 3*(k:ℝ)) :
    ∃ t : ℤ, wt D I d = 3 * (t:ℝ) := by
  obtain ⟨_,_,r,g⟩ := physical_exists h.rows
  have ht : LatticeStep (T D F v (realVec r - v + d)) := by
    obtain ⟨q,hq⟩ := target_step h.rows g.origin v
    obtain ⟨t,ht⟩ := hd
    exact ⟨q+t,by rw [realVecAdd,hq,ht,map_add]⟩
  have he : v + (realVec r - v + d) = realVec r + d := by abel
  have hi : ∃ m : ℤ, read D F (v + (realVec r - v + d)) a = m := by
    obtain ⟨u,hu⟩ := integral_read h.rows g.origin a
    rw [he,Positive.read_add,hu]
    rw [slope_eval] at hk
    rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨u+k,by norm_num at hk;push_cast;linarith⟩
    exact ⟨u-k,by norm_num at hk;push_cast;linarith⟩
  obtain ⟨u,hu,htr⟩ := hc.test _ ht a ha.interior.1 ha.interior.2 hi
  obtain ⟨b,hb⟩ := wt_target h htr
  obtain ⟨c,hc⟩ := wt_target h g.origin
  rw [hu,he,map_add] at hb
  exact ⟨b-c,by push_cast;linarith⟩

theorem step_character (h : LocalData D F γ I) (hc : Chart D F γ v 3)
    (hw : wt D I v = 1) (ha : Oriented D F v a s) (hd : LatticeStep (T D F v d)) :
    ∃ t : ℤ, wt D I d + Slope D F a s d = 3 * (t:ℝ) := by
  obtain ⟨m,hm⟩ := slope_integral hc hd a s
  rcases (show (3:ℤ) ∣ m ∨ (3:ℤ) ∣ m+1 ∨ (3:ℤ) ∣ 1-m by omega) with ⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩
  · rw [hk] at hm
    push_cast at hm
    obtain ⟨t,ht⟩ := step_neutral h hc ha hd hm
    exact ⟨t+k,by push_cast;linarith⟩
  · have h' : Slope D F a s d = 3*(k:ℝ)-1 := by rw [hm];exact_mod_cast (by omega : m = 3*k-1)
    obtain ⟨u,hu,hr⟩ := step_plus hc ha hd h'
    obtain ⟨t,ht⟩ := wt_target h hr
    rw [hu,map_add,hw] at ht
    exact ⟨t+k,by push_cast;linarith⟩
  have hn : LatticeStep (T D F v (-d)) := by
    obtain ⟨q,hq⟩ := hd
    exact ⟨-q,by rw [map_neg,← hq];ext;simp⟩
  have h' : Slope D F a s (-d) = 3*(k:ℝ)-1 := by
    rw [map_neg,hm];exact_mod_cast (by omega : -m = 3*k-1)
  obtain ⟨u,hu,hr⟩ := step_plus hc ha hn h'
  obtain ⟨t,ht⟩ := wt_target h hr
  rw [hu,map_add,map_neg,hw] at ht
  rw [map_neg] at h'
  exact ⟨-(t+k),by push_cast;linarith⟩

end Projection
end GroupOptimization.TrimodularIP.Sites
