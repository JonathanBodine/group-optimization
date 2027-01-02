import TrimodularIP.Sites.Summand

/-! # Lemma 5.10, projection without multisite rays

The violated pair inequality separates one primitive circuit. All other
rows have zero right-hand side. This avoids enumerating all partitions
of a full integral cancellation into primitive summands.
-/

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

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

theorem levels (h : LocalData D F γ I) (hq : Cancellation D F I q) (i : I) :
    beta q = 0 ∨ beta q = 1/3 ∨ beta q = 2/3 ∨ 1 ≤ beta q := by
  obtain ⟨a,b,_,hb,_,_,_,hn,_⟩ := thirds h hq i
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with e|e|e|e
  · left;rw [e] at hb;norm_num at hb;linarith
  · right;left;rw [e] at hb;norm_num at hb;linarith
  · right;right;left;rw [e] at hb;norm_num at hb;linarith
  right;right;right;linarith [show (3:ℝ) ≤ b by exact_mod_cast e]

theorem two_thirds (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (hb : beta q = 2/3) (i : I) : coeff h q i ≤ 1/3 := by
  obtain ⟨a,b,ha,hb',hd,_,hu,_⟩ := thirds h hq i
  have : b = 2 := by exact_mod_cast (show (b:ℝ) = 2 by linarith)
  have he : (a:ℝ) ≤ 1 := by exact_mod_cast (show a ≤ 1 by omega)
  linarith

theorem zero_coeff (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (hb : beta q = 0) (i : I) : coeff h q i ≤ 0 := zero_beta hq hb _ (unit_eval h i).1.nonneg

theorem both_hit (h : LocalData D F γ I) {i j : I} (hq : Cancellation D F I q)
    (hb : beta q = 1/3) (hi : coeff h q i = 2/3) (hj : coeff h q j = 2/3) :
    Hit h {i.val,j.val} := by
  have hs : ({i.val,j.val} : Finset ι) ⊆ I := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact i.property
    exact j.property
  refine ⟨hs,q,hq,hb,fun k hk ↦ ?_⟩
  simp only [mem_insert,mem_singleton,Subtype.val_inj] at hk
  rcases hk with rfl|rfl
  · exact hi
  exact hj

theorem minimal_cover (h : LocalData D F γ I) (hq : 0 ≤ q) (hb : beta q = 1)
    (ho : realVec q ∈ orth (freeSpace D F I)) {i j : I}
    (hi : 1 ≤ coeff h q i) (hj : 1 ≤ coeff h q j) (hn : ¬ Hit h {i.val,j.val}) :
    ∃ t, Cancellation D F I t ∧ beta t = 1 ∧ ∀ k : I, coeff h q k ≤ coeff h t k := by
  let A := fun i : I ↦ rows D F *ᵥ realVec (lift h i)
  let b := rhs - A i - A j
  have he (u : Index ι κ → ℤ) :
      realVec u ⬝ᵥ b = beta u - coeff h u i - coeff h u j := by
    rw [show b = rhs - A i - A j from rfl,dotProduct_sub,dotProduct_sub];rfl
  obtain ⟨t,ht,hle,hlt⟩ := summand h hq ho b (by rw [he];linarith)
  rw [he] at hlt
  have ht' : beta t = 1 := by
    rcases levels h ht i with hz|hz|hz|hz
    · linarith [zero_coeff h ht hz i,zero_coeff h ht hz j]
    · rcases hit_values h ht hz i with e|e <;> rcases hit_values h ht hz j with f|f
      · exact (hn (both_hit h ht hz e f)).elim
      all_goals linarith
    · linarith [two_thirds h ht hz i,two_thirds h ht hz j]
    exact ((budget hle).trans_eq hb).antisymm hz
  exact ⟨t,ht,ht',residual h hle (ht'.trans hb.symm)⟩

omit [Fintype ι] in
theorem integral_charge (D : Matrix ι (Fin n) ℤ) (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, ∃ z : ℤ, a i = (z:ℝ)) (r : Fin n → ℤ) :
    ∃ z : ℤ, charge D S a (realVec r) = (z:ℝ) := by
  choose! b hb using ha
  refine ⟨∑ i ∈ S, b i * (D *ᵥ r) i,?_⟩
  rw [charge_eval,← realVec_mulVec]
  push_cast
  exact sum_congr rfl fun i hi ↦ by rw [hb i hi];rfl

/-- **Projection without multisite rays (Lemma 5.10)**. -/
theorem local_cover (h : LocalData D F γ I) (hs : S ⊆ I) (hm : NoMulti D I S)
    (hi : i ∈ S) (hj : j ∈ S) (hn : ¬ Single D F I {i,j})
    (hp : UnitForm D F P) (hf : Free D I P) (hl : Lower D I P i 1)
    (hl' : Lower D I P j 1) :
    ∃ t, Cancellation D F I t ∧ beta t = 1 ∧
      ∀ k : I, k.val ∈ S → ∀ a, UnitMin D I P k a → a ≤ coeff h t k := by
  choose! a ha using fun k (hk : k ∈ S) ↦ minimum h (hs hk) hf
  have ha' (k) (hk : k ∈ S) : ∃ z : ℤ, a k = (z:ℝ) := by
    obtain ⟨r,_,he⟩ := (ha k hk).2
    rw [← he];exact unit_integral h hp r
  obtain ⟨q,hq,hb,ho,he⟩ := realize_on h hs hm (unit_realized hp) hf a
    (fun i hi ↦ (ha i hi).1) (fun r _ ↦ by
      obtain ⟨z,hz⟩ := unit_integral h hp r
      obtain ⟨t,ht⟩ := integral_charge D S a ha' r
      exact ⟨z-t,by rw [hz,ht,Int.cast_sub]⟩)
  have hlb (k) (hk : k ∈ S) (hlo : Lower D I P k 1) : 1 ≤ coeff h q ⟨k,hs hk⟩ := by
    obtain ⟨r,hr,hr'⟩ := (ha k hk).2
    rw [he _ hk]
    exact (hlo _ (lift_mem h hr)).trans_eq hr'
  obtain ⟨t,ht,ht',hdom⟩ := minimal_cover h hq hb ho (hlb i hi hl) (hlb j hj hl')
    (fun H ↦ hn (hit_single h H))
  refine ⟨t,ht,ht',fun k hk b hm ↦ ?_⟩
  obtain ⟨r,hr,hr'⟩ := (ha k hk).2
  exact (hm.1 _ (lift_mem h hr)).trans ((hr'.trans (he k hk).symm).trans_le (hdom _))

end Projection
end GroupOptimization.TrimodularIP.Sites
