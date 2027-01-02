import TrimodularIP.Linkage.Occurrence

/-! # Every positive summand of a large cover is a free centered row -/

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

variable {q t : Index ι κ → ℤ}

structure LargeCover (h : LocalData D F γ I) (μ : Fin n → ℝ)
    (S : Finset ι) (q : Index ι κ → ℤ) : Prop where
  global : Global h μ
  heavy : 2 < wt D I μ
  maximal : MaxCover h I S
  pair : ContainsPair h S
  big : largeBound < S.card
  cancel : Cancellation D F I q
  budget : beta q = 1
  set : ∀ i : I, i.val ∈ S → coeff h q i = 1

namespace LargeCover
variable (L : LargeCover h μ S q)
include L

theorem peel (ht : 0 ≤ t) (hle : t ≤ q) (hb : 0 < beta t) :
    ∃ (u : Index ι κ → ℤ) (k : κ), 0 ≤ u ∧ u ≤ q ∧ Free D I (centered F k) ∧
      beta t = 1/3 + beta u ∧ ∀ x, reading D F t x = centered F k x + reading D F u x := by
  have hpos : ∃ a, 0 < t a ∧ 0 < rhs a := by
    by_contra! hn
    apply hb.not_ge
    apply sum_nonpos
    intro a _
    rcases (show 0 ≤ t a from ht a).eq_or_lt with e|e
    · simp [← e]
    exact mul_nonpos_of_nonneg_of_nonpos (by simpa using e.le) (hn a e)
  obtain ⟨a,ha,hs⟩ := hpos
  have hat : atom a ≤ t := by
    intro i
    by_cases hi : i = a
    · subst i;simp [atom];omega
    simpa [atom,hi] using (show 0 ≤ t i from ht i)
  have hq := sub_nonneg.mpr (hat.trans hle)
  have he (x) : slack D F q x = slack D F (atom a) x + slack D F (q - atom a) x := by
    have ha' : q = atom a + (q - atom a) := by abel
    nth_rw 1 [ha']
    rw [slack,slack,slack,beta_add,read_add]
    ring
  have hlt : beta (atom a) < 2/3 := lt_of_not_ge fun hge ↦ L.big.not_ge
    (sub_budget_bound L.global L.heavy L.maximal L.pair L.cancel L.budget L.set hq he hge)
  rw [atom_beta] at hlt
  rcases a with ⟨i|k,b⟩ <;> cases b <;> norm_num [rhs] at hs <;> norm_num [rhs] at hlt
  let a : Index ι κ := (.inr k,false)
  have hf := upper_free L.global L.heavy L.maximal L.pair L.big L.cancel L.budget L.set hq he
  have heq : t = atom a + (t - atom a) := by abel
  refine ⟨_,k,sub_nonneg.mpr hat,(sub_le_self _ (atom_nn a)).trans hle,hf,?_,fun x ↦ ?_⟩
  · nth_rw 1 [heq]
    rw [beta_add,atom_beta]
    rfl
  nth_rw 1 [heq]
  rw [read_add,atom_read,Projection.eval]
  rfl

theorem triple_free :
    ∃ k l m, Free D I (centered F k) ∧ Free D I (centered F l) ∧ Free D I (centered F m) ∧
      Free D I (triple F k l m) ∧ ∀ i ∈ S, Lower D I (triple F k l m) i 1 := by
  obtain ⟨t,k,ht,hle,hk,hb,he⟩ := L.peel L.cancel.2 le_rfl (by rw [L.budget];norm_num)
  obtain ⟨u,l,hu,hle',hl,hb',he'⟩ := L.peel ht hle (by linarith [L.budget])
  obtain ⟨v,m,hv,_,hm,hb'',he''⟩ := L.peel hu hle' (by linarith [L.budget])
  have hd : Dominates D F q (triple F k l m) := by
    intro x hx
    rw [he,he',he'']
    simp only [triple,LinearMap.add_apply]
    linarith [lower_only F hv (by linarith [L.budget]) hx]
  exact ⟨k,l,m,hk,hl,hm,dom_free L.cancel hd,fun i hi ↦
    (L.set ⟨i,L.maximal.1 hi⟩ hi) ▸ dom_lower h L.cancel hd ⟨i,L.maximal.1 hi⟩⟩

end LargeCover

end GroupOptimization.TrimodularIP.Linkage
