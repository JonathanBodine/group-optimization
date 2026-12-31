import GeneralDeltaChallenges.TerminalTriple
import GeneralDeltaIP.TerminalPivot.Basic
import GeneralDeltaIP.TerminalDelete.Basic

/-! # Closing a failed cut on its hyperplane

Moving every point of the hyperplane to the second side preserves its span
and cannot increase the boundary rank. Weakness therefore gives the ranks
for this cut too. Its boundary consists of zero and the three pair sums.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q H : Submodule (ZMod 2) K}

private theorem sums (hyp : Hyper S Q H) (card : (outside S H).ncard = 3)
    (plane : rk (rim S H) = 2) : ∀ x ∈ rim S H, Sums (outside S H) x := by
  obtain ⟨a,b,c,ab,ac,bc,shape⟩ := Set.ncard_eq_three.mp card
  have ha : a ∈ outside S H := by simp [shape]
  have hb : b ∈ outside S H := by simp [shape]
  have hc : c ∈ outside S H := by simp [shape]
  have add {u v} (hu : u ∈ outside S H) (hv : v ∈ outside S H) : u+v ∈ rim S H :=
    ⟨Submodule.add_mem _ (Submodule.subset_span hu) (Submodule.subset_span hv),
      hyp.cross hv hu⟩
  have nz {u v : K} (ne : u ≠ v) : 0 ≠ u+v := by
    intro eq
    exact ne ((eq_neg_of_add_eq_zero_left eq.symm).trans (minus_eq v))
  have three : ({a+b,a+c,b+c} : Set K).ncard = 3 := by
    refine Set.ncard_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩
    · exact fun eq ↦ bc (add_left_cancel eq)
    · exact fun eq ↦ ac (add_left_cancel ((add_comm b a).trans eq))
    exact fun eq ↦ ab (add_right_cancel eq)
  have sub : ({0,a+b,a+c,b+c} : Set K) ⊆ rim S H := by
    rintro _ (rfl|rfl|rfl|rfl)
    · exact (rim S H).zero_mem
    · exact add ha hb
    · exact add ha hc
    exact add hb hc
  have count : (rim S H : Set K).ncard = 4 := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    change Fintype.card ↥(rim S H) = 4
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,show
      finrank (ZMod 2) (rim S H) = 2 from plane]
    decide
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rw [count,Set.ncard_insert_of_notMem (by simp [nz ab,nz ac,nz bc]),three])
  intro x hx
  rcases eq.symm.subset hx with rfl|rfl|rfl|rfl
  · exact ⟨a,ha,a,ha,(twice a).symm⟩
  · exact ⟨a,ha,b,hb,rfl⟩
  · exact ⟨a,ha,c,hc,rfl⟩
  exact ⟨b,hb,c,hc,rfl⟩

theorem findTriple : FindTriple := by
  intro K _ _ _ S Q X Y weak fail
  obtain ⟨bd,dim,card⟩ := weak X Y fail
  have cut := Deletion.cut Q fail.sub fail.rest
  let H := whole Y Q
  have hyp : Hyper S Q H := by
    refine ⟨le_sup_left,sup_le_sup le_rfl (Submodule.span_mono ?_),?_⟩
    · rw [fail.rest]
      exact Set.sdiff_subset
    unfold H
    omega
  have span : whole (S ∩ (H : Set K)) Q = H := by
    apply le_antisymm (sup_le hyp.public_le (Submodule.span_le.mpr Set.inter_subset_right))
    refine sup_le_sup le_rfl (Submodule.span_mono ?_)
    intro y hy
    exact ⟨by rw [fail.rest] at hy; exact hy.1,Near.member hy⟩
  have sub : outside S H ⊆ X := by
    intro x hx
    by_contra no
    exact hx.2 (Near.member (show x ∈ Y by rw [fail.rest]; exact ⟨hx.1,no⟩))
  have eq : boundary (outside S H) (S ∩ (H : Set K)) Q = rim S H := by
    rw [boundary,span,rim]
  have smaller : Fails S Q (outside S H) (S ∩ (H : Set K)) := by
    refine ⟨Set.sdiff_subset,?_,by rw [span]; exact fail.gap,?_⟩
    · ext x
      simp only [outside,Set.mem_inter_iff,Set.mem_sdiff]
      tauto
    rw [eq]
    exact (Submodule.finrank_mono (inf_le_inf (Submodule.span_mono sub) le_rfl)).trans fail.low
  obtain ⟨plane,rank,_⟩ := weak _ _ smaller
  rw [eq] at plane
  exact ⟨hyp,span,card,rank,plane,sums hyp card plane⟩

end GroupOptimization.GeneralDeltaIP.Terminal
