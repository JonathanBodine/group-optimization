import GeneralDeltaChallenges.TerminalFour
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Even words on the active terminals

Restriction to active coordinates preserves rank. If every pair occurs,
the pairs with a fixed endpoint already span the whole even space.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Binary Function Finset Module
open scoped Classical

theorem finrank_even (M : Type) [Fintype M] [Nonempty M] :
    finrank (ZMod 2) (even M) + 1 = Fintype.card M := by
  obtain ⟨a⟩ := ‹Nonempty M›
  let p := parity (Set.univ : Set M)
  have full : LinearMap.range p = ⊤ := by
    apply top_unique
    intro t _
    exact ⟨Pi.single a t,by simp [p,parity_single]⟩
  have eq := p.finrank_range_add_finrank_ker
  rw [full,finrank_top,finrank_self,add_comm] at eq
  exact eq.trans (finrank_pi (R := ZMod 2) (ι := M))

theorem even_le_of_pairs {M : Type} [Fintype M] [Nonempty M] {U : Space M}
    (pairs : ∀ a b, pair a b ∈ U) : even M ≤ U := by
  obtain ⟨a⟩ := ‹Nonempty M›
  intro x hx
  have zero : ∑ m, x m = 0 := by
    have h : parity Set.univ x = 0 := LinearMap.mem_ker.mp hx
    simpa [parity] using h
  have eq : ∑ m, x m • pair m a = x := by
    simp only [pair,smul_add,sum_add_distrib,← sum_smul,zero,zero_smul,add_zero]
    funext j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · simp
    intro m _ ne
    rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
  exact eq ▸ U.sum_mem fun m _ ↦ U.smul_mem _ (pairs m a)

theorem fourActive : FourActive := by
  intro M _ H sub rank pairs
  have ne : H ≠ ⊥ := by
    intro eq
    rw [eq,finrank_bot] at rank
    contradiction
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nx
  have : Nonempty ↥(liveBits H) := ⟨⟨a,x,hx,ha⟩⟩
  let f := restrictCoords (ZMod 2) (liveBits H)
  have inj : Injective (f.domRestrict H) := by
    intro u v eq
    apply Subtype.ext
    funext m
    by_cases hm : m ∈ liveBits H
    · exact congrFun eq ⟨m,hm⟩
    have zero (y : H) : y.val m = 0 := by_contra fun nz ↦ hm ⟨y,y.property,nz⟩
    rw [zero,zero]
  have full : H.map f = even ↥(liveBits H) := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      apply LinearMap.mem_ker.mpr
      have zero : parity Set.univ y = 0 := LinearMap.mem_ker.mp (sub hy)
      have eq : ∑ i, f y i = ∑ m, y m := by
        refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
        intro m hm
        exact by_contra fun nz ↦ hm ⟨⟨m,y,hy,nz⟩,rfl⟩
      change parity Set.univ (f y) = 0
      simpa [parity,eq] using zero
    apply even_le_of_pairs
    intro i j
    refine ⟨_,pairs _ i.property _ j.property,?_⟩
    funext m
    simp [f,pair,Pi.single_apply,Subtype.ext_iff]
  refine ⟨?_,full⟩
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict,full,rank] at dim
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_even,dim]

end GroupOptimization.GeneralDeltaIP.Terminal
