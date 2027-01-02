import TrimodularIP.Caps.Ramsey

/-! # A uniform finite bound for a homogeneous family of triples -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Finset Function
open scoped Classical

variable {ι : Type} {S T U : Finset ι} {m : ℕ}

/-- All three-element subsets have the stated property. -/
def AllThree (f : Finset ι → Prop) (S : Finset ι) : Prop :=
  ∀ T ⊆ S, T.card = 3 → f T

theorem AllThree.insert {f : Finset ι → Prop} {x : ι} (hs : AllThree f S)
    (hf : ∀ T ⊆ S, T.card = 2 → f (insert x T)) : AllThree f (insert x S) := by
  intro T ht hc
  by_cases hx : x ∈ T
  · have hh : T.erase x ⊆ S := by
      intro i hi
      obtain ⟨hn,hi⟩ := mem_erase.mp hi
      exact (mem_insert.mp (ht hi)).resolve_left hn
    have hh' := hf _ hh (by rw [card_erase_of_mem hx,hc])
    rwa [insert_erase hx] at hh'
  refine hs _ (fun i hi ↦ ?_) hc
  exact (mem_insert.mp (ht hi)).resolve_left fun h ↦ hx (h ▸ hi)

def tripleSize : ℕ → ℕ
  | 0 => 0
  | m+1 => Caps.fanSize 2 (2 * (tripleSize m + 1) + 1) + 1

theorem keep_tail (f : Finset ι → Prop) (hs : tripleSize (m+1) < S.card) :
    ∃ x ∈ S, ∃ T ⊆ S.erase x, tripleSize m < T.card ∧
      ∃ b : Bool, ∀ U ⊆ T, U.card = 2 → decide (f (insert x U)) = b := by
  rw [tripleSize] at hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨p,b,hp,hT,hc⟩ := Caps.homogeneous (m := tripleSize m + 1)
    (S := S.erase x) (fun i j ↦ decide (f {x,i,j})) (by
      rw [card_erase_of_mem hx,Fintype.card_bool];omega)
  refine ⟨x,hx,univ.image p,?_,?_,b,?_⟩
  · exact image_subset_iff.mpr fun i _ ↦ hT i
  · rw [card_image_of_injective _ hp,card_univ,Fintype.card_fin]
    omega
  intro U hu h2
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
  obtain ⟨a,_,rfl⟩ := mem_image.mp (hu (mem_insert_self _ _))
  obtain ⟨b',_,rfl⟩ := mem_image.mp (hu (mem_insert_of_mem (mem_singleton_self j)))
  rcases lt_or_gt_of_ne (mt (congrArg p) hij) with h|h
  · exact hc _ _ h
  rw [show ({p a,p b'} : Finset ι) = {p b',p a} by rw [pair_comm]]
  exact hc _ _ h

theorem split_triples (f : Finset ι → Prop) (hs : tripleSize m < S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, m ≤ A.card + B.card ∧
      AllThree f A ∧ AllThree (fun T ↦ ¬ f T) B := by
  induction m generalizing S with
  | zero =>
    refine ⟨∅,empty_subset _,∅,empty_subset _,Nat.zero_le _,?_,?_⟩ <;>
      intro T ht hc <;> simp [subset_empty.mp ht] at hc
  | succ m ih =>
    obtain ⟨x,hx,U,hu,hc,b,hb⟩ := keep_tail f hs
    obtain ⟨A,ha,B,hb',hl,hA,hB⟩ := ih hc
    have h₁ := ha.trans hu
    have h₂ := hb'.trans hu
    have h₃ := h₁.trans (erase_subset x S)
    have h₄ := h₂.trans (erase_subset x S)
    cases b
    · have hn : x ∉ B := fun h ↦ notMem_erase _ _ (h₂ h)
      exact ⟨A,h₃,insert x B,insert_subset hx h₄,by rw [card_insert_of_notMem hn];omega,
        hA,hB.insert (fun T ht h2 ↦ by simpa using hb T (ht.trans hb') h2)⟩
    have hn : x ∉ A := fun h ↦ notMem_erase _ _ (h₁ h)
    exact ⟨insert x A,insert_subset hx h₃,B,h₄,by rw [card_insert_of_notMem hn];omega,
      hA.insert (fun T ht h2 ↦ by simpa using hb T (ht.trans ha) h2),hB⟩

def ramseyBound (m : ℕ) := tripleSize (2*m)

theorem homogeneous (f : Finset ι → Prop) (hs : ramseyBound m < S.card) :
    ∃ T ⊆ S, T.card = m ∧ (AllThree f T ∨ AllThree (fun U ↦ ¬ f U) T) := by
  obtain ⟨A,hA,B,hB,hl,ha,hb⟩ := split_triples f hs
  by_cases hh : m ≤ A.card
  · obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hh
    exact ⟨T,ht.trans hA,hc,.inl (fun V hv ↦ ha V (hv.trans ht))⟩
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show m ≤ B.card by omega)
  exact ⟨T,ht.trans hB,hc,.inr (fun V hv ↦ hb V (hv.trans ht))⟩

end GroupOptimization.TrimodularIP.Obstruction
