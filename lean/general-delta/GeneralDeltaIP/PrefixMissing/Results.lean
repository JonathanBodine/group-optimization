import GeneralDeltaChallenges.PrefixRepeated
import Mathlib.Combinatorics.Pigeonhole

/-! # Repeating a normalized triple of corrections at separated gaps -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Finset Relations
open scoped Classical

private theorem spacedFiber {n : ℕ} {C : Type} [Fintype C]
    (B : Set (Fin n)) (f : Fin n → C) (big : Fintype.card C * 20 < B.ncard) :
    ∃ (v : Fin 11 → Fin n) (a : C), spaced v ∧ ∀ i, v i ∈ B ∧ f (v i) = a := by
  rw [Set.ncard_eq_toFinset_card',← card_univ] at big
  obtain ⟨a,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) big
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  let e := S.orderEmbOfFin num
  let even := fun i : Fin 11 ↦ (⟨2*i.val,by omega⟩ : Fin 21)
  refine ⟨fun i ↦ e (even i),a,?_,?_⟩
  · intro i j lt
    let t : Fin 21 := ⟨2*i.val+1,by omega⟩
    have left : (e (even i)).val < (e t).val := e.strictMono (Nat.lt_succ_self _)
    have right : (e t).val < (e (even j)).val := e.strictMono (by
      simp only [Fin.lt_def,t,even]
      omega)
    exact lt_of_le_of_lt (Nat.succ_le_of_lt left) right
  · intro i
    obtain ⟨mem,eq⟩ := mem_filter.mp (sub (S.orderEmbOfFin_mem num (even i)))
    exact ⟨Set.mem_toFinset.mp mem,eq⟩

theorem missingOf (middle : Central) : Missing := by
  rintro n k A fam flip ⟨B,size,prefixes⟩
  choose y mem ok using prefixes
  let cut (i : Fin n) (d : Fin 3) : Fin (n+2) := ⟨i.val+d.val,by omega⟩
  let f (i : Fin n) (d : Fin 3) : B × ZMod 2 :=
    (⟨y (cut i d),mem (cut i d)⟩,y (cut i d) i.castSucc)
  have bound : Fintype.card (Fin 3 → B × ZMod 2) * 20 ≤ exceptions k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,mul_comm,exceptions]
    gcongr
  by_contra! many
  obtain ⟨v,a,space,hit⟩ := spacedFiber _ f (bound.trans_lt many)
  let T (d : Fin 3) : Bits (Fin (n+1)) := fun j ↦ (a d).1.val j + (a d).2
  have sample : Sample A v T := by
    refine ⟨space,?_,?_⟩
    · intro i d
      unfold T
      rw [← congrFun (hit i).2 d]
      exact (by decide : ∀ x : ZMod 2, x + x = 0) _
    · intro i d
      unfold row T
      rw [← congrFun (hit i).2 d]
      simpa only [cut,f,Pi.add_apply,add_assoc] using! flip _ (ok (cut (v i) d))
        (y (cut (v i) d) (v i).castSucc)
  exact (hit 5).1 (middle A v T fam sample)

end GroupOptimization.GeneralDeltaIP.PrefixTest
