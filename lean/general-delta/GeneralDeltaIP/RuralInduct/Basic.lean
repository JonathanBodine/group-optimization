import GeneralDeltaChallenges.RuralInduct

/-! # Elimination in the reduced graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem inductOf (rotate : Rotate) (remove : Remove) (drop : Drop)
    (choose : Choose) (twoEnds : TwoEnds) (smaller : Smaller) : Induct := by
  intro E V _ _ a b P rules
  suffices aux : ∀ d : ℕ, ∀ {n : ℕ} (H : Set E) (A : Set V) (p : Fin n → V),
      H.ncard + n = d → Fit a b H A p → P H p from
    fun {_} _ _ _ fit ↦ aux _ _ _ _ rfl fit
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n H A p size fit
    rcases H.eq_empty_or_nonempty with rfl | live
    · exact rules.blank p fit.inj
    by_cases plain : simple a b H
    · have large := twoEnds a b H A p fit plain live
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' large
      by_cases all : Set.range p ⊆ vertices a b H
      · obtain ⟨i,w,m,q,e,eq,row,child⟩ := choose a b H A p fit plain all
        apply rules.rotate p H i
        rw [eq]
        exact rules.stitch q w H e row child.inj
          (ih _ ((smaller (n := n) a b H q e row).trans_eq size) _ _ _ rfl child)
      obtain ⟨_,⟨i,rfl⟩,off⟩ := Set.not_subset.mp all
      obtain ⟨inj,same,flat⟩ := rotate a b H A p i fit.inj fit.flat
      have now : Fit a b H A (rot p i) :=
        ⟨fit.inside,inj,same.symm ▸ fit.rim,same.symm ▸ fit.four,flat⟩
      have first : rot p i 0 = p i := by simp [rot]
      have eq : Fin.cons (p i) (Fin.tail (rot p i)) = rot p i := by
        rw [← first,Fin.cons_self_tail]
      rw [← eq] at now
      obtain ⟨miss,less⟩ := drop a b H A _ _ now off
      apply rules.rotate p H i
      rw [← eq]
      exact rules.isolated _ _ _ off miss (ih _ (by omega : H.ncard + (n+1) < d) _ _ _ rfl less)
    obtain ⟨e,he,same,child⟩ := remove a b H A p fit plain
    have lt : (H \ {e}).ncard < H.ncard := Set.ncard_lt_ncard
      ⟨Set.sdiff_subset,fun h ↦ (h he).2 rfl⟩
    have prev := ih _ (by omega : (H \ {e}).ncard+n < d) _ _ _ rfl child
    have restored := rules.extra p (H \ {e}) e (by simp) same prev
    rwa [Set.insert_sdiff_singleton,Set.insert_eq_of_mem he] at restored

end GroupOptimization.GeneralDeltaIP.Rural
