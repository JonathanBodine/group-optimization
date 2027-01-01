import GeneralDeltaIP.Paper3.TutteDetour

/-!
# Seven labels suffice for a minimal signing obstruction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}


theorem two_steps {S : Set J} (h : Linked B S a b) (ne : a ≠ b)
    (ends : ∀ j ∈ S, B a j ≠ 0 ∨ B b j ≠ 0) :
    ∃ c ∈ S, ∃ d ∈ S, ∃ x, B a c ≠ 0 ∧ B x c ≠ 0 ∧ B x d ≠ 0 ∧ B b d ≠ 0 := by
  let R := insert a {x | ∃ c ∈ S, B a c ≠ 0 ∧ B x c ≠ 0}
  by_cases short : b ∈ R
  · obtain ⟨c,hc,ac,bc⟩ := (Set.mem_insert_iff.mp short).resolve_left ne.symm
    exact ⟨c,hc,c,hc,b,ac,bc,bc,bc⟩
  obtain ⟨d,hd,x,hx,xd,y,hy,yd⟩ := crossing h (Set.mem_insert _ _) short
  have zero : ¬ B a d ≠ 0 := fun ad ↦ hy (Set.mem_insert_of_mem _ ⟨d,hd,ad,yd⟩)
  have bd := (ends d hd).resolve_left zero
  have xa : x ≠ a := by rintro rfl; contradiction
  obtain ⟨c,hc,ac,xc⟩ := (Set.mem_insert_iff.mp hx).resolve_left xa
  exact ⟨c,hc,d,hd,x,ac,xc,xd,bd⟩

theorem Fault.size [Fintype I] [Fintype J] (h : Fault A e f a b)
    (safe : Safe (red A)) : Fintype.card I + Fintype.card J ≤ 7 := by
  obtain ⟨c,hc,d,hd,x,ac,xc,xd,bd⟩ :=
    two_steps h.linked h.distinct (fun j m ↦ h.ends safe m)
  have rows : Set.univ ⊆ ({a,b,x} : Set I) := by
    intro y _
    by_contra off
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at off
    apply h.remove_row safe (Ne.symm off.1) (Ne.symm off.2.1)
    intro p hp
    exact (hp c hc ⟨a,Ne.symm off.1⟩ ac ⟨x,(Ne.symm off.2.2)⟩ xc).trans (hp d hd ⟨x,Ne.symm off.2.2⟩ xd ⟨b,Ne.symm off.2.1⟩ bd)
  have cols : Set.univ ⊆ ({e,f,c,d} : Set J) := by
    intro y _
    by_contra off
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at off
    apply h.remove_column safe (d := y) ⟨off.1,off.2.1⟩
    intro p hp
    exact (hp c ⟨hc,(Ne.symm off.2.2.1)⟩ _ ac _ xc).trans
      (hp d ⟨hd,(Ne.symm off.2.2.2)⟩ _ xd _ bd)
  have i := Set.ncard_le_ncard rows
  have j := Set.ncard_le_ncard cols
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at i j
  have := Set.ncard_insert_le a {b,x}
  have := Set.ncard_insert_le b {x}
  have := Set.ncard_insert_le e {f,c,d}
  have := Set.ncard_insert_le f {c,d}
  have := Set.ncard_insert_le c {d}
  simp only [Set.ncard_singleton] at *
  omega

theorem tiny [Fintype I] [Fintype J] (safe : Safe B) (bad : ¬ Signable B) :
    Fintype.card I + Fintype.card J ≤ 7 := by
  rcases le_total (Fintype.card I) (Fintype.card J) with wide|tall
  · obtain ⟨_,_,_,_,_,good,h⟩ := expose wide safe bad
    exact h.size good
  obtain ⟨_,_,_,_,_,good,h⟩ := expose tall safe.flip (fun ht ↦ bad ht.flip)
  rw [Nat.add_comm]
  exact h.size good

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
