import GeneralDeltaIP.MarkPool.Family

/-! # Saturating the common shore

A weighted sum of the mark count and the boundary slack bounds all
enlargements. A violation of the protection inequality reduces slack
enough to pay for every newly gained mark.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Selection

open Finset
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool} {s : ℕ} {Q : Finset C}
  {Y S : Set ι}

def threshold (s : ℕ) := 2 * (allowance s + 3*s + 2) + s * (allowance s + 1) + allowance s

structure Base (G : Ends ι V) (e : C → Fin 3 → ι) (s : ℕ) (Q : Finset C) (Y : Set ι) : Prop where
  clean : Clean e univ Y
  contains : Q ⊆ marks e Y
  small : (marks e Y).card ≤ allowance s
  width_le : width G Y ≤ allowance s
  full : ∀ S, Y ⊆ S → Clean e univ S → minority e S → width G S ≤ width G Y → S = Y
  protect : Protected G e s 2 Y (marks e Y)ᶜ

def cost (s m w : ℕ) := m + s * (w - 2*m)

theorem cost_le {m n w v j : ℕ} (pos : 1 ≤ s) (js : j ≤ s) (gain : m + j ≤ n) (le : 2*n ≤ v)
    (cheap : v ≤ w ∨ v < w + 2*j) : cost s n v ≤ cost s m w := by
  by_cases h : n ≤ m
  · have eq : n = m := by omega
    unfold cost
    rw [eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have dec : v - 2*n + 1 + (n - (m + j)) ≤ w - 2*m := by omega
  have mul := Nat.mul_le_mul_left s dec
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at mul
  have := Nat.le_mul_of_pos_left (n - (m+j)) pos
  unfold cost
  omega

variable [Fintype ι] [Fintype V]

theorem base (net : Network G cog e a) (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (small : Q.card < s) : ∃ Y, Base G e s Q Y := by
  let valid := fun S ↦ Clean e univ S ∧ minority e S ∧ Q ⊆ marks e S ∧
    cost s (marks e S).card (width G S) ≤ s + s*s
  let choices := univ.filter valid
  have ne : choices.Nonempty := by
    obtain ⟨U,whole,eq,bound⟩ := start net Q
    refine ⟨U,mem_filter.mpr ⟨mem_univ _,whole,?_,eq.ge,?_⟩⟩
    · change 2 * (marks e U).card ≤ _
      rw [eq]
      unfold threshold at large
      omega
    unfold cost
    rw [eq]
    exact Nat.add_le_add small.le (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Y,hy,maximal⟩ := choices.exists_max_image Set.ncard ne
  obtain ⟨whole,minor,sub,paid⟩ := (mem_filter.mp hy).2
  have lo := count net minor
  have paid' := paid
  unfold cost at paid'
  have := Nat.le_mul_of_pos_left (width G Y - 2 * (marks e Y).card) (show 0 < s by omega)
  have room : 2 * (s + s*s) ≤ allowance s := by unfold allowance; nlinarith
  have stop (S) (inc : Y ⊆ S) (ok : Clean e univ S) (few : minority e S)
      (j : ℕ) (js : j ≤ s) (gain : (marks e Y).card + j ≤ (marks e S).card)
      (cheap : width G S ≤ width G Y ∨ width G S < width G Y + 2*j) : S = Y := by
    have le := (cost_le (by omega) js gain (count net few) cheap).trans paid
    exact (Set.eq_of_subset_of_ncard_le inc (maximal S (mem_filter.mpr
      ⟨mem_univ _,ok,few,sub.trans (mono e inc),le⟩))).symm
  refine ⟨Y,whole,sub,by omega,by omega,?_,?_⟩
  · intro S inc ok few le
    exact stop S inc ok few 0 (Nat.zero_le _) (card_le_card (mono e inc)) (.inl le)
  intro S inc ok few j js hit
  have gain : (marks e Y).card + j ≤ (marks e S).card := by
    have eq : (marks e Y)ᶜ ∩ side e univ S = marks e S \ marks e Y := by
      ext c; simp [marks]; tauto
    rw [eq] at hit
    have := card_sdiff_add_card_eq_card (mono e inc)
    omega
  by_contra! fail
  have eq := stop S inc ok few j js gain (.inr fail)
  rw [eq] at gain fail
  omega

end GroupOptimization.GeneralDeltaIP.Mark.Selection
