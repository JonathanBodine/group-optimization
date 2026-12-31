import GeneralDeltaIP.MarkPool.Base

/-! # One extension per outside mark

Failure of the three-vertex charge supplies a witness. Its intersection
with the common shore pays for every old mark in the witness. The union
therefore gains precisely one mark and costs two additional vertices.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Selection

open Finset Thinning
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool} {s : ℕ} {Q : Finset C}
  {Y S T : Set ι} {c : C}

structure Extension (G : Ends ι V) (e : C → Fin 3 → ι) (Y : Set ι) (c : C) (S : Set ι) :
    Prop where
  sub : Y ⊆ S
  clean : Clean e univ S
  single : marks e S \ marks e Y = {c}
  total : width G S = width G Y + 2

theorem Base.gain (h : Base G e s Q Y) (sub : Y ⊆ S) (clean : Clean e univ S)
    (few : minority e S) {j : ℕ} (js : j ≤ s) (le : j ≤ (marks e S \ marks e Y).card) :
    width G Y + 2*j ≤ width G S := by
  apply h.protect S sub clean few j js
  rwa [show (marks e Y)ᶜ ∩ side e univ S = marks e S \ marks e Y by ext; simp [marks]; tauto]

theorem join (hs : Clean e univ S) (ht : Clean e univ T) :
    marks e (S ∪ T) = marks e S ∪ marks e T := (clean_union hs ht).2

variable [Fintype ι] [Fintype V]

theorem extension (net : Network G cog e a) (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (h : Base G e s Q Y) (small : Q.card < s) (good : Good G e Q)
    (maximal : ∀ c ∉ Q, ¬ Good G e (insert c Q)) (hc : c ∈ (marks e Y)ᶜ) :
    ∃ S, Extension G e Y c S := by
  have out := mem_compl.mp hc
  obtain ⟨S,clean,few,hit,cheap⟩ := violated good (maximal c (fun hq ↦ out (h.contains hq)))
  have inter : width G (Y ∩ S) ≥ 3 * (Q ∩ marks e S).card := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (good _ (clean_inter h.clean clean) (down few Set.inter_subset_right))
    intro d hd
    obtain ⟨q,m⟩ := mem_inter.mp hd
    refine mem_inter.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have all (j) : e d j ∈ Y ∩ S :=
      ⟨(h.clean d (mem_univ _) j).mpr (mem_filter.mp (h.contains q)).2,
       (clean d (mem_univ _) j).mpr (mem_filter.mp m).2⟩
    exact .inl ⟨all 0,all 1⟩
  have upper : width G (Y ∪ S) ≤ width G Y + 2 := by
    have := boundaryLaws G Y S
    omega
  have ok := (clean_union h.clean clean).1
  have minor : minority e (Y ∪ S) := by
    change 2 * (marks e (Y ∪ S)).card ≤ _
    rw [join h.clean clean]
    have := card_union_le (marks e Y) (marks e S)
    have := h.small
    have := count net few
    have := card_le_card (show Q ∩ marks e S ⊆ Q from inter_subset_left)
    unfold threshold at large
    omega
  have mem : c ∈ marks e (Y ∪ S) \ marks e Y :=
    mem_sdiff.mpr ⟨mono e Set.subset_union_right hit,out⟩
  have pos := card_pos.mpr ⟨_,mem⟩
  have lo := h.gain Set.subset_union_left ok minor (j := 1) (by omega) pos
  have one : (marks e (Y ∪ S) \ marks e Y).card ≤ 1 := by
    by_contra! two
    have := h.gain Set.subset_union_left ok minor (j := 2) (by omega) two
    omega
  refine ⟨_,Set.subset_union_left,ok,?_,le_antisymm upper lo⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem) (by simpa)).symm

end GroupOptimization.GeneralDeltaIP.Mark.Selection
