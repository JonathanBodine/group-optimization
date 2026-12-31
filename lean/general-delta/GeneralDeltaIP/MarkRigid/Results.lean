import GeneralDeltaIP.MarkThree.Results
import GeneralDeltaIP.MarkShrink.Results

/-! # Internal four-connectivity of a smallest linked frame

Exact rounding leaves a shore with at most one mark. A single mark can
be kept by linking and would span the entire shore, contradicting its
rank. A bare shore admits a proper movable replacement, using a donated
label as witness if rounding reduced the shore to a triple.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Binary Block Wing
open scoped Classical

variable {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {X : Set ι} {e : C → Fin 3 → ι}

namespace Rigidity

theorem lower (hc : ThreeConnected B) : Connected.Lower B 2 := by
  intro S left right
  have := hc.2 S
  omega

theorem marked_rank (h : Frame B e) (c : C) (sub : X ⊆ Set.range (e c)) : rk B X ≤ 2 := by
  have knows : Majorities.Knows B {e c 0,e c 1} X := by
    intro x hx zero i hi
    obtain ⟨j,rfl⟩ := sub hi
    have a := zero (e c 0) (by simp)
    have b := zero (e c 1) (by simp)
    fin_cases j
    · exact a
    · exact b
    exact (h.sums c x hx).trans (by rw [a,b,zero_add])
  have card : Nat.card ↥({e c 0,e c 1} : Set ι) = 2 := by
    rw [Nat.card_coe_set_eq]
    simp [(h.inj c).ne (by decide : (0 : Fin 3) ≠ 1)]
  exact knows.rank.trans ((Rounding.size B _).trans_eq card)

end Rigidity

theorem oneMark : OneMark := by
  intro ι C _ _ B e X h hc eq left right clean one
  obtain ⟨c,only⟩ := card_eq_one.mp one
  let Q := Set.range (e c)
  have vote (d : C) : votes (e d) X ↔ d = c := by
    have mem : d ∈ side e univ X ↔ d = c := by rw [only,mem_singleton]
    simpa only [side,mem_filter,mem_univ,true_and] using mem
  have sub : Q ⊆ X := Set.range_subset_iff.mpr fun j ↦
    (clean c (mem_univ _) j).mpr ((vote c).mpr rfl)
  have bare : Bare e (X \ Q) := by
    rintro d j ⟨hit,out⟩
    have same := (vote d).mp ((clean d (mem_univ _) j).mp hit)
    subst d
    exact out (Set.mem_range_self j)
  have bound (S : Set ι) (qs : Q ⊆ S) (sx : S ⊆ X) : 2 ≤ cutOrder B S := by
    apply Rigidity.lower hc
    · have size := Set.ncard_le_ncard qs
      rw [show Q = Set.range (e c) from rfl,Set.ncard_range_of_injective (h.inj c),
        Nat.card_fin] at size
      rw [Nat.card_coe_set_eq]
      omega
    apply (right.le.trans (Rounding.size B Xᶜ)).trans
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (Set.compl_subset_compl.mpr sx)
  obtain ⟨H,pin,holds⟩ := link B X Q 2 sub bound
  have keep := stop B e X Q H h sub pin bare (Or.inl ⟨c,Set.Subset.rfl⟩)
    (by rw [eq]; exact holds)
  exact left.not_ge (Rigidity.marked_rank h.toFrame c keep)

namespace Rigidity

theorem exclude (h : Smallest B e) (hc : ThreeConnected B)
    (eq : cutOrder B X = 2) (left : 2 < rk B X) (right : 2 < rk B Xᶜ)
    (clean : Clean e univ X) (few : (side e univ X).card ≤ 1)
    (size : 4 ≤ Nat.card X ∨ ∃ a, Witness B X a) : False := by
  by_cases one : (side e univ X).card = 1
  · exact oneMark B e X h hc eq left right clean one
  have bare : Bare e X := by
    intro c j hit
    have vote : c ∈ side e univ X :=
      mem_filter.mpr ⟨mem_univ _,(clean c (mem_univ _) j).mp hit⟩
    have := card_pos.mpr (show (side e univ X).Nonempty from ⟨c,vote⟩)
    omega
  obtain ⟨Q,H,sub,proper,pin,holds,sums⟩ :
      ∃ Q H, Q ⊆ X ∧ ¬ X ⊆ Q ∧ H ⊆ X \ Q ∧ Holds B X Q H 2 ∧
        Sums (center B H) Q (Q ∪ Xᶜ) := by
    by_cases big : 4 ≤ Nat.card X
    · exact shrinkLarge B X hc eq left big
    have := Rounding.size B X
    exact shrinkTriple B X hc eq left (by omega) (size.resolve_left big)
  have move : Movable B e X Q H := Or.inr ⟨fun c j hit ↦ bare c j (sub hit),sums⟩
  exact proper (stop B e X Q H h sub pin (fun c j hit ↦ bare c j hit.1) move
    (by rw [eq]; exact holds))

end Rigidity

theorem rigid : Rigid := by
  intro ι C _ _ B e h
  have hc := three B e h
  refine ⟨hc.1,fun X ↦ ⟨hc.2 X,fun size opp ↦ ?_⟩⟩
  by_contra! fail
  have := hc.2 X
  have eq : cutOrder B X = 2 := by omega
  have simple := simpleFrame B e h
  have left : 2 < rk B X := by
    rw [← eq]
    exact simple.rank_gap (by rw [eq]; exact size)
  have right : 2 < rk B Xᶜ := by
    rw [← eq,← cutOrder_compl B X]
    exact simple.rank_gap (by rw [cutOrder_compl,eq]; exact opp)
  obtain ⟨T,clean,order,l,r,sz,op⟩ :=
    exactRound B e X 2 h.toFrame eq left right (Rigidity.lower hc)
  have lt : 2 < rk B T := l.symm ▸ left
  have rt : 2 < rk B Tᶜ := r.symm ▸ right
  by_cases few : (side e univ T).card ≤ 1
  · exact Rigidity.exclude h hc order lt rt clean few (sz.imp_left (size.trans ·))
  have link := h.links T
  exact Rigidity.exclude h hc ((cutOrder_compl B T).trans order) rt (by simpa using lt)
    (Thinning.clean_compl clean) (by omega) (op.imp_left (opp.trans ·))

end GroupOptimization.GeneralDeltaIP.Mark
