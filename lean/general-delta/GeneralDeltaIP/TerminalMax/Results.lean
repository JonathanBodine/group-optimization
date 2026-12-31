import GeneralDeltaIP.TerminalMax.Basic
import GeneralDeltaIP.TerminalFive.Results

/-! # Adding five boundary points preserves the order condition

If two boundary dimensions occur on the left, restoring the maximal
side gives a cut of order at most three. Its left side must span by
maximality. The remaining right space then equals the public space.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

namespace Maximal

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q B P R : Submodule (ZMod 2) K}

theorem restore_left (st : Strong S Q) (cut : MaxCut S X Y Q B)
    (sub : Q ≤ R) (cover : ∀ x ∈ Y, x ∈ P ∨ x ∈ R)
    (small : rk P + rk R ≤ rk (whole Y Q) + 2) (proper : rk R < rk (whole Y Q))
    (two : 2 ≤ rk (P ⊓ B)) : rk R + rk (P ⊓ B) ≤ 5 := by
  let L := X ∪ (Y \ (R : Set K))
  have ys : Y ⊆ S := by rw [cut.rest]; exact Set.sdiff_subset
  have ls : L ⊆ S := Set.union_subset cut.sub (Set.sdiff_subset.trans ys)
  have left : lin L ≤ lin X ⊔ P := by
    apply Submodule.span_le.mpr
    rintro x (hx | hx)
    · exact Submodule.mem_sup_left (Submodule.subset_span hx)
    exact Submodule.mem_sup_right ((cover _ hx.1).resolve_right hx.2)
  have right : whole (S \ L) Q ≤ R := by
    refine sup_le sub (Submodule.span_le.mpr ?_)
    intro x hx
    have hy : x ∈ Y := by
      rw [cut.rest]
      exact ⟨hx.1, fun h ↦ hx.2 (.inl h)⟩
    exact by_contra fun no ↦ hx.2 (.inr ⟨hy,no⟩)
  have bound := join cut P
  have total := balance cut
  have a := mono left
  have b := mono right
  have c := mono (show whole Y Q ≤ whole S Q from sup_le_sup le_rfl (Submodule.span_mono ys))
  have full : lin L = whole S Q := by
    by_contra no
    have gap : whole (S \ L) Q ≠ whole S Q :=
      fun eq ↦ (show rk (whole (S \ L) Q) < rk (whole S Q) by omega).ne (congrArg rk eq)
    have low : 3 ≤ rk (boundary L (S \ L) Q) := st L ls gap
    have h := Deletion.cut Q ls (show S \ L = _ from rfl)
    have split : Split S L (S \ L) Q (boundary L (S \ L) Q) :=
      ⟨ls,rfl,rfl,show rk (boundary L (S \ L) Q) = 3 by omega,no,gap⟩
    have back := cut.maximal _ _ _ split Set.subset_union_left
    apply proper.not_ge
    refine mono (sup_le sub (Submodule.span_le.mpr ?_))
    intro y hy
    by_contra out
    have hx := back (.inr ⟨hy,out⟩)
    rw [cut.rest] at hy
    exact hy.2 hx
  rw [full] at a
  omega

end Maximal

theorem fiveStrong : FiveStrong := by
  intro K _ _ _ S X Y Q B w d floor st cut hw nw choice U sub gap
  by_contra! low
  let V := (Y ∪ five B w d) \ U
  let P := lin U
  let R := whole V Q
  have total : whole (Y ∪ five B w d) Q = whole Y Q := by
    refine le_antisymm (sup_le le_sup_left (Submodule.span_le.mpr ?_))
      (sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left))
    rintro x (hx | hx)
    · exact Near.member hx
    exact (show B ≤ whole Y Q from cut.meet.le.trans inf_le_right) hx.1
  have qr : Q ≤ R := le_sup_left
  have rle : R ≤ whole Y Q :=
    (show R ≤ whole (Y ∪ five B w d) Q from
      sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset)).trans total.le
  have proper : rk R < rk (whole Y Q) := by
    by_contra! ge
    exact gap ((Submodule.eq_of_le_of_finrank_le rle ge).trans total.symm)
  have cover (x) (hx : x ∈ Y ∪ five B w d) : x ∈ P ∨ x ∈ R := by
    by_cases hit : x ∈ U
    · exact .inl (Submodule.subset_span hit)
    exact .inr (Near.member (show x ∈ V from ⟨hx,hit⟩))
  have cy (x) (hx : x ∈ Y) := cover x (.inl hx)
  have small : rk P + rk R ≤ rk (whole Y Q) + 2 := by
    have h := Deletion.cut Q sub (show V = _ from rfl)
    rw [total] at h
    change rk (boundary U V Q) < 3 at low
    change rk (lin U) + rk (whole V Q) ≤ _
    omega
  have bounds := Maximal.restore_left st cut qr cy small proper
  have high := floor.trans (Maximal.mono qr)
  have pn : P ⊓ B ≠ B := by
    intro eq
    rw [eq, show rk B = 3 from cut.rank] at bounds
    omega
  have rn := Maximal.restore_right st cut qr cy small proper
  have fiveCover : five B w d ⊆ (↑(P ⊓ B) : Set K) ∪ (↑(R ⊓ B) : Set K) := by
    intro x hx
    exact (cover x (.inr hx)).imp (fun h ↦ ⟨h,hx.1⟩) (fun h ↦ ⟨h,hx.1⟩)
  obtain ⟨pr,rr,_,wr,_,dr⟩ := splitFive B w d cut.rank hw nw
    choice.1 choice.2.1 choice.2.2.1 _ _ inf_le_right inf_le_right pn rn fiveCover
  have rlow := bounds pr.ge
  have eq : Q = R := Submodule.eq_of_le_of_finrank_le qr (show rk R ≤ rk Q by omega)
  have bq := choice.2.2.2.2 (R ⊓ B) inf_le_right rr wr dr (inf_le_left.trans eq.ge)
  exact rn (inf_eq_right.mpr (bq.trans qr))

end GroupOptimization.GeneralDeltaIP.Terminal
