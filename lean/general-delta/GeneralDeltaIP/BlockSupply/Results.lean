import GeneralDeltaIP.BlockSupply.Old
import GeneralDeltaIP.BlockSupply.First

/-! # Increasing the number of disjoint blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}

omit [AddCommGroup G] in
private theorem uncharge {R : ℚ} (hr : Reward L F) (hb : 0 ≤ b)
    (hs : Stock (delete L P) (charge F b) f g S T R) :
    Stock L F f g S T R :=
  ⟨(mem_delete.mp hs.mem).1, hs.primary, hs.second, hs.value.trans (charge_le hr hb _),
    hs.split, hs.good, fun i A =>
    ⟨(mem_delete.mp (hs.offers i A).1).1, (hs.offers i A).2.trans (charge_le hr hb _)⟩⟩

theorem moreBlocks : MoreBlocks := by
  intro K G _ _ d e m base old
  obtain ⟨r,E,_,base⟩ := base
  obtain ⟨n,C,hn,old⟩ := old
  let s := m*d+r
  refine ⟨scaleSize n (C+1) s, damage d m C E + E + 1, ?_, ?_⟩
  · unfold scaleSize
    positivity
  intro V _ _ L F R f g a hr hR bound hf hg ha hl
  obtain ⟨Z,M,hm,hr',large,hM,next⟩ :=
    scaleHit (e := n) (u := C+1) (r := s) hr hn hl
  let b := ((C+1:ℕ):ℚ)*M
  have hb : b = ((C:ℚ)+1)*M := by simp [b]
  have hp : 0 ≤ b := by unfold b; positivity
  have hmr : M ≤ R := by
    obtain ⟨A,hA,_,h⟩ := (next ∅ (by simp)).2 ∅ (by simp)
    have : b < F A := charge_above h
    linarith [bound _ (mem_delete.mp hA).1, mul_nonneg (Nat.cast_nonneg C) hm.le]
  obtain ⟨B,T,ht⟩ := old hr' hm hM hf hg (ha.restrict Z) large
  have hstock := ht.lower (show M-b ≤ -(C:ℚ)*M by rw [hb]; linarith)
  obtain ⟨P,hP,shrink⟩ := oldStock hr hR.le bound hm hmr hM hb hf hstock E
  obtain ⟨rr,ll⟩ := next P (by unfold s; omega)
  have cap (X) (hX : X ∈ delete L P) : charge F b X ≤ R :=
    (charge_le hr hp _).trans (bound X (mem_delete.mp hX).1)
  obtain ⟨S,U,hu⟩ := base rr hR cap (hf.fixed B) (hg.fixed B)
    (hstock.shift hr hM ha P) (ll.mono (by unfold s; omega))
  have hnew := uncharge hr hp hu
  obtain ⟨T',hs',hd⟩ := shrink S hnew.mem (mem_delete.mp hu.mem).2 hnew.value
  obtain ⟨T'',hh⟩ := hs'.extend hnew hr bound hf hd
  refine ⟨B ∪ S,T'',hh.lower ?_⟩
  push_cast
  linarith

end GroupOptimization.GeneralDeltaIP.PolyHit
