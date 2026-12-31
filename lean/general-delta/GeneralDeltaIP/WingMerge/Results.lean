import GeneralDeltaIP.WingMerge.Triple
import GeneralDeltaIP.WingCut.Results

/-! # Improving either small lifted shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

variable [Fintype ι] [Fintype C]

theorem System.enlarge {A : Set R} (ex : Exposure)
    (h3 : ThreeConnected U) (sys : System U P p I)
    (h0 : P ∅) (hx : P X) (hs : Whole p X) (ha : Active U X)
    (hg : PrivateGain U I X) (hr : Simplifies (center U I) R)
    (hm : 4 ≤ Nat.card A) (hl : ∀ k ∈ A, Reads (center U I) X (LinearMap.proj k.val)) :
    ∃ q : ι → C, ∃ J, System U P q J ∧ Nat.card I < Nat.card J := by
  rcases lt_or_ge (Nat.card X) 4 with hn | hn
  · have he : Nat.card X = 3 := by have := ha.1; omega
    obtain ⟨i,hi,hk,showX,h1⟩ := triple_supply h3 ha he hg hr hm hl
    exact ⟨_,_,sys.merge h0 hx hs ha hk showX (Or.inr ⟨he,h1⟩) hi,merge_gain hg hk⟩
  obtain ⟨J,hj,hk,hfull⟩ := ex U X h3 ha hn
  have hle : center U (mergePins I X J) ≤ center U J := fun _ hy ↦
    ⟨hy.1,LinearMap.mem_ker.mpr (funext fun j ↦ congrFun (LinearMap.mem_ker.mp hy.2)
      ⟨j,Or.inl ⟨hj j.property,j.property⟩⟩)⟩
  have hsum := hfull.sums.subspace hle
  have hne : 0 < X.ncard := by rw [← Nat.card_coe_set_eq]; omega
  obtain ⟨i,hi⟩ := (Set.ncard_pos X.toFinite).mp hne
  exact ⟨_,_,sys.merge h0 hx hs ha hk hsum.anywhere (Or.inl hsum) hi,merge_gain hg hk⟩

theorem System.improve {A : Set R} (ex : Exposure) (h3 : ThreeConnected U)
    (t : Flag.Tangle U 2 P) (sys : System U P p I)
    (hr : Simplifies (center U I) R)
    (hs : Whole p X) (hg : PrivateGain U I X) (hg' : PrivateGain U I Xᶜ)
    (hd : Determines (center U I) A X) (he : Determines (center U I) Aᶜ Xᶜ)
    (ht : cutOrder (project (center U I) R) A ≤ 2)
    (hl : 2 ^ cutOrder (project (center U I) R) A ≤ Nat.card A)
    (hm : 2 ^ cutOrder (project (center U I) R) A ≤ Nat.card ↥(Aᶜ : Set R)) :
    ∃ q : ι → C, ∃ J, System U P q J ∧ Nat.card I < Nat.card J := by
  obtain ⟨hx,hy,hord,reads⟩ := strict_lift h3 sys.pins hr hs hg hg' hd he ht
  rw [hord] at hl hm
  by_cases hs' : P X
  · exact sys.enlarge ex h3 t.empty hs' hs hx hg hr hl reads
  have hc : P Xᶜ := by_contra fun h ↦ hs' ((t.orient X hx.2.1.le).mpr h)
  have other := strict_lift h3 sys.pins hr hs.compl hg' (by rwa [compl_compl])
    he (by simpa only [compl_compl] using hd) (by rwa [cutOrder_compl])
  exact sys.enlarge ex h3 t.empty hc hs.compl hy hg' hr hm other.2.2.2

end GroupOptimization.GeneralDeltaIP.Wing
