import GeneralDeltaChallenges.ShorePieces
import GeneralDeltaIP.DisplayBinary.Results

/-! # Restrictions of supported words to stable sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

variable {n : ℕ} {X Y : Finset (Fin n)} {A : Finset (Fin X.card)}

private theorem numbering (X : Finset (Fin n)) (A : Finset (Fin X.card))
    {Y : Finset (Fin n)} (eq : Y = A.image (X.orderEmbOfFin rfl)) :
    ∃ e : Fin Y.card ≃ Fin A.card, X.orderEmbOfFin rfl ∘ A.orderEmbOfFin rfl ∘ e =
      Y.orderEmbOfFin rfl := by
  let i := X.orderEmbOfFin rfl
  let j := A.orderEmbOfFin rfl
  let k := Y.orderEmbOfFin rfl
  have valid (a) : ∃ b, i (j b) = k a := by
    have ha : k a ∈ A.image i := eq ▸ Y.orderEmbOfFin_mem rfl a
    obtain ⟨c,hc,h⟩ := mem_image.mp ha
    obtain ⟨b,rfl⟩ := (A.range_orderEmbOfFin rfl).ge hc
    exact ⟨b,h⟩
  choose f hf using valid
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,funext hf⟩
  · intro a b h
    exact k.injective ((hf a).symm.trans (by rw [h,hf b]))
  intro b
  have hb : i (j b) ∈ Y := eq.symm ▸ mem_image_of_mem _ (A.orderEmbOfFin_mem rfl b)
  obtain ⟨a,h⟩ := (Y.range_orderEmbOfFin rfl).ge hb
  exact ⟨a,j.injective (i.injective ((hf a).trans h))⟩

theorem segment_word {K : Type} [Field K] (L : Submodule K (Fin n → K))
    (X : Finset (Fin n)) (p : Bool) (z : Fin X.card → K) :
    z ∈ segment L X p ↔ ∃ w ∈ L, (p = true → ∀ j ∉ X, w j = 0) ∧
      w ∘ X.orderEmbOfFin rfl = z := by
  cases p
  · constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,by simp,rfl⟩
    rintro ⟨w,hw,_,rfl⟩
    exact ⟨_,mem_project.mpr ⟨w,hw,rfl⟩,rfl⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,off,rfl⟩ := mem_sectionSpace.mp hy
    exact ⟨w,hw,fun _ j hj ↦ congrFun off ⟨j,hj⟩,rfl⟩
  rintro ⟨w,hw,off,rfl⟩
  exact ⟨_,mem_sectionSpace.mpr ⟨w,hw,funext fun j ↦ off rfl j j.property,rfl⟩,rfl⟩

theorem segment_project {K : Type} [Field K] (L : Submodule K (Fin n → K))
    (X : Finset (Fin n)) : segment L X false = copies L (X.orderEmbOfFin rfl) := by
  ext z
  simp only [segment_word, Bool.false_eq_true, false_implies, true_and]
  rfl

private theorem split (L : Rational n) (X : Finset (Fin n)) (A : Finset (Fin X.card))
    {Y : Finset (Fin n)} (eq : Y = A.image (X.orderEmbOfFin rfl))
    (d : Fin Y.card → Fin X.card) (hd : X.orderEmbOfFin rfl ∘ d = Y.orderEmbOfFin rfl)
    (cl : stays (segment L X true) ↑A) (p : Bool) :
    segment L Y p = copies (segment L X p) d := by
  let g := X.orderEmbOfFin rfl
  have sub : Y ⊆ X := by
    rw [eq]
    exact image_subset_iff.mpr fun j _ ↦ X.orderEmbOfFin_mem rfl j
  have test (i) : g i ∈ Y ↔ i ∈ A := by
    rw [eq]
    exact ⟨fun h ↦ by
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact g.injective eq ▸ hj, mem_image_of_mem _⟩
  ext z
  rw [segment_word]
  constructor
  · rintro ⟨w,hw,off,rfl⟩
    refine ⟨w ∘ g,(segment_word ..).mpr ⟨w,hw,fun hp j hj ↦
      off hp j (mt (@sub j) hj),rfl⟩,?_⟩
    exact funext fun j ↦ congrArg w (congrFun hd j)
  rintro ⟨x,hx,rfl⟩
  cases p
  · obtain ⟨w,hw,_,rfl⟩ := (segment_word ..).mp hx
    exact ⟨w,hw,by simp,funext fun j ↦ congrArg w (congrFun hd j).symm⟩
  obtain ⟨w,hw,off,ans⟩ := (segment_word ..).mp (cl x hx)
  refine ⟨w,hw,?_,?_⟩
  · intro _ j hj
    by_cases h : j ∈ X
    · obtain ⟨i,rfl⟩ := (X.range_orderEmbOfFin rfl).ge h
      have hi : i ∉ A := mt (test i).mpr hj
      exact (congrFun ans i).trans (Set.indicator_of_notMem hi _)
    exact off rfl j h
  funext j
  have hh : g (d j) = Y.orderEmbOfFin rfl j := congrFun hd j
  have ha : d j ∈ A := (test _).mp (hh.symm ▸ Y.orderEmbOfFin_mem rfl j)
  rw [Function.comp_apply,← hh]
  exact (congrFun ans (d j)).trans (Set.indicator_of_mem ha _)

end GroupOptimization.GeneralDeltaIP.Shore
