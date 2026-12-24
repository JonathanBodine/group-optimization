import TrimodularIP.Caps.Equal

/-! # Distinct forward and backward indices in Claim 7.G, Step 3 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {m d : ℕ} {A : Fin m → Fin 3 → κ} {p : Fin m → ι} {a b : Fin 3}


namespace Centers

variable {f i l : Fin m} {x : ι}

theorem firstRow (c : Centers h p A a b) (hf : ∀ j, f ≤ j) (j : Fin m) :
    Through D F I (A f a) (p j) := by
  rcases (hf j).eq_or_lt with rfl|hfj
  · exact (c.cover _).2 _
  exact (c.forward _ _ hfj _).mpr rfl

theorem missing (c : Centers h p A a b) (ho : Overlap D F I d)
    (hm : d < m) (hf : ∀ j, f ≤ j) (i : Fin m) :
    ∃ x ∈ I, ¬ Through D F I (A i b) x ∧ ¬ Through D F I (A i a) x ∧
      ¬ Through D F I (A f a) x := by
  by_contra! hn
  let R := ![A i b,A i a,A f a]
  have hR : ThreeCover D F I R := by
    constructor
    · intro t
      fin_cases t <;> simp [R,(c.cover i).1.free,(c.cover f).1.free]
    intro x hx
    by_cases hb : Through D F I (A i b) x
    · exact ⟨0,hb⟩
    by_cases ha : Through D F I (A i a) x
    · exact ⟨1,ha⟩
    exact ⟨2,hn _ hx hb ha⟩
  have hs : univ.image p ⊆ doubleSites D F I R := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨c.inside _,?_⟩
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact ⟨1,2,by decide,(c.forward _ _ hij a).mpr rfl,c.firstRow hf j⟩
    · exact ⟨0,2,by decide,(c.cover _).2 b,c.firstRow hf _⟩
    exact ⟨0,2,by decide,(c.backward _ _ hij b).mpr rfl,c.firstRow hf j⟩
  have hc := (card_le_card hs).trans (ho _ hR)
  rw [card_image_of_injective _ c.inj,card_univ,Fintype.card_fin] at hc
  exact hm.not_ge hc

set_option maxHeartbeats 1000000 in
theorem mixedImpossible (c : Centers h p A a b) (hx : Excludes D F γ)
    (ho : Overlap D F I d) (hm : d < m) (hab : b ≠ a) (hf : ∀ j, f ≤ j)
    (hfi : f < i) (hil : i < l) : False := by
  obtain ⟨x,hxI,hxb,hxa,hxf⟩ := c.missing ho hm hf i
  obtain ⟨t,ht⟩ := (c.cover i).1.cover x hxI
  obtain ⟨r,hr⟩ := (c.cover f).1.cover x hxI
  have hfl := hfi.trans hil
  have hP := c.firstRow hf
  have hri : ¬ Through D F I (A f r) (p i) :=
    fun h ↦ hxf (((c.forward _ _ hfi r).mp h) ▸ hr)
  have hrl : ¬ Through D F I (A f r) (p l) :=
    fun h ↦ hxf (((c.forward _ _ hfl r).mp h) ▸ hr)
  have htf : ¬ Through D F I (A i t) (p f) :=
    fun h ↦ hxb (((c.backward _ _ hfi t).mp h) ▸ ht)
  have htl : ¬ Through D F I (A i t) (p l) :=
    fun h ↦ hxa (((c.forward _ _ hil t).mp h) ▸ ht)
  have hp : ∀ j, (![p f,p i,p l,x] : Fin 4 → ι) j ∈ I := by
    intro j; fin_cases j <;> simp [hxI,c.inside]
  have hn : ¬ Marked D I {p f,p i,p l} := fun hm ↦ marked_not_hit h hm (c.hit.mono
    (insert_subset (mem_image_of_mem p (mem_univ f)) (insert_subset
      (mem_image_of_mem p (mem_univ i)) (singleton_subset_iff.mpr (mem_image_of_mem p (mem_univ l))))))
  have hfr := (c.cover f).1.free
  have hir := (c.cover i).1.free
  have hlr := (c.cover l).1.free
  have hff := (c.cover f).2
  have hii := (c.cover i).2
  have hll := (c.cover l).2
  by_cases hxl : Through D F I (A l b) x
  · have hif := (c.backward _ _ hfi b).mpr rfl
    have hlf := (c.backward _ _ hfl b).mpr rfl
    have hli := (c.backward _ _ hil b).mpr rfl
    have hib : ¬ Through D F I (A i b) (p l) := mt (c.forward _ _ hil b).mp hab
    have hd : Displays D F I ![p f,p i,p l,x] ![A f r,A i b,A l b,A i t] middleFirst := by
      refine ⟨hp,?_,?_⟩
      · intro j;fin_cases j <;> simp [hfr,hir,hlr]
      intro j k
      fin_cases j <;> fin_cases k <;>
        norm_num [middleFirst,hr,ht,hri,hrl,htf,htl,hxb,hxl,hif,hlf,hli,hib,hff,hii,hll]
    exact hd.middleFirstImpossible h hx hn
  obtain ⟨s,hs⟩ := (c.cover l).1.cover x hxI
  have hsf : ¬ Through D F I (A l s) (p f) :=
    fun h ↦ hxl (((c.backward _ _ hfl s).mp h) ▸ hs)
  have hsi : ¬ Through D F I (A l s) (p i) :=
    fun h ↦ hxl (((c.backward _ _ hil s).mp h) ▸ hs)
  have hd : Displays D F I ![p f,p i,p l,x] ![A f r,A f a,A l s,A i t] middleSecond := by
    refine ⟨hp,?_,?_⟩
    · intro j;fin_cases j <;> simp [hfr,hir,hlr]
    intro j k
    fin_cases j <;> fin_cases k <;>
      norm_num [middleSecond,hr,hs,ht,hri,hrl,htf,htl,hxf,hsf,hsi,hP,hff,hii,hll]
  exact hd.middleSecondImpossible h hx hn

theorem impossible (c : Centers h p A a b) (hx : Excludes D F γ)
    (ho : Overlap D F I d) (hn : NoTwoCover D F I) (hm : d < m) (hs : 10 ≤ m) : False := by
  by_cases hab : b = a
  · subst b; exact c.equalImpossible hx hn hs
  exact c.mixedImpossible hx ho hm hab (f := ⟨0,by omega⟩) (i := ⟨1,by omega⟩)
    (l := ⟨2,by omega⟩) (fun j ↦ Nat.zero_le j.val) (Nat.lt_succ_self 0) (Nat.lt_succ_self 1)

end Centers

end GroupOptimization.TrimodularIP.Caps
