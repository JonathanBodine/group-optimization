import GeneralDeltaChallenges.CliqueBasis
import GeneralDeltaIP.CliqueFano.Results
import GeneralDeltaIP.Flags.Grade

/-! # A Fano obstruction on three fresh support coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Function
open scoped Classical

namespace Fresh

variable {M ι : Type} [DecidableEq M] {A : Matrix M ι (ZMod 2)} {X B : Set M}

theorem unit (full : Complete A) {i : M} (hi : i ∈ B \ X) :
    ∃ a : ↥(labelsOn A B \ labelsOn A X), A.col a.val = Pi.single i 1 := by
  obtain ⟨a,ha⟩ := full.units i
  refine ⟨⟨a,?_,?_⟩,ha⟩
  · intro j hj
    by_cases h : j = i
    · exact h.symm ▸ hi.1
    simp [ha,h] at hj
  · intro h
    exact hi.2 (h (show i ∈ support (A.col a) by simp [ha]))

theorem pair (full : Complete A) {i j : M} (hi : i ∈ B \ X) (hj : j ∈ B \ X) (ne : i ≠ j) :
    ∃ p : ↥(labelsOn A B \ labelsOn A X), A.col p.val = Pi.single i 1 + Pi.single j 1 := by
  obtain ⟨p,hp⟩ := full.pairs i j ne
  refine ⟨⟨p,?_,?_⟩,hp⟩
  · intro l hl
    by_cases h : l = i
    · exact h.symm ▸ hi.1
    by_cases h' : l = j
    · exact h'.symm ▸ hj.1
    simp [mem_support,hp,h,h'] at hl
  · intro h
    exact hi.2 (h (show i ∈ support (A.col p) by simp [mem_support,hp,ne]))

end Fresh

theorem fanoGrade : FanoGrade := by
  intro M ι _ _ _ U A showing full S e large
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := (Set.two_lt_ncard_iff).mp large
  let B := S ∪ support (A.col e)
  -- The inner grade contracts every unit in B except the three chosen ones.
  let X := B \ {i,j,k}
  have sub : S ⊆ X := by
    intro l hl
    refine ⟨Or.inl hl,?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact hi.2 hl
    · exact hj.2 hl
    · exact hk.2 hl
  have ii : i ∈ B \ X := ⟨Or.inr hi.1,fun h ↦ h.2 (by simp)⟩
  have jj : j ∈ B \ X := ⟨Or.inr hj.1,fun h ↦ h.2 (by simp)⟩
  have kk : k ∈ B \ X := ⟨Or.inr hk.1,fun h ↦ h.2 (by simp)⟩
  apply Flag.nonregular_superinterval U (X := labelsOn A X) (Y := labelsOn A B)
    (fun _ h ↦ Set.Subset.trans h sub) (fun _ h ↦ Set.Subset.trans h Set.sdiff_subset)
    (Set.Subset.refl _)
  obtain ⟨a,ha⟩ := Fresh.unit full ii
  obtain ⟨b,hb⟩ := Fresh.unit full jj
  obtain ⟨c,hc⟩ := Fresh.unit full kk
  obtain ⟨p,hp⟩ := Fresh.pair full ii jj hij
  obtain ⟨q,hq⟩ := Fresh.pair full jj kk hjk
  obtain ⟨r,hr⟩ := Fresh.pair full ii kk hik
  let x : ↥(labelsOn A B \ labelsOn A X) := ⟨e,fun _ h ↦ Or.inr h,fun h ↦ ii.2 (h hi.1)⟩
  apply fano _ a b c p q r x
  · intro u v w
    let t (l : M) := if l = i then u else if l = j then v else if l = k then w else 0
    let z := fun y ↦ t ⬝ᵥ A.col y
    refine ⟨fun y ↦ z y.val,Flag.mem_grade.mpr
      ⟨z,(showing _).mpr ⟨t,fun _ ↦ rfl⟩,?_,fun _ ↦ rfl⟩,?_,?_,?_⟩
    · intro y hy
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : A.col y l = 0
      · exact mul_eq_zero_of_right _ h
      have hn : l ∉ ({i,j,k} : Set M) := (hy (show l ∈ support (A.col y) from h)).2
      simp at hn
      simp [t,hn]
    · simp [z,ha,t]
    · simp [z,hb,t,hij.symm]
    · simp [z,hc,t,hik.symm,hjk.symm]
  intro z hz
  obtain ⟨y,hy,zero,equal⟩ := Flag.mem_grade.mp hz
  obtain ⟨t,ht⟩ := (showing _).mp hy
  have vanish (l : M) (hl : l ∈ X) : t l = 0 := by
    obtain ⟨a',ha'⟩ := full.units l
    have h : a' ∈ labelsOn A X := by
      intro m hm
      by_cases he : m = l
      · exact he.symm ▸ hl
      simp [ha',he] at hm
    simpa [ht,ha'] using zero a' h
  have one (l : M) (hl : l ∈ support (A.col e)) : A.col e l = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hl
  have val : t ⬝ᵥ A.col e = t i + t j + t k := by
    unfold dotProduct
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j,k} : Finset M)) ?_]
    · rw [sum_insert (by simp [hij,hik]),sum_pair hjk,one i hi.1,one j hj.1,one k hk.1]
      simp [add_assoc]
    intro l _ hl
    by_cases h : A.col e l = 0
    · exact mul_eq_zero_of_right _ h
    rw [vanish l ⟨Or.inr h,by simpa using hl⟩,zero_mul]
  simp only [← equal,ht,ha,hb,hc,hp,hq,hr,dotProduct_add,dotProduct_single,mul_one,true_and]
  exact val

end GroupOptimization.GeneralDeltaIP.Clique
