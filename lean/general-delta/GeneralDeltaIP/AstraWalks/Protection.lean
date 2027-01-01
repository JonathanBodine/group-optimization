import GeneralDeltaIP.AstraWalks.Costs

/-! # Real cost protection and amplification under deletion. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

theorem protect : Protect := by
  intro I V K _ _ _ _ D L c T empty full sub union inter pos sm sep nz
  let S := univ.biUnion fun i ↦ (L i).image (c i)
  obtain ⟨φ,nn,add,le,mul⟩ := sumProjection S
  have mem (i) (X) (hx : X ∈ L i) : c i X ∈ S :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hx⟩
  obtain ⟨m,hm,keep⟩ := protectValue D L (fun i X ↦ φ (c i X)) T empty full sub union inter
    (fun i X hx ↦ nn _ (mem i X hx) (pos i X hx))
    (fun i A a B b ↦ add _ (mem i _ (union i A a B b)) _ (mem i _ (inter i A a B b))
      _ (mem i _ a) _ (mem i _ b) (sm i A a B b)) sep nz
  refine ⟨m,hm,?_⟩
  intro t H bot top good cheap mark
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨D,fun i ↦ isEmptyElim i,nz⟩
  | inr h =>
    let A := S.filter (· ≤ t)
    obtain ⟨i⟩ := h
    have ha : A.Nonempty := ⟨c i ∅,mem_filter.mpr ⟨mem i _ (empty i),bot i⟩⟩
    let u := A.max' ha
    obtain ⟨member,small⟩ := mem_filter.mp (A.max'_mem ha)
    have bd (j) (X) (hx : X ∈ L j) (cost : c j X ≤ t) : φ (c j X) ≤ φ u :=
      (le _ (mem j X hx) _ member).mpr
        (le_max' A _ (mem_filter.mpr ⟨mem j X hx,cost⟩))
    obtain ⟨Z,ok,pass⟩ := keep (φ u) H
      (fun j ↦ bd _ _ (empty j) (bot j)) (fun j ↦ bd _ _ (full j) (top j)) good
      (fun j ↦ bd _ _ (good j) (cheap j)) mark
    refine ⟨Z,fun j ↦ ⟨(ok j).1,(ok j).2.1,?_⟩,pass⟩
    have z : c j (Z j) ≤ 3*u := by
      simpa using (mul _ (mem j _ (ok j).1) u member 3 (by simp)).mp
        (by simpa using (ok j).2.2)
    exact z.trans (mul_le_mul_of_nonneg_left small (by norm_num))

open GroupOptimization.Positive GroupOptimization.Positive.Local

theorem largeRewards : LargeRewards := by
  intro V _ _ L F e t M h he ht minimal P big
  have et : 1 ≤ t*e := Nat.mul_pos ht he
  have many : Hard (avoid (minima L F) P) (t*e-1) := by
    apply hard_iff_positive.mpr
    intro Q hq
    obtain ⟨X,hx,dis,pos⟩ := big (Q ∪ P) ((card_union_le _ _).trans_lt (by omega))
    obtain ⟨dq,dp⟩ := disjoint_union_right.mp dis
    exact ⟨X,mem_avoid.mpr ⟨hx,dp⟩,pos,dq⟩
  have hard : Hard (minima L F) (e-1) := by
    have aux : Hard (avoid (minima L F) ∅) (e-1) := by
      apply hard_iff_positive.mpr
      intro Q hq
      have lt := Nat.le_mul_of_pos_left e ht
      obtain ⟨X,hx,pos,dq⟩ := hard_iff_positive.mp many Q (by omega)
      exact ⟨X,mem_avoid.mpr ⟨(mem_avoid.mp hx).1,by simp⟩,pos,dq⟩
    simpa [avoid] using aux
  obtain ⟨R,scale⟩ := exists_scale h.empty hard
  obtain ⟨Z,hz,bound⟩ := scale.attained
  have large : AtLeast (delete L Z) F e := by
    intro Q hq
    obtain ⟨X,hx,pos,dq⟩ := hard_iff_positive.mp hz Q (by omega)
    exact ⟨X,mem_filter.mpr (mem_avoid.mp hx),dq,pos⟩
  obtain ⟨S,hs,ms⟩ := minimal Z large
  have le : M ≤ R := ms.trans (bound S (mem_avoid.mpr (mem_filter.mp hs)))
  obtain ⟨X,hx,b⟩ := scale.high ⟨h.union,h.inter⟩ h.empty h.sup h.zero he (k := t) many
  exact ⟨X,mem_filter.mpr (mem_avoid.mp hx),
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans b⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
