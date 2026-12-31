import GeneralDeltaChallenges.SlotLinks
import GeneralDeltaIP.PathAttach.Results

/-! # Recording coincidences by group offsets -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix PathCube
open scoped Classical

variable {r k m : ℕ}

private theorem representatives (d : Fin k → Bits r) (z : Fin m → Bits r)
    (pos : 0 < m) :
    ∃ (c : Fin k → Fin k) (U : Fin k → Finset (Fin k × Fin k))
      (a b : Fin k × Fin k → Fin m),
      (∀ u, d (c u) - d u = ∑ e ∈ U u, (z (a e) - z (b e))) ∧
      ∀ u v j l, d u - d v = z j - z l → c u = c v := by
  have pick (e : Fin k × Fin k) : ∃ j l, (∃ x y, d e.1 - d e.2 = z x - z y) →
      d e.1 - d e.2 = z j - z l := by
    by_cases h : ∃ x y, d e.1 - d e.2 = z x - z y
    · obtain ⟨x,y,eq⟩ := h
      exact ⟨x,y,fun _ ↦ eq⟩
    exact ⟨⟨0,pos⟩,⟨0,pos⟩,fun t ↦ (h t).elim⟩
  choose a b hit using pick
  let w := fun e ↦ z (a e) - z (b e)
  let R := fun u v ↦ ∃ S : Finset (Fin k × Fin k), d u - d v = ∑ e ∈ S, w e
  have symm {u v} (h : R u v) : R v u := by
    obtain ⟨S,hS⟩ := h
    exact ⟨S,by rw [← hS,← neg_sub,PathCube.minus]⟩
  have trans {u v t} (h : R u v) (g : R v t) : R u t := by
    obtain ⟨S,hS⟩ := h
    obtain ⟨T,hT⟩ := g
    let I := S ∩ T
    have dis : Disjoint (S \ I) (T \ I) := by
      refine disjoint_left.mpr fun i hs ht ↦ (mem_sdiff.mp hs).2 ?_
      exact mem_inter.mpr ⟨(mem_sdiff.mp hs).1,(mem_sdiff.mp ht).1⟩
    refine ⟨(S \ I) ∪ (T \ I),?_⟩
    rw [sum_union dis,sum_sdiff_eq_sub (show I ⊆ S from inter_subset_left),
      sum_sdiff_eq_sub (show I ⊆ T from inter_subset_right),← hS,← hT,
      sub_eq_add_neg (d u - d v),PathCube.minus]
    abel
  let s : Setoid (Fin k) := ⟨R,⟨fun _ ↦ ⟨∅,by simp⟩,symm,trans⟩⟩
  let q := Quotient.mk s
  let c := fun u ↦ (q u).out
  have related (u) : R (c u) u := Quotient.exact (show q (c u) = q u from (q u).out_eq)
  unfold R at related
  choose U eq using related
  refine ⟨c,U,a,b,eq,fun u v j l h ↦ ?_⟩
  have rel : R u v := ⟨{(u,v)},by rw [sum_singleton]; exact hit (u,v) ⟨j,l,h⟩⟩
  exact congrArg Quotient.out (show q u = q v from Quotient.sound rel)

theorem exceptional : Exceptional := by
  intro r n m k g t y pos fit
  obtain ⟨_,agree,X,shape,paths,marks⟩ := fit
  have select (u : Fin k) : ∃ j, (∃ l, g l = u) → g j = u := by
    by_cases h : ∃ l, g l = u
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ ↦ hj⟩
    exact ⟨⟨0,pos⟩,fun a ↦ (h a).elim⟩
  choose o ho using select
  let d := fun u ↦ y (o u) - t.z (o u)
  have atMark (j) : d (g j) = y j - t.z j := by
    unfold d
    rw [← sub_eq_zero,sub_sub_sub_comm,agree _ j (ho (g j) ⟨j,rfl⟩),sub_self]
  obtain ⟨c,U,a,b,offset,identify⟩ := representatives d t.z pos
  let h : Links k m := ⟨c,o ∘ c,U,a,b⟩
  have read (j) : h.relative g t.z j = y j - y (o (c (g j))) := by
    change t.z j - (t.z (o (c (g j))) + ∑ e ∈ U (g j), (t.z (a e) - t.z (b e))) = _
    rw [← offset,atMark]
    unfold d
    abel
  refine ⟨h,⟨y ∘ o,X,shape,paths,fun _ ↦ marks _,?_⟩,?_⟩
  · intro j
    change y (o (c (g j))) + h.relative g t.z j ∈ X
    rw [read,add_sub_cancel]
    exact marks j
  intro v j l eq
  have same : c (g j) = c (g l) := by
    apply identify _ _ l j
    rw [atMark,atMark,eq]
    abel
  change v (c (g j)) + h.relative g t.z j = v (c (g l)) + h.relative g t.z l
  rw [read,read,same,eq]

end GroupOptimization.GeneralDeltaIP.PathSlots
