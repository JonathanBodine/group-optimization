import GeneralDeltaIP.FlowTables.Project

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


variable {t : ℕ} {G : Type} [AddCommGroup G] (P : Path t) (T : Menu G)

def wins (i : Fin T.size) := ∀ j, fuse P (T.q i) = fuse P (T.q j) → T.h i = T.h j →
    T.c i ≤ T.c j ∧ (T.c i = T.c j → i ≤ j)

def retain := univ.filter (wins P T)

def index := (retain P T).orderEmbOfFin rfl

omit [AddCommGroup G] in
theorem best (i : Fin (retain P T).card) : wins P T (index P T i) :=
  (mem_filter.mp ((retain P T).orderEmbOfFin_mem rfl i)).2

def menu : Menu G where
  size := (retain P T).card
  q i := fuse P (T.q (index P T i))
  h i := T.h (index P T i)
  c i := T.c (index P T i)
  valid i := balanced _ (T.valid _)
  distinct := by
    intro i j h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    have x := best P T i _ a b
    have y := best P T j _ a.symm b.symm
    exact (index P T).injective (le_antisymm (x.2 (le_antisymm x.1 y.1))
      (y.2 (le_antisymm y.1 x.1)))

omit [AddCommGroup G] in
theorem choice (i : Fin T.size) :
    ∃ j, (menu P T).q j = fuse P (T.q i) ∧ (menu P T).h j = T.h i ∧
      (menu P T).c j ≤ T.c i := by
  let s := univ.filter fun j ↦ fuse P (T.q j) = fuse P (T.q i) ∧ T.h j = T.h i
  have hi : i ∈ s := by simp [s]
  obtain ⟨j,hj,m⟩ := exists_min_image s T.c ⟨i,hi⟩
  let a := s.filter fun k ↦ T.c k = T.c j
  have pos : a.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  let k := a.min' pos
  obtain ⟨hk,eq⟩ := mem_filter.mp (min'_mem a pos)
  obtain ⟨pq,ph⟩ := (mem_filter.mp hk).2
  have ok : k ∈ retain P T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun l hq hh ↦ ?_⟩
    have hl : l ∈ s := mem_filter.mpr ⟨mem_univ _,hq.symm.trans pq,hh.symm.trans ph⟩
    exact ⟨eq.le.trans (m l hl),fun e ↦ min'_le _ _ (mem_filter.mpr ⟨hl,e.symm.trans eq⟩)⟩
  obtain ⟨l,hl⟩ := ((retain P T).range_orderEmbOfFin rfl).ge ok
  refine ⟨l,?_⟩
  change fuse P (T.q (index P T l)) = _ ∧ T.h (index P T l) = _ ∧ T.c (index P T l) ≤ _
  change index P T l = _ at hl
  rw [hl]
  exact ⟨pq,ph,eq.le.trans (m i hi)⟩

theorem exchange (h : T.Exchange) : (menu P T).Exchange := by
  intro i j
  obtain ⟨d,v,a,w,sq,sh,sc,ok,cost⟩ := h (index P T i) (index P T j)
  refine ⟨d,fun l ↦ fuse P (v l),a,w,?_,sh,sc,fun l ↦ ?_,fun S ↦ ?_⟩
  · rw [← map_sum,sq,map_sub]; rfl
  · have u := (ok l).1
    refine ⟨⟨balanced _ u.1,bound _ u.1 u.2⟩,?_⟩
    have mem : T.q (index P T j) - T.q (index P T i) ∈ W := by
      have g (k) : T.q k 0 + T.q k 1 + T.q k 2 = 0 := T.valid k
      change _ + _ + _ = (0:ℤ)
      simp only [Pi.sub_apply]
      have := g (index P T j)
      have := g (index P T i)
      omega
    have g := conform P u.1 mem (ok l).2
    rw [map_sub] at g
    exact g
  obtain ⟨z,⟨l,q,tag,c⟩,le⟩ := cost S
  obtain ⟨k,qk,hk,ck⟩ := choice P T l
  rw [q,map_add,map_sum] at qk
  exact ⟨_,⟨k,qk,hk.trans tag,rfl⟩,ck.trans (c.le.trans le)⟩

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
