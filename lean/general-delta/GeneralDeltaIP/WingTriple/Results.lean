import GeneralDeltaChallenges.WingPartition
import GeneralDeltaIP.Binary.CutOrder

/-! # Private words and exterior readings of an active triple

Three-connectivity rules out a nonzero word supported on two points.
Thus the private direction of a triple is its all-ones word. An exterior
reading kills this word, leaving only the three possible pair sums.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Module Binary Function Block
open scoped Classical

variable {ι : Type} [Fintype ι] {U B : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

namespace Triple

theorem no_pair (hc : ThreeConnected U) {S : Set ι} (size : Nat.card S = 2)
    {x : ι → ZMod 2} (hx : x ∈ U) (hs : support x ⊆ S) : x = 0 := by
  have total := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  have := hc.1
  have := hc.2 S
  have := cutOrder_add_finrank_sectionSpace U S
  have upper := (project U S).finrank_le
  rw [finrank_pi, ← Nat.card_eq_fintype_card] at upper
  have bot : sectionSpace U S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have pin : restrictCoords (ZMod 2) Sᶜ x = 0 :=
    funext fun i ↦ show x i = 0 from by_contra fun h ↦ i.property (hs h)
  have h : restrictCoords (ZMod 2) S x ∈ sectionSpace U S :=
    mem_sectionSpace.mpr ⟨x,hx,pin,rfl⟩
  rw [bot,Submodule.mem_bot] at h
  funext i
  by_cases hi : i ∈ S
  · exact congrFun h ⟨i,hi⟩
  exact congrFun pin ⟨i,hi⟩

theorem ranks (ha : Active U D) (hn : Nat.card D = 3) :
    project U D = ⊤ ∧ finrank (ZMod 2) (sectionSpace U D) = 1 := by
  have := cutOrder_add_finrank_sectionSpace U D
  have := ha.2.1
  have := ha.2.2
  have upper := (project U D).finrank_le
  rw [finrank_pi, ← Nat.card_eq_fintype_card] at upper
  refine ⟨Submodule.eq_of_le_of_finrank_eq le_top ?_,by omega⟩
  rw [finrank_top, finrank_pi, ← Nat.card_eq_fintype_card]
  omega

end Triple

theorem triple_section (hc : ThreeConnected U) (ha : Active U D) (hn : Nat.card D = 3) :
    project U D = ⊤ ∧ sectionSpace U D = Submodule.span (ZMod 2) {(1 : D → ZMod 2)} := by
  obtain ⟨top,rank⟩ := Triple.ranks ha hn
  have nonzero : sectionSpace U D ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at rank
    contradiction
  obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  have ones : z = 1 := by
    obtain ⟨x,hx,pin,rfl⟩ := mem_sectionSpace.mp hz
    funext i
    apply (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
    intro h
    have size : Nat.card ↥(D \ {i.val}) = 2 := by
      rw [Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem i.property,
        ← Nat.card_coe_set_eq,hn]
    have supp : support x ⊆ D \ {i.val} := by
      intro j hj
      refine ⟨by_contra fun off ↦ hj (congrFun pin ⟨j,off⟩),?_⟩
      rintro (rfl : j = i.val)
      exact hj h
    exact ne (by rw [Triple.no_pair hc size hx supp,map_zero])
  rw [← ones]
  refine ⟨top, Eq.symm (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) ?_)⟩
  rw [finrank_span_singleton ne,rank]

theorem triple_pin (hc : ThreeConnected U) (ha : Active U D) (hn : Nat.card D = 3)
    (i : ι) (hi : i ∈ D) : Private U D {i} := by
  intro x
  have mem : (1 : D → ZMod 2) ∈ sectionSpace U D := by
    rw [(triple_section hc ha hn).2]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨z,hz,pin,one⟩ := mem_sectionSpace.mp mem
  have onD (j : ι) (hj : j ∈ D) : z j = 1 := congrFun one ⟨j,hj⟩
  have offD (j : ι) (hj : j ∉ D) : z j = 0 := congrFun pin ⟨j,hj⟩
  refine ⟨x i • z,⟨U.smul_mem _ hz,?_,?_⟩,?_⟩
  · intro j hj
    by_contra off
    exact hj (by simp [offD j off])
  · rintro j ⟨_,rfl : j = i⟩
    simp [onD j hi]
  rintro w ⟨hw,supp,val⟩
  have wmem : restrictCoords (ZMod 2) D w ∈ sectionSpace U D :=
    mem_sectionSpace.mpr ⟨w, hw, funext fun j ↦ show w j = 0 from
      by_contra fun h ↦ j.property (supp h), rfl⟩
  rw [(triple_section hc ha hn).2] at wmem
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp wmem
  have const (j : ι) (hj : j ∈ D) : w j = a := by
    simpa using (congrFun eq ⟨j,hj⟩).symm
  have ai := (const i hi).symm.trans (val i ⟨hi,rfl⟩)
  funext j
  by_cases hj : j ∈ D
  · simp [onD j hj,const j hj,ai]
  have zero : w j = 0 := by_contra fun h ↦ hj (supp h)
  simp [zero,offD j hj]

namespace Triple

omit [Fintype ι] in
theorem failed_sum {i j k : ι} (live : ∃ x ∈ B, x k ≠ 0)
    (fail : ¬ ∀ x ∈ B, x k = x i + x j) :
    ∃ x ∈ B, x k = 1 ∧ x i = x j := by
  obtain ⟨a,ha,ne⟩ := live
  have one : a k = 1 := (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ ne
  by_cases eq : a i = a j
  · exact ⟨a,ha,one,eq⟩
  push Not at fail
  obtain ⟨x,hx,bad⟩ := fail
  by_cases zero : x k = 0
  · refine ⟨a + x,B.add_mem ha hx,by simp [one,zero],?_⟩
    rw [zero] at bad
    exact (by decide : ∀ a b c d : ZMod 2, a ≠ b → 0 ≠ c + d → a + c = b + d)
      _ _ _ _ eq bad
  exact ⟨x,hx,(by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ zero,
    (by decide : ∀ a b c : ZMod 2, a ≠ 0 → a ≠ b + c → b = c) _ _ _ zero bad⟩

omit [Fintype ι] in
theorem witness {i j l k : ι} (live : ∃ x ∈ B, x k ≠ 0)
    (h1 : D.indicator (1 : ι → ZMod 2) ∈ B) (hk : k ∉ D)
    (read : Reads B D (LinearMap.proj k)) (shape : D = {i,j,l})
    (fail : ¬ ∀ x ∈ B, x k = x j + x l) :
    ∃ x ∈ B, x k = 1 ∧ x i = 1 ∧ x j = 0 ∧ x l = 0 := by
  obtain ⟨y,hy,yk,eq⟩ := failed_sum live fail
  let x := y - y j • D.indicator (1 : ι → ZMod 2)
  have hx := B.sub_mem hy (B.smul_mem (y j) h1)
  have xk : x k = 1 := by simp [x,hk,yk]
  have xj : x j = 0 := by simp [x,shape]
  have xl : x l = 0 := by simp [x,shape,eq]
  refine ⟨x,hx,xk,?_,xj,xl⟩
  apply (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
  intro xi
  apply one_ne_zero (xk.symm.trans (read x hx ?_))
  rw [shape]
  simp [xi,xj,xl]

end Triple

theorem pair_reading (hn : Nat.card D = 3) (h1 : D.indicator (1 : ι → ZMod 2) ∈ B)
    (k : ι) (hk : k ∉ D) (hread : Reads B D (LinearMap.proj k))
    (hlive : ∃ x ∈ B, x k ≠ 0) :
    ∃ i j l : ι, D = {i,j,l} ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∀ x ∈ B, x k = x j + x l := by
  rw [Nat.card_coe_set_eq] at hn
  obtain ⟨i,j,l,ij,il,jl,shape⟩ := Set.ncard_eq_three.mp hn
  have shape' : D = {j,i,l} := by rw [shape,Set.insert_comm]
  have shape'' : D = {l,i,j} := by rw [shape]; ext; simp; tauto
  by_cases a : ∀ x ∈ B, x k = x j + x l
  · exact ⟨i,j,l,shape,ij,il,jl,a⟩
  by_cases b : ∀ x ∈ B, x k = x i + x l
  · exact ⟨j,i,l,shape',ij.symm,jl,il,b⟩
  refine ⟨l,i,j,shape'',il.symm,jl.symm,ij,?_⟩
  by_contra c
  obtain ⟨x,hx,xk,xi,xj,xl⟩ := Triple.witness hlive h1 hk hread shape a
  obtain ⟨y,hy,yk,yj,yi,yl⟩ := Triple.witness hlive h1 hk hread shape' b
  obtain ⟨z,hz,zk,zl,zi,zj⟩ := Triple.witness hlive h1 hk hread shape'' c
  let w := x + y + z - D.indicator (1 : ι → ZMod 2)
  have hw : w ∈ B := B.sub_mem (B.add_mem (B.add_mem hx hy) hz) h1
  have wk : w k = 0 := by
    apply hread w hw
    rw [shape]
    simp [w,shape,xi,xj,xl,yi,yj,yl,zi,zj,zl]
  simp [w,hk,xk,yk,zk] at wk
  exact (by decide : (1 : ZMod 2) + 1 + 1 ≠ 0) wk

end GroupOptimization.GeneralDeltaIP.Wing
