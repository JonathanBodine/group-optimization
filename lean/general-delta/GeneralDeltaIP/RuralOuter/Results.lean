import GeneralDeltaIP.RuralOuter.Basic

/-! # Two ends still on the old rim -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem outer : Outer := by
  intro E V m n a b H A p w walk ps ws inj flat i j k l ij jk kl low
  let f := Fin.append p w
  let r := ring (p 0) (p (Fin.last (m+1))) w
  have back (x : Fin ((m+2)+n)) (lo : m+2 ≤ x.val) :
      ∃ u : Fin n, u.natAdd (m+2) = x := by
    refine ⟨⟨x.val-(m+2),by omega⟩,Fin.ext ?_⟩
    change m+2+(x.val-(m+2)) = x.val
    omega
  obtain ⟨u,rfl⟩ := back k low
  obtain ⟨v,rfl⟩ := back l (by omega)
  have uv : u.succ.succ < v.succ.succ := by
    change m+2+u.val < m+2+v.val at kl
    change u.val+1+1 < v.val+1+1
    omega
  let k := u.natAdd (m+2)
  let l := v.natAdd (m+2)
  have full : Set.range f ⊆ A := by
    rintro _ ⟨d,rfl⟩
    induction d using Fin.addCases with
    | left d =>
      rw [show f (d.castAdd n) = p d from Fin.append_left _ _ _]
      exact ps ⟨d,rfl⟩
    | right d =>
      rw [show f (d.natAdd (m+2)) = w d from Fin.append_right _ _ _]
      exact ws ⟨d,rfl⟩
  obtain ⟨o,t,P,Q,ot,tu,pl,ql,tp,tq,po,qt,pi,qj,pq⟩ :=
    prefixChoice p w walk i j ij u jk
  change ¬ RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l)
  rintro ⟨S,T,apart,left,right⟩
  have hit (i) : f i ∈ Set.range f := Set.mem_range_self i
  have cut : shed a b H p ⊆ H := fun _ h ↦ h.1
  have ts := (extend _ _ _ _ _ _ _ _ left).2.more cut
  have tt := (extend _ _ _ _ _ _ _ _ right).2.more cut
  have hst := pathApart left right (hit i) (hit k) (hit j) (hit l)
    (inj.ne ij.ne) (inj.ne (ij.trans (jk.trans kl)).ne) (inj.ne jk.ne') (inj.ne kl.ne) apart
  have lp : f '' Set.Iio k ⊆ Set.range f := Set.image_subset_range _ _
  have sl := (pl.trans lp).trans full
  have sq := (ql.trans lp).trans full
  have ends (t : Fin n) : f (t.natAdd (m+2)) = r t.succ.succ := by
    simp [f,r,ring]
  have sep {U : Set V} (early : U ⊆ f '' Set.Iio k) {e : Fin ((m+2)+n)}
      (far : k ≤ e) : f e ∉ U := by
    intro h
    obtain ⟨d,hd,eq⟩ := early h
    exact (not_lt_of_ge far) ((inj eq) ▸ hd)
  have dis := pq inj
  have other : Disjoint P (pathSet (f j) (f l) T) := by
    apply Set.disjoint_left.mpr
    rintro _ hp (rfl | rfl | ht)
    · exact Set.disjoint_left.mp dis hp qj
    · exact sep pl kl.le hp
    exact (right.1 ht).2 (lp (pl hp))
  have one : Disjoint Q (pathSet (f i) (f k) S) := by
    apply Set.disjoint_left.mpr
    rintro _ hq (rfl | rfl | hs)
    · exact Set.disjoint_left.mp dis pi hq
    · exact sep ql le_rfl hq
    exact (left.1 hs).2 (lp (ql hq))
  exact flat _ (Set.union_subset sl (pathInside left (full (hit i)) (full (hit k))))
    _ (Set.union_subset sq (pathInside right (full (hit j)) (full (hit l))))
    (tp.merge ts ⟨_,pi,Or.inl rfl⟩) (tq.merge tt ⟨_,qj,Or.inl rfl⟩)
    (by rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
        exact ⟨⟨dis,other⟩,one.symm,hst⟩)
    o t u.succ.succ v.succ.succ ot tu uv (Or.inl po) (Or.inl qt)
    (Or.inr (Or.inr (Or.inl (ends u).symm))) (Or.inr (Or.inr (Or.inl (ends v).symm)))

end GroupOptimization.GeneralDeltaIP.Rural
