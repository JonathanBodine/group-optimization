import GeneralDeltaIP.RuralTheta.Basic

/-! # Four exits from a theta force alternating connections on the rim -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph Function
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {X : Set V}

private def pairing (a b : E → V) (H : Set E) (X : Set V) (z : Fin 4 → V)
    (i j k l : Fin 4) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, Tied a b H S ∧ Tied a b H T ∧ Disjoint S T ∧
    z i ∈ S ∧ z j ∈ S ∧ z k ∈ T ∧ z l ∈ T

private theorem pairFour {x : V} {q : Fin 3 → V} (hx : x ∈ X \ Set.range q)
    (choices : Choices a b H X q) (i j k l : Fin 4)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    pairing a b H X (Fin.cons x q) i j k l := by
  have first (u v w : Fin 4) (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
      pairing a b H X (Fin.cons x q) 0 u v w := by
    obtain ⟨s,rfl⟩ := Fin.exists_succ_eq_of_ne_zero u0
    obtain ⟨t,rfl⟩ := Fin.exists_succ_eq_of_ne_zero v0
    obtain ⟨r,rfl⟩ := Fin.exists_succ_eq_of_ne_zero w0
    simpa only [pairing,Fin.cons_zero,Fin.cons_succ] using
      choices x hx s t r (mt (congrArg Fin.succ) uv) (mt (congrArg Fin.succ) uw)
        (mt (congrArg Fin.succ) vw)
  have zero : i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0 := by omega
  rcases zero with rfl|rfl|rfl|rfl
  · exact first j k l ij.symm ik.symm il.symm jk jl kl
  · obtain ⟨S,s,T,t,u,v,d,z,y,h,g⟩ := first i k l ij jk.symm jl.symm ik il kl
    exact ⟨S,s,T,t,u,v,d,y,z,h,g⟩
  · obtain ⟨S,s,T,t,u,v,d,z,y,h,g⟩ := first l i j kl.symm ik jk il.symm jl.symm ij
    exact ⟨T,t,S,s,v,u,d.symm,h,g,z,y⟩
  obtain ⟨S,s,T,t,u,v,d,z,y,h,g⟩ := first k i j kl il jl ik.symm jk.symm ij
  exact ⟨T,t,S,s,v,u,d.symm,h,g,y,z⟩

theorem obstructionOf (augment : Augment) : Obstruction := by
  intro E V _ n a b H A X p q four flat inside size exits choices
  obtain ⟨x,hx,R,apart,arms⟩ := augment a b H A _ X q four inside size exits
  let z : Fin 4 → V := Fin.cons x q
  have core (i) : z i ∈ R i ∩ X := by rw [(arms i).2.2.1]; rfl
  have ends (i) : ∃ k, p k ∈ R i := by
    obtain ⟨v,hv,k,rfl⟩ := (arms i).2.2.2
    exact ⟨k,hv⟩
  choose r hr using ends
  have inj : Injective r := by
    intro i j eq
    exact by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) (hr i) (eq.symm ▸ hr j)
  let D := (Set.range r).toFinset
  have card : D.card = 4 := by
    rw [← Set.ncard_coe_finset,show (D : Set (Fin n)) = Set.range r by simp [D],
      Set.ncard_range_of_injective inj,Nat.card_fin]
  let t := D.orderEmbOfFin card
  have pick (i) : ∃ j, r j = t i := Set.mem_toFinset.mp (D.orderEmbOfFin_mem card i)
  choose f hf using pick
  have fi : Injective f := by
    intro i j eq
    exact t.injective ((hf i).symm.trans ((congrArg r eq).trans (hf j)))
  have hit (i) : p (t i) ∈ R (f i) := by rw [← hf]; exact hr _
  obtain ⟨S,s,T,u,st,tt,dis,sa,sb,ta,tb⟩ :=
    pairFour hx choices (f 0) (f 2) (f 1) (f 3)
      (fi.ne (by decide)) (fi.ne (by decide)) (fi.ne (by decide))
      (fi.ne (by decide)) (fi.ne (by decide)) (fi.ne (by decide))
  have grow {Y : Set V} (tied : Tied a b H Y) {i j} (h : z i ∈ Y) (g : z j ∈ Y) :
      Tied a b H (Y ∪ R i ∪ R j) :=
    (tied.merge (arms i).2.1 ⟨_,h,(core i).1⟩).merge (arms j).2.1
      ⟨_,.inl g,(core j).1⟩
  have stay {Y : Set V} (sub : Y ⊆ X) (i j) : Y ∪ R i ∪ R j ⊆ A :=
    Set.union_subset (Set.union_subset (sub.trans inside) (arms i).1) (arms j).1
  have miss {Y : Set V} (sub : Y ⊆ X) {i} (out : z i ∉ Y) : Disjoint (R i) Y := by
    apply Set.disjoint_left.mpr
    intro v hv hy
    have eq : v = z i := Set.mem_singleton_iff.mp
      ((arms i).2.2.1 ▸ (show v ∈ R i ∩ X from ⟨hv,sub hy⟩))
    exact out (eq ▸ hy)
  have sep : Disjoint (S ∪ R (f 0) ∪ R (f 2)) (T ∪ R (f 1) ∪ R (f 3)) := by
    have left := Set.disjoint_left.mp dis
    have right := Set.disjoint_left.mp dis.symm
    simp only [Set.disjoint_union_left]
    simp only [Set.disjoint_union_right]
    exact ⟨⟨⟨⟨dis,(miss s (right ta)).symm⟩,(miss s (right tb)).symm⟩,
      ⟨⟨miss u (left sa),apart (fi.ne (by decide))⟩,apart (fi.ne (by decide))⟩⟩,
      ⟨⟨miss u (left sb),apart (fi.ne (by decide))⟩,apart (fi.ne (by decide))⟩⟩
  exact flat _ (stay s _ _) _ (stay u _ _) (grow st sa sb) (grow tt ta tb) sep
    (t 0) (t 1) (t 2) (t 3) (t.strictMono (by decide)) (t.strictMono (by decide))
    (t.strictMono (by decide)) (.inl (.inr (hit 0))) (.inl (.inr (hit 1)))
    (.inr (hit 2)) (.inr (hit 3))

end GroupOptimization.GeneralDeltaIP.Rural
