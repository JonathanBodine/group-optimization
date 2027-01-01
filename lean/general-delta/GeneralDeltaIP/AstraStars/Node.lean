import GeneralDeltaIP.AstraStars.Pad
import GeneralDeltaIP.Paper4.Alternatives

/-! # Classification of every center, including the exact exceptional case -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open GroupSFM.Machine Binary PortChart Paper.S4 Paper.S4.Center
open Paper.S4.Pruning (Tree)
open scoped Classical

variable {e n m k : ℕ}

open GroupConstrainedIP Assembly StarRefinement Packing Fabric Classify
open DisplayTree (Model)
open private from_graph from GeneralDeltaIP.FabricCases.Results
open private graphic from GeneralDeltaIP.Paper4.Alternatives

variable {r : ℕ} {S : SignedTree n m k} {home : Fin n → Fin m} {u : Fin m}
    {T : Matrix (Fin r) (Fin n) ℤ} {W : DisplayTree.Space n} {F G : Family (layout S home) u}

theorem matrix_node (v : S.Valid) (bin : BinaryTree S) (live : singletonLive S)
    (own : Owns S home) (shown : shows S false W) (ok : sound (layout S home) u F W)
    (short : ∀ j, (S.slot u j).short) :
    (∀ j, S.incident u j → (F j).d ≤ 1) ∧
    Nonempty (Pad (bag S false u) (seen (layout S home) u F W)
      (ground (layout S home) u (bundled (layout S home) u F))) := by
  let A := layout S home
  let read := fun x : Words S ↦ observe A u F (x ∘ location v.toPlacement)
  have nextSlot (j) (inc : S.incident u j) :=
    short_reading v bin live own shown ok inc (short j)
  have slotValue (j) (inc : S.incident u j) (x) (hx : x ∈ joined S false) (i) :
      read x (slot n j i) = marker (atNode S u x) (S.slot u j) i :=
    congrFun ((observe_port A u F _ j).trans ((nextSlot j inc).2 x hx)) i
  have nativeValue (a) (ha : a ∈ native A u) :
      ∃ b, ∀ x, read x (label k a) = atNode S u x b := by
    have loc : home a = u := (Finset.mem_filter.mp ha).2
    obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp ((own a u).mpr loc)
    refine ⟨b,fun x ↦ ?_⟩
    unfold read
    rw [observe_native,ite_eq_left ha]
    exact congrArg x (location_eq v.toPlacement eq)
  constructor
  · intro j inc
    rw [(nextSlot j inc).1]
    have sh := short j
    cases he : S.slot u j <;> simp [he,Slot.short,Signed.arity] at sh ⊢
  let rel := fun a b ↦ ∃ x ∈ joined S false, a = atNode S u x ∧ b = read x
  refine ⟨⟨rel,?_,?_,?_,?_,?_⟩⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := extendRow v live u _ ha
    refine ⟨read x,⟨_,?_,rfl⟩,x,hx,rfl,rfl⟩
    rw [← shown v.toPlacement]
    exact ⟨x,hx,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [← shown v.toPlacement] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨_,(mem_joined.mp hx).1 u,x,hx,rfl,rfl⟩
  · rintro i (⟨a,ha,rfl⟩|⟨j,inc,t,ht,rfl⟩)
    · obtain ⟨b,eq⟩ := nativeValue a ha
      refine ⟨b,?_⟩
      rintro _ _ ⟨x,hx,rfl,rfl⟩
      exact eq x
    change t.val < count (F j).d at ht
    rw [(nextSlot j inc).1] at ht
    have sh := short j
    cases he : S.slot u j with
    | empty => simp [he,count,Signed.arity] at ht
    | triple => simp [he,Slot.short] at sh
    | single a =>
      have z : t = 0 := Fin.ext (by simp [he,count,Signed.arity] at ht; omega)
      subst t
      refine ⟨a,?_⟩
      rintro _ _ ⟨x,hx,rfl,rfl⟩
      rw [slotValue j inc x hx,he]
      rfl
  · intro a
    cases nm : S.name u a with
    | some i =>
      have eq := (v.inverse ..).mp nm
      have nativeI : i ∈ native A u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(own i u).mp (by simp [eq])⟩
      refine ⟨label k i,.inl ⟨i,nativeI,rfl⟩,?_⟩
      rintro _ _ ⟨x,hx,rfl,rfl⟩
      unfold read
      rw [observe_native,ite_eq_left nativeI]
      exact congrArg x (location_eq v.toPlacement eq)
    | none =>
      have virtual : ¬∀ j, a ∉ (S.slot u j).uses := by rw [← v.partition,nm]; simp
      push Not at virtual
      obtain ⟨j,hj⟩ := virtual
      have inc : S.incident u j := by
        by_contra off
        rw [v.off u j off] at hj
        exact hj
      have sh := short j
      cases he : S.slot u j with
      | empty => rw [he] at hj; exact hj.elim
      | triple => simp [he,Slot.short] at sh
      | single b =>
        rw [he] at hj
        obtain rfl : a = b := hj
        refine ⟨slot n j 0,.inr ⟨j,inc,0,?_,rfl⟩,?_⟩
        · change (0:Fin 3).val < count (F j).d
          rw [(nextSlot j inc).1,he]
          simp [count,Signed.arity]
        rintro _ _ ⟨x,hx,rfl,rfl⟩
        rw [slotValue j inc x hx,he]
        rfl
  intro i off y hy
  obtain ⟨x,_,ha⟩ := ((represents ok).extends_all y).mp hy
  rcases sites i with ⟨a,rfl⟩|⟨j,t,rfl⟩
  · exact (ha.1 a).trans (ite_eq_right fun h ↦ off (.inl ⟨a,h,rfl⟩))
  have readPort := ha.2 j
  by_cases inc : A.meets u j
  · rw [ite_eq_left inc] at readPort
    exact readPort.1 t (le_of_not_gt fun h ↦ off (.inr ⟨j,inc,t,h,rfl⟩))
  rw [ite_eq_right inc] at readPort
  exact congrFun readPort t

theorem casesOfCenter (model : Model T S) (proof : preciseTree S ∧ singletonLive S)
    (own : Owns S home) (ok : sound (layout S home) u F (Binary.rowSpace T))
    (ok' : sound (layout S home) u G (dual (Binary.rowSpace T))) :
    PathTest.IsGraphic (seen (layout S home) u F (Binary.rowSpace T)) ∨
    PathTest.IsGraphic (seen (layout S home) u G (dual (Binary.rowSpace T))) ∨
    exception (layout S home) u (bundled (layout S home) u F)
      (seen (layout S home) u F (Binary.rowSpace T)) := by
  obtain ⟨ker,row⟩ := modelWords model
  have shape := model.1.shape u
  have cert := proof.1 u
  cases d : S.display u with
  | graphic v H =>
    left
    apply graphic model.1 own row ok
    apply visibleAt model.1 model.2.1
    refine from_graph H ?_ (by simp)
    simp [bag,d,cycles,PathTest.incidence_tension]
  | cographic v H =>
    rw [d] at shape
    right
    left
    apply graphic model.1 own ker ok'
    apply visibleAt model.1 model.2.1
    refine from_graph H ?_ (fun _ ↦ shape.2.2)
    simp [bag,d,cycles]
  | matrix r B =>
    rw [d] at shape cert
    obtain ⟨C,eq,kind⟩ := cert
    obtain ⟨few,⟨pad⟩⟩ := matrix_node model.1 model.2.1 proof.2 own row ok shape.2.2
    have same : bag S false u = Binary.rowSpace B := by simp [bag,d,cycles]
    rw [same] at pad
    rcases display_cases C eq kind with small|par
    · exact .inl (pad.graphic small)
    have labels := pad.labels par
    exact .inr (.inr ⟨parallel_rank labels,few,labels⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
