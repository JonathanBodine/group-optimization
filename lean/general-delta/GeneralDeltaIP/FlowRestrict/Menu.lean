import GeneralDeltaIP.FlowRestrict.Signs

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}


structure Good (r : ℕ) (C : Rule J) (H : AddSubgroup G) : Prop where
  pos : 0 < C.T
  ok : J.Ready r
  key : J.corrected C.F C.U C.π C.σ C.T H

def lower (H : AddSubgroup G) (a : G) : H := if h : a ∈ H then ⟨a,h⟩ else 0

theorem lower_val {a : G} {H : AddSubgroup G} (ha : a ∈ H) : (lower H a : G) = a := by
  simp [lower,ha]

variable (e : Fin g ≃ G) (D : ℕ) {C : Rule J} {H : AddSubgroup G}
  (p : Good r C H) (i : Fin J.s)

def read := (kept e D C i p.pos).orderEmbOfFin rfl

theorem mem (j) : read e D p i j ∈ kept e D C i p.pos :=
  (kept e D C i p.pos).orderEmbOfFin_mem rfl j

theorem onto {j} (h : j ∈ kept e D C i p.pos) : ∃ k, read e D p i k = j :=
  ((kept e D C i p.pos).range_orderEmbOfFin rfl).ge h

theorem zero_label : label C i (J.x i) = 0 := by
  simp [label,correction]

theorem inH {j} (hj : j ∈ kept e D C i p.pos) : label C i j ∈ H := by
  obtain ⟨d,v,t,w,hv,ht,_,unit,offers⟩ := closed e D C i p.pos p.ok (base e D C i p.pos) hj
  have ev := fun k ↦ step_even i p.ok (unit k).1 (unit k).2
  rw [shiftSum C i p.ok (a := J.x i) (t := t) ev univ
    (by rw [hv,add_sub_cancel]) (by rw [ht,add_sub_cancel]),zero_label,zero_add]
  apply H.sum_mem
  intro k _
  obtain ⟨u,hu,q,h,_⟩ := offers {k}
  have sig := shiftSum C i p.ok ev {k} q h
  rw [zero_label,zero_add,sum_singleton] at sig
  rw [← sig]
  by_cases ne : u = J.x i
  · rw [ne,zero_label];exact H.zero_mem
  obtain ⟨hi,_,inside,wt⟩ := (mem_filter.mp hu).2.resolve_left ne
  apply p.key i hi u (mem_filter.mp inside).2.2 (wt.trans (high e D C i p.pos))
  rw [Instance.move,q,sum_singleton,add_sub_cancel_left]
  exact (unit k).1

def menu : Menu H where
  size := (kept e D C i p.pos).card
  q j := J.move i (read e D p i j)
  h j := lower H (label C i (read e D p i j))
  c j := (J.T i).c (read e D p i j)
  valid j := by
    have bal (j) : (J.T i).q j 0 + (J.T i).q j 1 + (J.T i).q j 2 = 0 := (J.T i).valid j
    simp only [W,Set.mem_ofPred_eq,Instance.move,Pi.sub_apply]
    linarith [bal (read e D p i j),bal (J.x i)]
  distinct := by
    intro a b eq
    obtain ⟨q,h⟩ := Prod.mk.inj eq
    have l := congrArg (fun x : H ↦ x.val) h
    rw [lower_val (inH e D p i (mem e D p i a)),lower_val (inH e D p i (mem e D p i b)),
      label,label,Instance.contrib,Instance.contrib,q] at l
    exact (read e D p i).injective ((J.T i).distinct
      (Prod.ext (sub_left_inj.mp q) (sub_left_inj.mp (sub_left_inj.mp l))))

theorem mark_read (a) : ((menu e D p i).h a : G) = label C i (read e D p i a) :=
  lower_val (inH e D p i (mem e D p i a))

theorem sub_sum {α : Type} {S : Finset α} {f : α → H} :
    ((∑ k ∈ S, f k : H) : G) = ∑ k ∈ S, (f k : G) := map_sum H.subtype f S

theorem exchange : (menu e D p i).Exchange := by
  intro a b
  obtain ⟨d,v,t,w,hv,ht,hw,unit,offers⟩ := closed e D C i p.pos p.ok
    (mem e D p i a) (mem e D p i b)
  have ev := fun k ↦ step_even i p.ok (unit k).1 (unit k).2
  let z k := t k - correction C.π C.σ (emit (J.A i) (v k))
  have hz (k) : z k ∈ H := by
    obtain ⟨u,hu,q,h,_⟩ := offers {k}
    have sig := shiftSum C i p.ok ev {k} q h
    rw [sum_singleton] at sig
    change _ = _ + z k at sig
    rw [eq_sub_of_add_eq' sig.symm]
    exact
      H.sub_mem (inH e D p i hu) (inH e D p i (mem e D p i a))
  let s (k) : H := ⟨z k,hz k⟩
  have eq : (menu e D p i).q b - (menu e D p i).q a =
      (J.T i).q (read e D p i b) - (J.T i).q (read e D p i a) := by
    simp only [menu,Instance.move];abel
  refine ⟨d,v,s,w,hv.trans eq.symm,?_,hw,eq.symm ▸ unit,fun S ↦ ?_⟩
  · apply Subtype.ext
    rw [sub_sum,AddSubgroup.coe_sub,mark_read,mark_read,
      shiftSum C i p.ok (a := read e D p i a) (t := t) ev univ
        (by rw [hv,add_sub_cancel]) (by rw [ht,add_sub_cancel]),add_sub_cancel_left]
  obtain ⟨j,hj,q,h,c⟩ := offers S
  obtain ⟨l,rfl⟩ := onto e D p i hj
  refine ⟨_,⟨l,?_,?_,rfl⟩,c⟩
  · simp only [menu,Instance.move,q];abel
  apply Subtype.ext
  rw [AddSubgroup.coe_add,sub_sum,mark_read]
  apply (mark_read e D p i l).trans
  exact shiftSum C i p.ok ev S q h

theorem valid : Valid J.A (menu e D p) r := by
  refine ⟨fun i ↦ card_pos.mpr ⟨_,base e D C i p.pos⟩,exchange e D p,
    p.ok.valid.separate,fun i k h j ↦ ?_,p.ok.valid.packed⟩
  simp [menu,Instance.move,p.ok.valid.missing i k h]

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
