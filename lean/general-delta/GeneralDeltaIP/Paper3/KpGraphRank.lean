import GeneralDeltaIP.Paper3.KpQuad

/-! # The rank obstruction for a clique carrying every gain -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

namespace Gain

variable {n s : ℕ} {S : Set (Fin k)} {Γ : Space (Fin k)}

omit [Fintype E] in
theorem pin_four (big : 4*k ≤ n)
    (list : GraphList U (fun z : Edge n × ↥Γ ↦ z.1.val.1)
      (fun z ↦ z.1.val.2) (fun z ↦ z.2.val)) (ch : PairRepair.chart Γ S) :
    ∃ (P : Set E) (e : Edge n → E) (b : S → E), Specified U e P ∧
      ∀ x ∈ center U P, ∀ i,
        x (b i) = x (e (first S big i)) + x (e (last S big i)) := by
  obtain ⟨γ,onto⟩ := directions ch
  obtain ⟨q,rows,all⟩ := list
  let pin (i : S) := q (first S big i,γ i)
  let e (i : Edge n) := q (i,0)
  let b (i : S) := q (last S big i,γ i)
  have read (x : Bits E) (p : Bits (Fin n)) (u : Bits (Fin k))
      (eq : ∀ i : Edge n × Γ, x (q i) = p i.1.val.1 + p i.1.val.2 + i.2.val ⬝ᵥ u)
      (i : Edge n) : x (e i) = difference n p i := by
    simpa [difference,sub_eq_add_neg,CharTwo.neg_eq,e] using eq (i,0)
  refine ⟨Set.range pin,e,b,specified_of ?_ ?_,?_⟩
  · intro x hx
    obtain ⟨p,u,eq⟩ := rows x hx.1
    exact ⟨p,read x p u eq⟩
  · intro p
    obtain ⟨u,eq⟩ := onto fun i ↦ difference n p (first S big i)
    obtain ⟨x,hx,val⟩ := all p u
    refine ⟨x,(mem_center_iff ..).mpr ⟨hx,?_⟩,read _ _ _ val⟩
    rintro _ ⟨i,rfl⟩
    unfold pin
    rw [val,eq]
    simp [difference,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.add_self_eq_zero]
  intro x hx i
  obtain ⟨p,u,eq⟩ := rows x hx.1
  have zero := ((mem_center_iff ..).mp hx).2 _ (Set.mem_range_self i)
  unfold pin at zero
  rw [eq] at zero
  have gain : (γ i).val ⬝ᵥ u = difference n p (first S big i) := by
    rw [add_comm] at zero
    simpa [difference,sub_eq_add_neg,CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left zero
  unfold b
  rw [eq,gain,read _ _ _ eq,read _ _ _ eq]
  simp only [difference,LinearMap.coe_mk,AddHom.coe_mk,sub_eq_add_neg,CharTwo.neg_eq]
  rw [add_comm]

theorem rank_bound (flag : nonregularity U ≤ s) (big : 4*k ≤ n)
    (list : GraphList U (fun z : Edge n × ↥Γ ↦ z.1.val.1)
      (fun z ↦ z.1.val.2) (fun z ↦ z.2.val)) :
    finrank (ZMod 2) Γ ≤ cliqueBound s := by
  obtain ⟨S,_,ch,dim⟩ := PairRepair.chartOn Γ Set.univ
    (fun w _ h ↦ funext fun i ↦ h i trivial)
  obtain ⟨P,e,b,spec,val⟩ := pin_four big list ch
  obtain ⟨J,sub,keep,total⟩ := completePins U n e P spec
  obtain ⟨A,form,_⟩ := form (show CompleteAt (center U J) e from ⟨keep.1,keep.2.2,total⟩)
  obtain ⟨D,small,edit⟩ := corrected s ((center_flag _ _).trans flag) form
  rw [← dim,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine le_trans (independent_errors (quad S big) D (fun i ↦ A.col (b i)) ?_
    (fun i ↦ edit (b i))) small
  intro i j t
  let a := quad S big (i,t)
  let x := fun k ↦ A a k
  have row : x ∈ center U J := (form.1 _).mpr ⟨Pi.single a 1,fun j ↦ by simp [x]⟩
  have keepP : x ∈ center U P := (mem_center_iff ..).mpr
    ⟨row.1,fun e he ↦ ((mem_center_iff ..).mp row).2 _ (sub he)⟩
  have edge (z) : x (e z) = difference n (Pi.single a 1) z := by
    change A.col (e z) a = _
    rw [form.2.1]
    simp [difference,Pi.single_apply,sub_eq_add_neg,CharTwo.neg_eq,eq_comm]
  change x (b j) = _
  rw [val x keepP,edge,edge]
  by_cases h : j = i <;> simpa [a,h] using quad_test S big i j t

end Gain

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
