import GeneralDeltaIP.FlowCone.Credit
import GeneralDeltaIP.FlowCone.Narrow

/-! # The signed cut cone and binary pricing agree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable [Fintype V]

theorem side_price (ind : SmallerPrice X.card) (hz : confined X f z)
    (ok : Feasible f z) (hs : wide X S) (hit : crosses S (f e))
    (tight : 2 * z e = load f z S)
    (price : ∀ x, Part f S e z x → 0 ≤ c ⬝ᵥ x) : 0 ≤ c ⬝ᵥ slice f S z := by
  have gap := hs.2
  obtain ⟨w,h⟩ := card_pos.mp (show 0 < (X ∩ Sᶜ).card by omega)
  have hw : w ∉ S := mem_compl.mp (mem_inter.mp h).2
  refine ind _ _ _ _ ?_ (confined_slice hw hz e) (feasible_slice hw ok hit tight)
    (fun x sub b flow ↦ price x (part hw hit sub b flow))
  have total : (X ∩ S).card + (X ∩ Sᶜ).card = X.card := by
    rw [← card_union_of_disjoint (by simp [disjoint_left]; exact fun _ _ h _ ↦ h)]
    congr 1
    ext
    simp
  have bound := card_insert_le w (X ∩ S)
  omega

theorem pay_slice (f : I → Dart V) (S : Finset V) (e : I) (t z : I → ℤ) :
    pay f S e t ⬝ᵥ slice f S z = pay f S e t ⬝ᵥ slice f Sᶜ z := by
  rw [pay_cost,pay_cost]
  apply sum_congr rfl
  intro i hi
  have cross := (mem_filter.mp hi).2
  rw [slice_cross cross,slice_cross ((crosses_compl _ _).mpr cross)]

theorem contractPrice : ContractPrice := by
  intro V I _ _ X f z c ind hz ok loc S e wide hit _ tight
  obtain ⟨t,left,right⟩ := credits loc S e
  have l := side_price ind hz ok wide hit tight (c := owner f S c - pay f S e t)
    (fun _ hx ↦ shifted hit left (fun x ha no ↦ by
      simpa using joint_nonneg ha (blank f Sᶜ e z) (fun i hi ↦ no i hi) loc) hx)
  have wide' : Cone.wide X Sᶜ := ⟨wide.2,by simpa using wide.1⟩
  have hit' := (crosses_compl _ _).mpr hit
  have tight' : 2 * z e = load f z Sᶜ := by rw [load_compl,tight]
  have r := side_price ind hz ok wide' hit' tight'
    (c := (c-owner f S c) - pay f Sᶜ e (-t))
    (fun _ hy ↦ shifted (t := -t) hit' right (fun y hb no ↦ by
      simpa using joint_nonneg (blank f S e z) hb
        (fun i hi ↦ (no i ((crosses_compl _ _).mpr hi)).symm) loc) hy)
  rw [pay_compl,sub_neg_eq_add,add_dotProduct] at r
  rw [sub_dotProduct,pay_slice] at l
  have eq := joint_cost f S (slice f S z) (slice f Sᶜ z) c
  rw [joint_slice] at eq
  omega

theorem cutCone : CutCone := by
  have induction (k : ℕ) : SmallerPrice k := by
    induction k with
    | zero =>
        intro V I _ _ X f z c h
        omega
    | succ k ih =>
        intro V I _ _ X f z c lt hz ok loc
        refine narrowPrice X f z c hz ok loc ?_
        intro y sub hy S e wide hit p tight
        have step : SmallerPrice X.card := by
          intro V I _ _ U f z c small
          exact ih U f z c (by omega)
        exact contractPrice X f y c step (hz.restrict sub) hy (loc.restrict sub) S e wide hit p tight
  intro V I _ _ f z c ok loc
  exact induction (Fintype.card V+1) univ f z c (by simp)
    (fun _ _ ↦ ⟨mem_univ _,mem_univ _⟩) ok loc

end GroupOptimization.GeneralDeltaIP.Flow.Cone
