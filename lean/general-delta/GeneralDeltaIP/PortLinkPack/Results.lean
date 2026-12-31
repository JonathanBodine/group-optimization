import GeneralDeltaChallenges.PortLinks
import GeneralDeltaIP.Mirror.Basic

/-! # Projecting disjoint bad sets of the dart lift to physical sites -/

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Finset Matrix GroupOptimization.GeneralDeltaIP.Flow Gain.Reading

variable {N t : ℕ} {A : Matrix (Fin N) (Fin t) ℤ}

private theorem dart_ban {e : Dart (Fin t)} (h : e ∈ links A)
    {x y : State (Fin t)} (go : e.Goes x y) : (physical A).ban x (mate y) := by
  obtain ⟨r,hr⟩ := h
  have neg : -atom e.head = unit (mate e.head) := by
    funext i
    cases hb : e.head.2 <;> simp [atom,sgn,unit,mate,Stable.Box.act,hb,apply_ite Neg.neg]
  have ban : (physical A).ban e.tail (mate e.head) := by
    refine ⟨e.diff,r,?_⟩
    rw [hr,Dart.val,sub_eq_add_neg,neg]
    funext i
    simp [atom,sgn,unit,Stable.Box.act]
  rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ban
  rw [show mate (mate e.tail) = e.tail from (lift (links A)).inv _]
  exact (physical A).symm ban

private def sites (S : Finset (State (Fin t))) : Finset (Fin t) :=
  univ.filter fun i ↦ (i,true) ∈ S

private theorem unbalanced {S : Finset (State (Fin t))}
    (stable : (lift (links A)).Stable S) (bad : (lift (links A)).Bad S) :
    ¬ Stable.Clause.Balanced (physical A) (sites S) := by
  rintro ⟨c,ok⟩
  have mem {v : State (Fin t)} (h : v ∈ S) : v.1 ∈ sites S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases v with ⟨i,_|_⟩
    · exact stable _ h
    exact h
  let truth := fun v : State (Fin t) ↦ c v.1 == v.2
  have edge {x y : State (Fin t)} (hx : x ∈ S) (hy : y ∈ S)
      {e : Dart (Fin t)} (he : e ∈ links A) (go : e.Goes x y) :
      truth x = truth y := by
    have law : ∀ a b d : Bool, a ≠ (b == !d) → a = (b == d) := by decide
    exact law _ _ _ (ok x (mate y) (mem hx) (mem (stable _ hy)) (dart_ban he go))
  have same {r u v} (p : (lift (links A)).Walk S r u v) : truth u = truth v := by
    induction p with
    | here => rfl
    | step hu adj tail ih =>
      obtain ⟨e,he,go|go⟩ := adj
      · exact (edge hu tail.left he go).trans ih
      exact (edge tail.left hu he go).symm.trans ih
  obtain ⟨_,⟨i,b⟩,_,_,_,p⟩ := bad
  have eq := same p
  change (c i == b) = (c i == !b) at eq
  cases b <;> cases h : c i <;> simp [h] at eq

theorem packing : Packing := by
  intro N t q A bound family good dis
  let e := (family.equivFinOfCardEq rfl).symm
  apply bound (fun i ↦ sites (e i).val)
  · intro i j ne
    have diff : (e i).val ≠ (e j).val := fun h ↦ ne (e.injective (Subtype.ext h))
    have apart := dis _ (e i).property _ (e j).property diff
    exact disjoint_left.mpr fun _ hi hj ↦
      disjoint_left.mp apart (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro i
  have h := good _ (e i).property
  exact unbalanced h.2.1 h.2.2

end GroupOptimization.GeneralDeltaIP.PortLinks
