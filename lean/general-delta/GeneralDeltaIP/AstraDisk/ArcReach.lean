import GeneralDeltaIP.AstraDisk.ShortArc

/-! # Reaching another vertex by a subarc of the union of two arcs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric
open scoped Classical OnePoint

namespace Village

variable {x y z w : Sphere} {A B C D U W : Set Sphere} {p q : Plane} {r : ℝ}

lemma part (a : Arc x y A) (m : z ∈ A) (ne : x ≠ z) :
    ∃ C ⊆ A, Arc x z C := by
  by_cases e : z = y
  · exact ⟨_,Subset.rfl,e.symm ▸ a⟩
  obtain ⟨P,Q,h,_,rfl,_⟩ := a.split ⟨m,fun l ↦ l.elim ne.symm e⟩
  exact ⟨P,subset_union_left,h⟩

def reach (U : Set Sphere) (x y : Sphere) := x = y ∨ ∃ A ⊆ U, Arc x y A

lemma extend (a : reach U x y) (s : B ⊆ U) (b : Arc y z B)
    (off : ∃ v, v ∉ U) : reach U x z := by
  rcases a with rfl|⟨A,m,a⟩
  · exact .inr ⟨B,s,b⟩
  by_cases ne : x = z
  · exact .inl ne
  right
  by_cases k : z ∈ A
  · obtain ⟨P,l,p⟩ := part a k ne
    exact ⟨_,l.trans m,p⟩
  obtain ⟨w,t,P,l,p,q⟩ := b.reverse.until a.closed a.right k
  by_cases eq : x = w
  · exact ⟨_,l.trans s,eq.symm ▸ p.reverse⟩
  obtain ⟨Q,r,f⟩ := part a t eq
  have sub := union_subset (r.trans m) (l.trans s)
  refine ⟨_,sub,f.concatenate p.reverse (fun z g d ↦ q ⟨d,r g⟩) ?_⟩
  obtain ⟨v,h⟩ := off
  exact ⟨v,fun i ↦ h (sub i)⟩

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
