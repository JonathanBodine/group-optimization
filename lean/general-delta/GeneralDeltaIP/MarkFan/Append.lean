import GeneralDeltaIP.MarkFan.Sort
import GeneralDeltaIP.MarkJoin.Basic

/-! # Appending the exterior routes at the sampled doors -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Mark.Fans

open Function
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {Y D E : Set ι}
    {m : ℕ} {l : Fin m → V} {f : ↥(doors G Y D) → Fin m} {J : ↥(doors G Y D) → Set V}
    {W P Q : Set V} {u v : V}

def append {H : Set V} (J : ↥H → Set V) (P : Set V) (u : V) : Set V :=
  P ∪ {x | ∃ h : u ∈ H, x ∈ J ⟨u,h⟩}

theorem connected (paths : Routes G Y D l f J) (sub : Dᶜ ⊆ E)
    (p : Joined G E P) (hu : u ∈ P) : Joined G E (append J P u) := by
  by_cases h : u ∈ doors G Y D
  · have eq : append J P u = P ∪ J ⟨u,h⟩ := by ext; simp [append,h]
    rw [eq]
    exact p.union ((paths.each ⟨u,h⟩).1.mono sub) ⟨u,hu,(paths.each ⟨u,h⟩).2.1⟩
  simpa [append,h] using p

theorem free (paths : Routes G Y D l f J) (inside : P ⊆ touches G D) (u : V) :
    Disjoint (append J P u) (Set.range l) := by
  apply Set.disjoint_left.mpr
  rintro x (h|⟨hu,h⟩) hit
  · exact Set.disjoint_left.mp paths.avoid hit (inside h)
  exact Set.disjoint_left.mp (paths.each ⟨u,hu⟩).2.2.2.1 h hit

theorem back (paths : Routes G Y D l f J) (hu : u ∈ P) {x : V}
    (h : x ∈ append J P u) (onD : x ∈ touches G D) : x ∈ P := by
  rcases h with p|⟨d,hit⟩
  · exact p
  have eq : x = u := (paths.each ⟨u,d⟩).2.2.1 ⟨hit,onD⟩
  exact eq.symm ▸ hu

theorem separate (paths : Routes G Y D l f J) (p : P ⊆ touches G D)
    (q : Q ⊆ touches G D) (hu : u ∈ P) (hv : v ∈ Q) (avoid : Disjoint W (doors G Y D))
    (sep : P ∩ Q ⊆ W) : append J P u ∩ append J Q v ⊆ W := by
  rintro x ⟨h,k⟩
  by_cases hit : x ∈ touches G D
  · exact sep ⟨back paths hu h hit,back paths hv k hit⟩
  obtain ⟨du,pu⟩ := h.resolve_left (fun a ↦ hit (p a))
  obtain ⟨dv,qv⟩ := k.resolve_left (fun a ↦ hit (q a))
  have ne : (⟨u,du⟩ : ↥(doors G Y D)) ≠ ⟨v,dv⟩ := by
    intro eq
    have same : u = v := congrArg Subtype.val eq
    exact Set.disjoint_left.mp avoid (sep ⟨hu,same.symm ▸ hv⟩) du
  exact (Set.disjoint_left.mp (paths.apart _ _ ne) pu qv).elim

theorem endEdge (paths : Routes G Y D l f J) (sub : Dᶜ ⊆ E)
    (P : Set V) (u : V) (lt : foot f u < m) :
    ∃ x ∈ append J P u, Near G E x (l ⟨foot f u,lt⟩) := by
  have h := foot_lt.mp lt
  obtain ⟨x,hx,edge⟩ := (paths.each ⟨u,h⟩).2.2.2.2
  have eq : (⟨foot f u,lt⟩ : Fin m) = f ⟨u,h⟩ := Fin.ext (dite_eq_left h)
  rw [eq]
  exact ⟨x,.inr ⟨h,hx⟩,edge.mono sub⟩

end GroupOptimization.GeneralDeltaIP.Mark.Fans
