import GeneralDeltaIP.AstraTree.Partition
import GeneralDeltaIP.AstraTree.Counting

/-! # Orienting light shores and applying Lemma 4.2 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Finset

variable {n : ℕ} {A : Tree n} {v w o : A.Vertex} {i j : A.Edge}
  {p q r : Option A.Edge} {D g k W B c : ℕ} {L : Space n}


theorem complement_side (A : Tree n) (v : A.Vertex) (i : A.Edge) :
    A.side v i = A.side A.T.root i ∨ A.side v i = (A.side A.T.root i)ᶜ := by
  simp only [side,away_root]
  unfold away
  split
  · right
    ext; simp
  exact .inl rfl

theorem light_center
    (h : ∀ i, Light L (A.side A.T.root i) c ∨ Light L (A.side A.T.root i)ᶜ c) :
    ∃ v, ∀ i ∈ A.incident v, Light L (A.side v i) c := by
  by_contra! missing
  choose f inc fail using missing
  have sides (i : A.Edge) :
      Light L (A.side (A.T.parent i) i) c ∨ Light L (A.side (A.T.child i) i) c := by
    have e : A.side (A.T.child i) i = (A.side A.T.root i)ᶜ := by ext; simp [side]
    rw [e]
    simpa only [side,away_parent,away_root] using h i
  have unique : Function.Injective f := by
    intro x y same
    have h₁ := inc x
    have h₂ := fail x
    rw [same] at h₁ h₂
    have single (i : A.Edge) (x y : A.Vertex) (a : i ∈ A.incident x) (b : i ∈ A.incident y)
        (u : ¬ Light L (A.side x i) c) (v : ¬ Light L (A.side y i) c) : x = y := by
      have := sides i
      rcases mem_incident.mp a with rfl|rfl <;> rcases mem_incident.mp b with rfl|rfl <;> tauto
    exact single _ _ _ h₁ (inc y) h₂ (fail y)
  have surj := Finite.surjective_of_injective (A.T.injective.comp unique)
  obtain ⟨x,hx⟩ := surj A.T.root
  exact A.T.not_root (f x) hx

theorem light_all (h : ∀ i ∈ A.incident v, Light L (A.side v i) c) (i : A.Edge) :
    Light L (A.side v i) c := by
  obtain ⟨j,hj,le⟩ := A.inside_branch v i
  obtain ⟨m,Q,q,r⟩ := h j hj
  have sub : A.side v i ⊆ A.side v j := fun _ ha ↦ mem_on.mpr (le (mem_on.mp ha))
  exact ⟨m,Q,q,fun x hx ↦ r x (pad_eq.mpr fun a ha ↦ pad_eq.mp hx a fun t ↦ ha (sub t))⟩

theorem lightCriterion : criterion := by
  intro n T L a k W c order h
  obtain ⟨v,hv⟩ := light_center h
  apply (inf'_le _ (mem_univ v)).trans
  apply max_le (one_le_pow₀ (by omega))
  refine Finset.sup_le fun i _ ↦ ?_
  have ord : cutOrder L (T.side v i) ≤ k := by
    rcases T.complement_side v i with e|e
    · rw [e]; exact order i
    rw [e]
    have f (X : Set (Fin n)) (e : X = (↑(T.side T.T.root i) : Set (Fin n))ᶜ) :
        cutOrder L X ≤ k := by
      subst X
      exact (cutOrder_compl L (T.side T.T.root i)).le.trans (order i)
    exact f _ (by ext; simp)
  obtain ⟨m,Q,q,r⟩ := light_all hv i
  exact ((counting L a _ W c Q q (fun _ hx ↦ r _ (Proj.known hx))).1.le).trans
    (Nat.pow_le_pow_right (by omega) ord)

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree
