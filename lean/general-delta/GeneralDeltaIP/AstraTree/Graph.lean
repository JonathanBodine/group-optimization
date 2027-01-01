import GeneralDeltaChallenges.AstraTree
import GeneralDeltaIP.Paper4.Order

/-! # Components at a tree vertex and nesting of shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Finset

variable {n : ℕ} {A : Tree n} {v w o : A.Vertex} {i j : A.Edge}
  {p : Option A.Edge} {D g k W B c : ℕ} {L : Space n}

theorem edges (A : Tree n) : A.e ≤ A.m := by
  simpa using Fintype.card_le_of_injective _ A.T.injective

@[simp] theorem mem_incident : i ∈ A.incident v ↔ A.T.parent i = v ∨ A.T.child i = v := by
  simp [incident]

@[simp] theorem inc_parent : i ∈ A.incident (A.T.parent i) := by simp
@[simp] theorem inc_child : i ∈ A.incident (A.T.child i) := by simp
@[simp] theorem other_parent : A.other (A.T.parent i) i = A.T.child i := by simp [other]
@[simp] theorem other_child : A.other (A.T.child i) i = A.T.parent i := by
  simp [other,(A.T.distinct i).symm]
@[simp] theorem away_parent : A.away (A.T.parent i) i = A.T.branch i := by
  simp [away,A.T.outside]
@[simp] theorem away_child : A.away (A.T.child i) i = (A.T.branch i)ᶜ := by
  simp [away,A.T.inside]
@[simp] theorem away_root : A.away A.T.root i = A.T.branch i := by simp [away,A.T.start]
@[simp] theorem self_away : v ∉ A.away v i := by unfold away; split <;> simp_all

theorem other_inc (h : i ∈ A.incident v) : i ∈ A.incident (A.other v i) := by
  rcases mem_incident.mp h with rfl|rfl <;> simp

theorem other_away (h : i ∈ A.incident v) : A.other v i ∈ A.away v i := by
  rcases mem_incident.mp h with rfl|rfl <;> simp [A.T.inside,A.T.outside]

theorem flip (h : i ∈ A.incident v) : A.away (A.other v i) i = (A.away v i)ᶜ := by
  rcases mem_incident.mp h with rfl|rfl <;> simp

theorem stays (h : j ∈ A.incident w) (e : i ≠ j) :
    w ∈ A.away v i ↔ A.other w j ∈ A.away v i := by
  rcases mem_incident.mp h with rfl|rfl
  · rw [other_parent]; unfold away; split <;> simp [A.T.cut i j e]
  rw [other_child]; unfold away; split <;> simp [A.T.cut i j e]

theorem propagate (A : Tree n) (P : A.Vertex → Prop) (v) (h : P v)
    (move : ∀ w j, j ∈ A.incident w → P w → P (A.other w j)) : ∀ w, P w := by
  have e (i) : P (A.T.parent i) ↔ P (A.T.child i) := by
    constructor
    · intro g; simpa using move _ i inc_parent g
    intro g; simpa using move _ i inc_child g
  apply A.T.connected P _ e
  by_contra bad
  exact A.T.connected (fun x ↦ ¬ P x) bad (fun i ↦ not_congr (e i)) v h

theorem unique (A : Tree n) (v w : A.Vertex) :
    w = v ∨ ∃! i, i ∈ A.incident v ∧ w ∈ A.away v i := by
  refine A.propagate (fun w ↦ w = v ∨ ∃! i, i ∈ A.incident v ∧ w ∈ A.away v i)
    v (Or.inl rfl) ?_ w
  intro u j hj h
  by_cases e : u = v
  · subst u
    refine Or.inr ⟨j,⟨hj,other_away hj⟩,fun i hi ↦ ?_⟩
    by_contra he
    exact self_away ((stays hj he).mpr hi.2)
  by_cases t : A.other u j = v
  · exact Or.inl t
  have separate (i) (g : i ∈ A.incident v) : i ≠ j := by
    rintro rfl
    have f := mem_incident.mp g
    rcases mem_incident.mp hj with rfl|rfl <;> simp_all
  obtain ⟨i,⟨hi,hw⟩,one⟩ := h.resolve_left e
  exact Or.inr ⟨i,⟨hi,(stays hj (separate i hi)).mp hw⟩,
    fun k hk ↦ one k ⟨hk.1,(stays hj (separate k hk.1)).mpr hk.2⟩⟩

theorem opposite (h : i ∈ A.incident v) (q : j ∈ A.incident v)
    (a : w ∈ A.away v i) (b : w ∈ A.away v j) : i = j := by
  have e : w ≠ v := fun he ↦ self_away (he ▸ a)
  exact ((A.unique v w).resolve_left e).unique ⟨h,a⟩ ⟨q,b⟩

theorem same_side (h : o ∉ A.away v i) : A.away o i = A.away v i := by
  unfold away at *
  split_ifs <;> simp_all

theorem inside_branch (A : Tree n) (v : A.Vertex) (i : A.Edge) :
    ∃ j ∈ A.incident v, A.away v i ⊆ A.away v j := by
  by_cases h : i ∈ A.incident v
  · exact ⟨i,h,Subset.rfl⟩
  obtain ⟨z,r,s⟩ : ∃ z, i ∈ A.incident z ∧ z ∈ A.away v i := by
    unfold away
    split
    · exact ⟨_,inc_parent, mem_compl.mpr (A.T.outside i)⟩
    exact ⟨_,inc_child,A.T.inside i⟩
  have e : z ≠ v := fun t ↦ self_away (t ▸ s)
  obtain ⟨j,⟨hj,u⟩,_⟩ := (A.unique v z).resolve_left e
  have ne : i ≠ j := fun t ↦ h (t.symm ▸ hj)
  refine ⟨j,hj, fun x hx ↦ A.propagate (fun w ↦ w ∈ A.away v i → w ∈ A.away v j)
    z (fun _ ↦ u) ?_ x hx⟩
  intro w d hd hp hw
  by_cases d₁ : i = d
  · subst d
    have t := (stays r ne.symm).mp u
    rcases mem_incident.mp r with hz|hz <;> subst z <;>
      rcases mem_incident.mp hd with rfl|rfl <;> simp_all
  have k := (stays hd d₁).mpr hw
  by_cases d₂ : j = d
  · subst d
    rcases mem_incident.mp hj with rfl|rfl <;>
      rcases mem_incident.mp hd with rfl|rfl <;> simp_all
  exact (stays hd d₂).mp (hp k)

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree
