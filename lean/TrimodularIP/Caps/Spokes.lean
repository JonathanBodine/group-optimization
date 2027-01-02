import TrimodularIP.Caps.Det
import TrimodularIP.Linkage.Multi

/-! # Joint selected lifts and the spoke bound (Claim 7.C) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {p : τ → ι} {c : Form n} {a b e o : τ} {r s t : κ}

omit [Fintype ι] in
theorem vertexJoint (hu : UnitRead D p u) (hv : Vertex D p u) : Joint D u := by
  refine ⟨p,hu,fun y hz hp ↦ hv y ?_⟩
  rintro i (⟨k,rfl⟩|hi)
  · exact hp k
  exact hz _ hi

variable [Fintype τ]

theorem optimalVertex (h : LocalData D F γ I) (hu : LiftFamily D I p u)
    (hg : Generic D c) (ho : Optimal D I c (∑ t, u t)) : Vertex D p u := by
  apply hg
  have le (y) (hy : Fixed D (pinned D p u) y) : 0 ≤ c y := by
    apply ho.tangent (hu.sum_nonneg h _) (hu.pinned_kernel h hy)
    exact fun i hi ↦ (hy i (.inr fun t ↦ hu.zero_sum h hi (mem_univ t))).ge
  intro y hy
  have hn : Fixed D (pinned D p u) (-y) := fun i hi ↦ by simp [hy i hi]
  exact le_antisymm (by simpa using le (-y) hn) (le y hy)

theorem selectedJoint [Fintype κ] (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hu : Selected D I p u c) (hg : Generic D c)
    (ht : ∀ T ⊆ univ.image p, ¬ Marked D I T) : Joint D u := by
  apply vertexJoint (hu.1.unit h)
  apply optimalVertex h hu.1 hg
  apply hu.optimal h
  intro r hr hs
  by_contra! hn
  obtain ⟨T,hT,hm⟩ := markedTriple h hx hr hn
  exact ht T (hT.trans hs) hm

/-- A row on three leaves a, b, e and a center o, with only a private. -/
def PrivateTrace (F : Matrix κ (Fin n) ℝ) (u : τ → Fin n → ℝ) (a b e o : τ) (r : κ) :=
  centered F r (u a) = 2/3 ∧ centered F r (u b) = -1/3 ∧
  centered F r (u e) = -1/3 ∧ centered F r (u o) = 2/3

set_option maxHeartbeats 800000 in
omit [Fintype τ] in
theorem spokeMinor (h : MassRows D F γ) (hu : Joint D u)
    (hr : PrivateTrace F u a b e o r) (hs : PrivateTrace F u b a e o s)
    (ht : PrivateTrace F u e a b o t) (f : ι ⊕ κ) :
    |(stacked D F *ᵥ (u a + u b + u e)) f| ≤ 3/2 := by
  obtain ⟨ha,hb,he,ho⟩ := hr
  obtain ⟨ia,ib,ie,io⟩ := hs
  obtain ⟨ja,jb,je,jo⟩ := ht
  have hb' := hu.minor h ![.inr r,.inr s,.inr t,f] ![a,b,e,o]
  norm_num [det4,Matrix.det_fin_three,stacked_center,ha,hb,he,ho,ia,ib,ie,io,ja,jb,je,jo] at hb'
  rw [mulVec_add,mulVec_add,Pi.add_apply,Pi.add_apply]
  obtain ⟨hl,hu'⟩ := abs_le.mp hb'
  rw [abs_le]
  constructor <;> linarith

omit [Fintype τ] in
theorem spokeExclusion (h : MassRows D F γ) (hu : Joint D u)
    (hr : PrivateTrace F u a b e o r) (hs : PrivateTrace F u b a e o s)
    (ht : PrivateTrace F u e a b o t) (j : κ)
    (ha : centered F j (u a) = 2/3) (hb : centered F j (u b) = 2/3)
    (he : centered F j (u e) = 2/3) : False := by
  have hl := spokeMinor h hu hr hs ht (.inr j)
  norm_num [stacked_center,ha,hb,he] at hl

theorem spokeBound [Fintype κ] (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hu : Selected D I p u c) (hg : Generic D c)
    (hfree : ∀ T ⊆ univ.image p, ¬ Marked D I T)
    (hr : PrivateTrace F u a b e o r) (hs : PrivateTrace F u b a e o s)
    (ht : PrivateTrace F u e a b o t) :
    (∀ f, |(stacked D F *ᵥ (u a + u b + u e)) f| ≤ 3/2) ∧
    ∀ j, centered F j (u a) = 2/3 → centered F j (u b) = 2/3 →
      centered F j (u e) = 2/3 → False := by
  have hj := selectedJoint h hx hu hg hfree
  exact ⟨spokeMinor h.rows hj hr hs ht,spokeExclusion h.rows hj hr hs ht⟩

end GroupOptimization.TrimodularIP.Caps
