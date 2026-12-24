import TrimodularIP.Linkage.Nonvertex

/-! # Lemma 6.1, bordered minors on arbitrary finite lists of tested sites -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

variable [Fintype τ]

def SharedHit (F : Matrix κ (Fin n) ℝ) (u : τ → Fin n → ℝ) (K : Finset τ) :=
  ∃ j, ∃ s ∈ K, ∃ t ∈ K, s ≠ t ∧ centered F j (u s) = 2/3 ∧ centered F j (u t) = 2/3

def SharedPosition (D : Matrix ι (Fin n) ℤ) (u : τ → Fin n → ℝ) (K : Finset τ) :=
  ∃ i, ∃ s ∈ K, ∃ t ∈ K, s ≠ t ∧ position D i (u s) = 1 ∧ position D i (u t) = 1 ∧
    (4 ≤ K.card ∨ ∃ l ∈ K, position D i (u l) = 0)

omit [Fintype τ] in
theorem third (hk : 3 ≤ K.card) (hne : s ≠ t) : ∃ l ∈ K, l ≠ s ∧ l ≠ t := by
  obtain ⟨l,hl,ho⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s,t} : Finset τ).card < K.card by simp [hne]; omega)
  exact ⟨l,hl,by simpa using ho⟩

theorem Tests.witness (h : Tests D I c p u K) (hm : LocalData D F γ I)
    (hk : 3 ≤ K.card) (hno : ¬ Optimal D I c (∑ t, u t))
    (hc : Vertex D p u ∨ SharedHit F u K ∨ SharedPosition D u K) :
    ∃ d, Witness D I c p u K d := by
  by_cases hv : Vertex D p u
  · exact h.vertexCase hm hv hno
  rcases hc.resolve_left hv with ⟨j,s,hs,t,ht,hst,ha,hb⟩|⟨i,s,hs,t,ht,hst,ha,hb,hh⟩
  · obtain ⟨l,hl,hls,hlt⟩ := third hk hst
    exact h.shared hm hv (.hit j) hl hs ht hls hlt hst (h.bound_centered hm l j) (by linarith)
  have hmiss : ∃ l ∈ K, position D i (u l) = 0 := by
    rcases hh with h4|hmiss
    · obtain ⟨l,hl,hls,hlt⟩ := third hk hst
      obtain ⟨m,hm',ho⟩ := exists_mem_notMem_of_card_lt_card
        (show ({l,s,t} : Finset τ).card < K.card by simp [hls,hlt,hst]; omega)
      simp at ho
      exact ⟨l,hl,(h.binary hm l i).resolve_right fun h₃ ↦
        h.four hm hv hm' hl hs ht ho.1 ho.2.1 ho.2.2 hls hlt hst h₃ ha hb⟩
    exact hmiss
  obtain ⟨l,hl,h₀⟩ := hmiss
  exact h.shared hm hv (.pos i) hl hs ht (by rintro rfl; linarith)
    (by rintro rfl; linarith) hst (by linarith) (by linarith)

/-- The line description in the last clause expresses dimension one
without requiring a choice of coordinates on the kernel. -/
theorem borderedMinors (hm : LocalData D F γ I) (h : Tests D I c p u K)
    (hk : 3 ≤ K.card) (hno : ¬ Optimal D I c (∑ t, u t))
    (hc : Vertex D p u ∨ SharedHit F u K ∨ SharedPosition D u K) :
    ∃ r : Fin n → ℤ, let d := realVec r
      d ∈ kernel D I ∧ 0 < c d ∧ 0 ≤ realMat D *ᵥ ((∑ t, u t) - d) ∧
      (∀ J ⊆ K, Bounded D F (d - ∑ t ∈ J, u t)) ∧
      (∀ s ∈ K, Touches D u d s) ∧
      (Vertex D p u → Joint D (attachDir (-d) u)) ∧
      (¬ Vertex D p u → (∀ y, Fixed D (pinned D p u) y ↔ ∃ a : ℝ, y = a • d) ∧
        ∀ s ∈ K, Joint D (attachDir d (replaceLift d u s))) := by
  obtain ⟨d,hd⟩ := h.witness hm hk hno hc
  have hn : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨s,hs⟩ := hn
  obtain ⟨i,_,hi⟩ := hd.hits s hs
  have hp := hd.edge.pivot hi
  obtain ⟨r,rfl⟩ := hp.integral hm.rows
  refine ⟨r,hd.improves.1,hd.improves.2.1,h.feasible hm hd.improves hp,
    fun _ hj ↦ hd.edge.bordered hm.rows ⟨s,hs⟩ hd.hits hj,hd.hits,hd.joint,fun hv ↦
      ⟨fun y ↦ ⟨fun hy ↦ ?_,?_⟩,fun s hs ↦ hd.edge.adjusted (hd.hits s hs)⟩⟩
  · exact hd.edge.line y (fun t ↦ hy _ (.inl ⟨t,rfl⟩)) (fun i hi _ ↦ hy i (.inr hi))
  rintro ⟨a,rfl⟩ i hzi
  simp [hd.fixed hv i hzi]

end GroupOptimization.TrimodularIP.Linkage
