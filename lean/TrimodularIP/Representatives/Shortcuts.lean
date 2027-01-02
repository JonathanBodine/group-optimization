import TrimodularIP.Representatives.Ratio

/-! # Shortcuts in shortest contradictory walks -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {s t u z : ℤ}
  {E : κ → κ → ℤ → Prop} {m n l k : ℕ} {v : ℕ → κ} {w : ℕ → ℤ}

def Near (E : κ → κ → ℤ → Prop) (a b : κ) : Prop := a = b ∨ ∃ z, E a b z

omit [Fintype κ] in
theorem Near.symm (hn : Near E a b) (he : SignedEdges E) : Near E b a := by
  rcases hn with rfl|⟨z,h⟩
  · exact Or.inl rfl
  exact Or.inr ⟨z, he.symm h⟩

omit [Fintype κ] in
theorem Near.walk (hn : Near E a b) (he : SignedEdges E) (hs : IsSign s) :
    ∃ m ≤ 1, ∃ t, IsSign t ∧ Walk E m a s b t := by
  rcases hn with rfl|⟨z,h⟩
  · exact ⟨0,by decide,s,hs,Walk.refl E a hs⟩
  have ht := hs.mul (he.sign h)
  exact ⟨1, le_rfl, s*z, ht, Walk.one hs ht (by rwa [← mul_assoc, hs.sq, one_mul])⟩

omit [Fintype κ] in
theorem Shortest.noShortcut (hh : Shortest E n v w) (hl : l ≤ k) (hk : k ≤ n)
    (hpath : Walk E m (v l) (w l) (v k) (w k)) : k-l ≤ m := by
  have hw := ((hh.segment (Nat.zero_le l) (hl.trans hk)).trans hpath).trans (hh.segment hk le_rfl)
  rw [hh.closed, hh.opposite] at hw
  by_contra! hlt
  exact hh.minimal _ (by omega : l-0+m+(n-k) < n) ⟨_, _, hw⟩

omit [Fintype κ] in
theorem collapsed (hs : IsSign s) (ht : IsSign t) (h : (a = b ∧ s*t = 1) ∨ E a b (s*t)) :
    ∃ m ≤ 1, Walk E m a s b t := by
  rcases h with ⟨rfl,he⟩ | he
  · have hst : s = t := by
      rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num at *
    subst t
    exact ⟨0, by decide, Walk.refl E a hs⟩
  exact ⟨1,le_rfl,Walk.one hs ht he⟩

theorem Clique.short (hc : Clique (inside V B) F)
    (hs : IsSign s) (ht : IsSign t) (hu : IsSign u)
    (h1 : PairEdge (inside V B) F a b (s*t)) (h2 : PairEdge (inside V B) F b d (t*u)) :
    ∃ m ≤ 1, Walk (PairEdge V F) m a s d u := by
  have he := hc.compose h1 h2
  rw [show s*t*(t*u) = s*u by rw [mul_assoc, ← mul_assoc t, ht.sq, one_mul]] at he
  apply collapsed hs hu
  exact he.imp_right fun ⟨q,hq⟩ ↦ ⟨q,hq.out⟩

/-- Two edge witnesses in one connected ordinary piece supply a shortcut,
including in the wrap-around and length-two cases. -/
theorem Shortest.separate (hh : Shortest (PairEdge V F) n v w)
    (hg : UnitSpace (graph V F)) (hc : Clique (inside V B) F)
    (hl : l < k) (hk : k < n)
    (h1 : PairEdge (inside V B) F (v l) (v (l+1)) (w l*w (l+1)))
    (h2 : PairEdge (inside V B) F (v k) (v (k+1)) (w k*w (k+1))) : False := by
  have hs := pair_signed hg
  by_cases hadj : k = l+1
  · subst k
    obtain ⟨m,hm,hp⟩ := hc.short (hh.sign _ (by omega)) (hh.sign _ (by omega))
      (hh.sign _ (by omega)) h1 h2
    have := hh.noShortcut (by omega) hk hp
    omega
  by_cases hw : k-l+1 = n
  · have he : l = 0 := by omega
    subst l
    rw [show k+1 = n by omega, hh.closed, hh.opposite] at h2
    have h2' : PairEdge (inside V B) F (v 0) (v k) (w 0 * -w k) := by
      rw [show w 0 * -w k = w k * -w 0 by ring]
      exact (pair_signed hc.graphUnit).symm h2
    rw [mul_comm] at h1
    obtain ⟨m,hm,hp⟩ := hc.short (hh.sign _ (by omega)) (hh.sign _ (by omega))
      (hh.sign _ (by omega)).neg ((pair_signed hc.graphUnit).symm h1) h2'
    have heq := hh.transport hs (by omega) hk.le (by omega) hp (hh.sign _ hk.le).neg
    have := (hh.sign _ hk.le).ne
    omega
  have hn : Near (PairEdge V F) (v l) (v k) := by
    by_cases he : v l = v k
    · exact .inl he
    obtain ⟨q,hq⟩ := h1
    obtain ⟨r,hr⟩ := h2
    obtain ⟨z,u,hu⟩ := pair_exists hc.unit hc.conn hq.circ hr.circ he hq.left hr.left
    exact .inr ⟨z,u,hu.out⟩
  obtain ⟨m,hm,t,ht,hp⟩ := hn.walk hs (hh.sign _ (hl.trans hk).le)
  have := hh.distance hs hl.le hk.le (by omega) hp ht
  omega

end GroupOptimization.TrimodularIP.Representatives
