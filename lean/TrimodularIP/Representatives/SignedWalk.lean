import TrimodularIP.Representatives.ExchangeBounds

/-! # Signed walks

A lifted walk records a sign at every vertex. A contradictory walk returns
to its starting vertex with the opposite sign.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives

open Finset Function
open scoped Classical

variable {κ : Type} {E : κ → κ → ℤ → Prop} {a b d : κ} {s t u z : ℤ}
  {m n i j : ℕ} {v : ℕ → κ} {w : ℕ → ℤ}

def IsSign (s : ℤ) : Prop := s = 1 ∨ s = -1

theorem IsSign.neg (hs : IsSign s) : IsSign (-s) := by unfold IsSign at *; omega

theorem IsSign.sq (hs : IsSign s) : s * s = 1 := by rcases hs with rfl|rfl <;> decide

theorem IsSign.mul (hs : IsSign s) (ht : IsSign t) : IsSign (s * t) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> unfold IsSign <;> decide

theorem IsSign.cases (hs : IsSign s) (ht : IsSign t) : t = s ∨ t = -s := by
  unfold IsSign at *; omega

theorem IsSign.ne (hs : IsSign s) : s ≠ 0 := by unfold IsSign at *; omega

structure SignedEdges (E : κ → κ → ℤ → Prop) : Prop where
  symm : ∀ {a b z}, E a b z → E b a z
  sign : ∀ {a b z}, E a b z → IsSign z

def SolvesSigns (E : κ → κ → ℤ → Prop) (σ : κ → ℤ) : Prop :=
  (∀ j, IsSign (σ j)) ∧ ∀ a b z, E a b z → σ a * σ b = z

structure Trace (E : κ → κ → ℤ → Prop) (n : ℕ) (v : ℕ → κ) (w : ℕ → ℤ) : Prop where
  sign : ∀ i ≤ n, IsSign (w i)
  step : ∀ i < n, E (v i) (v (i+1)) (w i * w (i+1))

def Walk (E : κ → κ → ℤ → Prop) (n : ℕ) (a : κ) (s : ℤ) (b : κ) (t : ℤ) : Prop :=
  ∃ v w, Trace E n v w ∧ v 0 = a ∧ w 0 = s ∧ v n = b ∧ w n = t

theorem Trace.segment (h : Trace E n v w) (hi : i ≤ j) (hj : j ≤ n) :
    Walk E (j-i) (v i) (w i) (v j) (w j) := by
  refine ⟨fun k ↦ v (i+k), fun k ↦ w (i+k), ⟨fun k hk ↦ h.sign _ (by omega),
    fun k hk ↦ h.step (i+k) (by omega)⟩, rfl, rfl, ?_, ?_⟩ <;> simp [Nat.add_sub_of_le hi]

namespace Walk

theorem refl (E : κ → κ → ℤ → Prop) (a : κ) (hs : IsSign s) :
    Walk E 0 a s a s :=
  ⟨fun _ ↦ a, fun _ ↦ s, ⟨fun _ _ ↦ hs, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩,
    rfl, rfl, rfl, rfl⟩

theorem one (hs : IsSign s) (ht : IsSign t) (e : E a b (s * t)) :
    Walk E 1 a s b t := by
  refine ⟨fun i ↦ if i = 0 then a else b, fun i ↦ if i = 0 then s else t,
    ⟨fun i _ ↦ ?_, fun i hi ↦ ?_⟩, rfl, rfl, rfl, rfl⟩
  · split <;> assumption
  · have : i = 0 := by omega
    simpa [this] using e

theorem neg (h : Walk E n a s b t) : Walk E n a (-s) b (-t) := by
  obtain ⟨v,w,h,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨v, fun i ↦ -w i, ⟨fun i hi ↦ (h.sign i hi).neg,
    fun i hi ↦ by simpa using h.step i hi⟩, rfl, rfl, rfl, rfl⟩

theorem symm (h : Walk E n a s b t) (he : SignedEdges E) : Walk E n b t a s := by
  obtain ⟨v,w,h,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨fun i ↦ v (n-i), fun i ↦ w (n-i), ⟨fun i _ ↦ h.sign _ (Nat.sub_le _ _),
    fun i hi ↦ ?_⟩, rfl, rfl, by simp, by simp⟩
  have e := he.symm (h.step (n-(i+1)) (by omega))
  rwa [show n-(i+1)+1 = n-i by omega, mul_comm] at e

theorem trans (h : Walk E m a s b t) (k : Walk E n b t d u) : Walk E (m+n) a s d u := by
  obtain ⟨v,w,h,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨v',w',k,hv,hw,rfl,rfl⟩ := k
  let V := fun i ↦ if i ≤ m then v i else v' (i-m)
  let W := fun i ↦ if i ≤ m then w i else w' (i-m)
  have ev (i) (hi : m ≤ i) : V i = v' (i-m) := by
    rcases hi.eq_or_lt with rfl|h'
    · simp [V, hv]
    · simp [V, not_le.mpr h']
  have ew (i) (hi : m ≤ i) : W i = w' (i-m) := by
    rcases hi.eq_or_lt with rfl|h'
    · simp [W, hw]
    · simp [W, not_le.mpr h']
  refine ⟨V, W, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, by simp [V], by simp [W],
    by rw [ev _ (by omega), Nat.add_sub_cancel_left], by rw [ew _ (by omega), Nat.add_sub_cancel_left]⟩
  · by_cases h' : i ≤ m
    · simpa [W, h'] using h.sign _ h'
    rw [ew _ (by omega)]
    exact k.sign _ (by omega)
  · by_cases h' : i < m
    · simpa only [V, W, ite_eq_left h'.le, ite_eq_left (show i + 1 ≤ m from h')] using h.step i h'
    rw [ev _ (by omega), ev _ (by omega), ew _ (by omega), ew _ (by omega),
      show i+1-m = i-m+1 by omega]
    exact k.step _ (by omega)

theorem follows (h : Walk E n a s b t) {σ : κ → ℤ} (hs : SolvesSigns E σ) :
    s * σ a = t * σ b := by
  obtain ⟨v,w,h,rfl,rfl,rfl,rfl⟩ := h
  suffices ∀ i ≤ n, w 0 * σ (v 0) = w i * σ (v i) from this n le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (by omega)]
    have e := hs.2 _ _ _ (h.step i hi)
    calc
      _ = (w i * σ (v i)) * (σ (v (i+1)) * σ (v (i+1))) := by rw [(hs.1 _).sq, mul_one]
      _ = w i * (σ (v i) * σ (v (i+1))) * σ (v (i+1)) := by ring
      _ = _ := by rw [e, ← mul_assoc, (h.sign _ (by omega)).sq, one_mul]

end Walk

def ContradictionAt (E : κ → κ → ℤ → Prop) (n : ℕ) : Prop :=
  ∃ a s, Walk E n a s a (-s)

private def Linked (E : κ → κ → ℤ → Prop) (a b : κ) : Prop :=
  ∃ n t, IsSign t ∧ Walk E n a 1 b t

private theorem linked_extend (h : Linked E d a) (hs : SignedEdges E) (e : E a b z) :
    Linked E d b := by
  obtain ⟨n, t, ht, h⟩ := h
  exact ⟨n+1, t*z, ht.mul (hs.sign e), h.trans (Walk.one ht (ht.mul (hs.sign e))
    (by rwa [← mul_assoc, ht.sq, one_mul]))⟩

theorem SignedEdges.solve (hs : SignedEdges E) (h : ∀ n, ¬ ContradictionAt E n) :
    ∃ σ, SolvesSigns E σ := by
  have roots (a : κ) : ∃ d, Linked E d a :=
    ⟨a, 0, 1, Or.inl rfl, Walk.refl _ _ (.inl rfl)⟩
  let root := fun a ↦ Classical.choose (roots a)
  have hr (a) : Linked E (root a) a := Classical.choose_spec (roots a)
  have eq {a b z} (e : E a b z) : root a = root b := by
    have he : (fun d ↦ Linked E d a) = (fun d ↦ Linked E d b) := by
      ext d
      exact ⟨fun h' ↦ linked_extend h' hs e, fun h' ↦ linked_extend h' hs (hs.symm e)⟩
    unfold root
    congr 1
  choose n σ ht hw using (show ∀ a, ∃ n t, IsSign t ∧ Walk E n (root a) 1 a t from hr)
  refine ⟨σ, ht, fun a b z e ↦ ?_⟩
  have ha := hw a
  rw [eq e] at ha
  have he := (ht a).mul (hs.sign e)
  have hstep := ha.trans (Walk.one (ht a) he (by rwa [← mul_assoc, (ht a).sq, one_mul] :
    E a b (σ a * (σ a * z))))
  rcases (ht b).cases he with h'|h'
  · rw [← h', ← mul_assoc, (ht a).sq, one_mul]
  · rw [h'] at hstep
    exact (h _ ⟨_, _, hstep.trans ((hw b).neg.symm hs)⟩).elim

structure Shortest (E : κ → κ → ℤ → Prop) (n : ℕ) (v : ℕ → κ) (w : ℕ → ℤ)
    : Prop extends Trace E n v w where
  closed : v n = v 0
  opposite : w n = -w 0
  minimal : ∀ m < n, ¬ ContradictionAt E m

theorem SignedEdges.shortest (hs : SignedEdges E) (h : ¬∃ σ, SolvesSigns E σ) :
    ∃ n v w, Shortest E n v w := by
  have hex : ∃ n, ContradictionAt E n := by
    by_contra! he
    exact h (hs.solve he)
  obtain ⟨a,s,v,w,ht,rfl,rfl,hv,hw⟩ := Nat.find_spec hex
  exact ⟨_,v,w,ht,hv,hw,fun _ hm ↦ Nat.find_min hex hm⟩

theorem Shortest.pos (h : Shortest E n v w) : 0 < n := by
  by_contra! hn
  have he := h.opposite
  rw [show n = 0 by omega] at he
  have hh := (h.sign 0 (by omega)).ne
  omega

/-- A shortcut must preserve the transported sign when it and the
forward arc together are shorter than the contradictory walk. -/
theorem Shortest.transport (h : Shortest E n v w) (hs : SignedEdges E)
    (hi : i ≤ j) (hj : j ≤ n) (hm : j-i+m < n)
    (hpath : Walk E m (v i) (w i) (v j) t) (ht : IsSign t) : t = w j := by
  rcases (h.sign j hj).cases ht with he|he
  · exact he
  rw [he] at hpath
  have hw := hpath.neg.symm hs
  rw [neg_neg] at hw
  exact (h.minimal _ hm ⟨_, _, (h.segment hi hj).trans hw⟩).elim

theorem Shortest.distance (h : Shortest E n v w) (hs : SignedEdges E)
    (hi : i ≤ j) (hj : j ≤ n) (hm : j-i+m < n)
    (hpath : Walk E m (v i) (w i) (v j) t) (ht : IsSign t) : j-i ≤ m := by
  rw [h.transport hs hi hj hm hpath ht] at hpath
  have hw := ((h.segment (Nat.zero_le i) (hi.trans hj)).trans hpath).trans (h.segment hj le_rfl)
  rw [h.closed, h.opposite] at hw
  by_contra! hlt
  exact h.minimal _ (by omega : i-0+m+(n-j) < n) ⟨_, _, hw⟩

end GroupOptimization.TrimodularIP.Representatives
