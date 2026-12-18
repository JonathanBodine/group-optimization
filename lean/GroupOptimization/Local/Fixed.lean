module

public import GroupOptimization.Local.Increase
public import GroupOptimization.Local.Offers

/-!
# Fixing a family of switchable tables

A fixed block of tables uses its chosen labels, with the option of switching
any subset to alternate labels within a total penalty budget. Combining this
block with arbitrary choices at other tables is the shared step of the local
transversal and isolation arguments in Paper I, Section 6.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] {d : ℕ}
variable {I J B : Finset ι} {L : Finset (Finset V)} {F : Finset V → ℝ}
variable {Y X : Finset V} {a b : ι → G} {u : G} {P α : ℝ}

/-- Use alternative b in place of a at the indicated indices. -/
def switch {γ : Type*} (a b : ι → γ) (B : Finset ι) (j : ι) :=
  if j ∈ B then b j else a j

theorem sum_switch (h : B ⊆ I) (a b : ι → G) :
    ∑ j ∈ I, switch a b B j = (∑ j ∈ I, a j) + ∑ j ∈ B, (b j - a j) := by
  have he (j) : switch a b B j = a j + if j ∈ B then b j - a j else 0 := by
    by_cases hj : j ∈ B <;> simp [switch, hj]
  simp_rw [he]
  rw [sum_add_distrib, ← sum_subset h (f := fun j ↦ if j ∈ B then b j - a j else 0)
    (fun j _ hj ↦ by simp [hj])]
  exact congrArg ((∑ j ∈ I, a j) + ·) (sum_congr rfl fun j hj ↦ by simp [hj])

namespace Menu

variable {M : Menu V G ι d}

/-- Switchable choices at Y. Outside I their reference labels agree with the
defaults. The costs of a whole block of switches are bounded jointly. -/
structure Fixed (M : Menu V G ι d) (J I : Finset ι) (Y : Finset V) (u : G)
    (a b : ι → G) (P : ℝ) : Prop where
  sub : I ⊆ J
  label : M.value J Y a = u
  outside : ∀ j ∈ J, j ∉ I → a j = M.defaultLabel j Y
  priced : ∀ B ⊆ I, ∃ p, M.Choices I Y (switch a b B) p ∧ ∑ j ∈ I, p j ≤ P

omit [DecidableEq V] in
theorem fixed_of_cheap (hi : I ⊆ J) (he : M.value J Y a = u)
    (hout : ∀ j ∈ J, j ∉ I → a j = M.defaultLabel j Y)
    (ha : ∀ j ∈ I, M.Cheap j Y α (a j)) (hb : ∀ j ∈ I, M.Cheap j Y α (b j)) :
    M.Fixed J I Y u a b (I.card * α) := by
  refine ⟨hi, he, hout, fun B _ ↦ ?_⟩
  have hex (j) : ∃ p, j ∈ I → M.offer j Y (switch a b B j) p ∧ p ≤ α := by
    by_cases hj : j ∈ I
    · have hc : M.Cheap j Y α (switch a b B j) := by
        by_cases h : j ∈ B
        · simpa [switch, h] using hb j hj
        simpa [switch, h] using ha j hj
      obtain ⟨p, hp⟩ := hc
      exact ⟨p, fun _ ↦ hp⟩
    exact ⟨0, fun h ↦ (hj h).elim⟩
  choose p hp using hex
  refine ⟨p, fun j hj ↦ (hp j hj).1, ?_⟩
  simpa using sum_le_sum (s := I) (f := p) (g := fun _ ↦ α) (fun j hj ↦ (hp j hj).2)

/-- Any switch can be combined with any remaining choices at a set where the
fixed patterns agree. All costs and the exact label are accounted for. -/
theorem Fixed.combine (hf : M.Fixed J I Y u a b P) (h : M.Valid L J F)
    (hy : Y ∈ L) (hx : X ∈ L) (hs : ∀ j ∈ I, M.Same j X Y)
    (hB : B ⊆ I) {c : ι → G} {q : ι → ℝ} (hc : M.Choices (J \ I) X c q) :
    ∃ w p, M.Choices J X w p ∧
      M.value J X w =
        M.base X + (∑ j ∈ I, a j) + (∑ j ∈ J \ I, c j) + ∑ j ∈ B, (b j - a j) ∧
      (∑ j ∈ J, p j) ≤ P + ∑ j ∈ J \ I, q j := by
  obtain ⟨r, hr, hcost⟩ := hf.priced B hB
  refine ⟨switch c (switch a b B) I, switch q r I, fun j hj ↦ ?_, ?_, ?_⟩
  · by_cases hji : j ∈ I
    · rw [(h.depends j hj hx hy (hs j hji)).2]
      simpa [switch, hji] using hr j hji
    simpa [switch, hji] using hc j (mem_sdiff.mpr ⟨hj, hji⟩)
  · have hleft : (∑ j ∈ J \ I, switch c (switch a b B) I j) = ∑ j ∈ J \ I, c j :=
      sum_congr rfl fun j hj ↦ by simp [switch, (mem_sdiff.mp hj).2]
    have hright : (∑ j ∈ I, switch c (switch a b B) I j) = ∑ j ∈ I, switch a b B j :=
      sum_congr rfl fun j hj ↦ by simp [switch, hj]
    unfold value
    rw [← sum_sdiff hf.sub, hleft, hright, sum_switch hB]
    abel
  have hleft : (∑ j ∈ J \ I, switch q r I j) = ∑ j ∈ J \ I, q j :=
    sum_congr rfl fun j hj ↦ by simp [switch, (mem_sdiff.mp hj).2]
  have hright : (∑ j ∈ I, switch q r I j) = ∑ j ∈ I, r j :=
    sum_congr rfl fun j hj ↦ by simp [switch, hj]
  rw [← sum_sdiff hf.sub, hleft, hright, add_comm]
  exact add_le_add_left hcost _

/-- Cost of the reference set is bounded if the reference label is forbidden. -/
theorem Fixed.reward_le (hf : M.Fixed J I Y u a b P) (h : M.Valid L J F)
    (hy : Y ∈ L) {Z : Finset G} (hsafe : M.Safe L J F Z) (hu : u ∈ Z) : F Y ≤ P := by
  have hc : M.Choices (J \ I) Y a (fun _ ↦ 0) := by
    intro j hj
    obtain ⟨hj', hn⟩ := mem_sdiff.mp hj
    rw [hf.outside j hj' hn]
    exact h.defaults j hj' hy
  obtain ⟨w, p, hw, he, hp⟩ := hf.combine h hy hy (fun _ _ _ ↦ rfl) (empty_subset _) hc
  have hval : M.value J Y w = u := by
    rw [he, ← hf.label, value, ← sum_sdiff hf.sub, sum_empty]
    abel
  exact le_trans (hsafe Y hy w p hw (hval ▸ hu)) (by simpa using hp)

end Menu

end GroupOptimization.Positive.Local
