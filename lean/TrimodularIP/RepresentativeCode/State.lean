import TrimodularIP.RepresentativeCode.Job

/-! # Storage, correction and rank invariants of the list algorithm -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


theorem snoc {V : Submodule ℝ (Fin n → ℝ)} {I : Finset (Fin n)}
    {c c' c'' : Fin n → Fin p} {k : ℕ}
    (h : Recolors V I k c c') (e : Change V I c' c'') : Recolors V I (k + 1) c c'' := by
  induction h with
  | refl => exact .step e (.refl _)
  | step h _ ih => exact .step h (ih e)

namespace Job

variable (J : Job)

abbrev Rows := Mat ℤ J.n J.n

def span (Z : J.Rows) := Submodule.span ℝ (Set.range fun i ↦ realVec (projected J.I Z i))

def rank (Z : J.Rows) := Module.finrank ℝ (J.span Z)

structure State (c₀ : J.Color) (k : ℕ) where
  c : J.Color
  Z : J.Rows
  valid : Valid J.V J.I c
  listed : Listed J.V J.I J.S (charge J.b) J.δ Z
  padded : ∀ i : Fin J.n, k ≤ i.val → Z i = 0
  unit : ∀ i j, |Z i j| ≤ 1
  fixed : ∀ i d, colorRow J.I J.r c d ⬝ᵥ Z i = 0
  progress : J.witness c ≠ 0 → k ≤ J.rank Z
  count : ∃ t ≤ J.rank Z, Recolors J.V J.I t c₀ c

def initial {c₀ : J.Color} (h : Valid J.V J.I c₀) : J.State c₀ 0 where
  c := c₀
  Z := 0
  valid := h
  listed := by
    intro i
    exact ⟨by change realVec (0 : Fin J.n → ℤ) ∈ J.V; simp, .inl (by ext; simp [projected,hide])⟩
  padded := fun _ _ ↦ rfl
  unit := by simp
  fixed := fun _ _ ↦ dotProduct_zero _
  progress := fun _ ↦ Nat.zero_le _
  count := ⟨0,Nat.zero_le _,.refl _⟩

namespace State

variable {J} {c₀ : J.Color} {k : ℕ} (s : J.State c₀ k)

theorem rank_bound : J.rank s.Z ≤ Module.finrank ℝ J.W := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases (s.listed i).2 with e|h
  · simp [e]
  exact h.circuit.elementary.mem

theorem outside (he : J.witness s.c ≠ 0) : realVec (J.witness s.c) ∉ J.span s.Z := by
  have hz : J.span s.Z ≤ LinearMap.ker (Representatives.row (realVec (J.G s.c J.d))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change realVec (J.G s.c J.d) ⬝ᵥ realVec (hide J.I (s.Z i)) = 0
    rw [realVec_dot,(J.forms s.valid J.d).eval (s.listed i).1,s.fixed i J.d,Int.cast_zero]
  intro h
  have e : realVec (J.G s.c J.d) ⬝ᵥ realVec (J.witness s.c) = 0 := hz h
  rw [realVec_dot,Int.cast_eq_zero] at e
  exact ((J.witness_spec s.valid).resolve_left (fun h ↦ he h.1)).2 e

theorem finish (s : J.State c₀ J.n) : J.Done s.c := by
  apply J.done s.valid
  by_contra he
  have h : J.span s.Z = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact le_antisymm (by simpa using (J.span s.Z).finrank_le) (s.progress he))
  exact s.outside he (by rw [h]; trivial)

section
variable {i : Fin J.n} (s : J.State c₀ i.val)

def added : J.Rows := Matrix.of fun j ↦ if j = i then J.fresh s.c else s.Z j

theorem self : s.added i = J.fresh s.c := by ext; simp [added]

theorem others {j : Fin J.n} (h : j ≠ i) : s.added j = s.Z j := by ext; simp [added,h]

theorem list : Listed J.V J.I J.S (charge J.b) J.δ s.added := by
  intro j
  change realVec (s.added j) ∈ J.V ∧ (hide J.I (s.added j) = 0 ∨
    Cheap J.W (charge J.b) J.δ (hide J.I (s.added j)))
  by_cases h : j = i
  · rw [h,s.self,(J.fresh_spec s.valid).2.2.1]
    exact ⟨(J.fresh_spec s.valid).1,(J.fresh_spec s.valid).2.2.2⟩
  rw [s.others h]
  exact s.listed j

theorem third : ∃ d, Third J.I J.r s.c s.added d := by
  apply ready J.P s.valid s.list i
  intro j hj d
  rw [s.others hj,s.fixed]

theorem growth (he : J.witness s.c ≠ 0) : J.rank s.Z < J.rank s.added := by
  have hl : J.span s.Z ≤ J.span s.added := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change realVec (hide J.I (s.Z j)) ∈ _
    by_cases h : j = i
    · rw [h,s.padded i le_rfl,show hide (J.I : Set (Fin J.n)) (0 : Fin J.n → ℤ) = 0 by
        ext; simp [hide]]
      simp
    rw [← s.others h]
    exact Submodule.subset_span ⟨j,rfl⟩
  by_contra! h
  apply s.outside he
  rw [Submodule.eq_of_le_of_finrank_le hl h,← (J.fresh_spec s.valid).2.2.1,← s.self]
  exact Submodule.subset_span ⟨i,rfl⟩

def advance (c' : J.Color) (hc : Change J.V J.I s.c c')
    (hz : ∀ i d, colorRow J.I J.r c' d ⬝ᵥ s.added i = 0) : J.State c₀ (i.val+1) :=
  if he : J.witness s.c ≠ 0 then
    { c := c'
      Z := s.added
      valid := hc.2.1
      listed := s.list
      padded := fun j hj ↦ (s.others (show j ≠ i by intro h; subst j; omega)).trans
        (s.padded j (by omega))
      unit := by
        intro j k
        by_cases h : j = i
        · rw [h,s.self]; exact (J.fresh_spec s.valid).2.1 _
        rw [s.others h]; exact s.unit _ _
      fixed := hz
      progress := fun _ ↦ Nat.succ_le_of_lt ((s.progress he).trans_lt (s.growth he))
      count := by
        obtain ⟨t,ht,h⟩ := s.count
        exact ⟨t+1,Nat.succ_le_of_lt (ht.trans_lt (s.growth he)),snoc h hc⟩ }
  else
    { s with
      padded := fun j hj ↦ s.padded j (by omega)
      progress := fun h ↦ (he h).elim }

end

end State
end Job

end GroupOptimization.TrimodularIP.RepresentativeCode
