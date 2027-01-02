import TrimodularIP.Representatives.Survivors

/-! # Circuit lifting for the exchange graph

For a circuit of the appended graph, first take a sparse integral lift.
A conforming circuit through a visible coordinate cannot introduce a new
exchange mark, since each active component has at most one survivor.
Primitivity then pins down the orientation and scale.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {t : ι → ι} {ε v : ι → ℤ}

theorem stable_graph {κ : Type} (hV : Stable V) (F : κ → ι → ℤ) : Stable (graph V F) := by
  rintro _ ⟨x, hx, rfl⟩ f
  refine graph_mem.mpr ⟨specialize f x, hV x hx f, ?_⟩
  ext k
  cases k with
  | inl i => rfl
  | inr j =>
    exact congrFun (specialize_mulVec (Matrix.of F) x f).symm j

theorem graph_lattice {κ : Type} {F : κ → ι → ℤ} {w : ι ⊕ κ → ℤ}
    (hw : realVec w ∈ graph V F) : ∃ q, realVec q ∈ V ∧ graphVec F q = w := by
  obtain ⟨x, hx, he⟩ := graph_mem.mp hw
  let q := fun i ↦ w (.inl i)
  have hq : realVec q = x := funext fun i ↦ (congrFun he (.inl i)).symm
  exact ⟨q, hq.symm ▸ hx, realVec_injective (by rw [real_graphVec, hq, he])⟩

theorem graph_base {κ : Type} {F : κ → ι → ℤ}
    (hw : realVec (graphVec F q) ∈ graph V F) : realVec q ∈ V := by
  rw [real_graphVec] at hw
  obtain ⟨x, hx, he⟩ := graph_mem.mp hw
  rwa [← graphMap_injective F he]

theorem Sparse.graph_support (hf : ExchangeForms V I c a b L F)
    (ht : Survivors I c a b L t ε) (hs : Sparse I c a b L t v) (hv : realVec v ∈ V)
    (hq : realVec q ∈ V) (hc : Conforms (realVec q) (realVec v)) :
    support (realVec (graphVec F (hide (I : Set ι) q))) ⊆
      support (realVec (graphVec F (hide (I : Set ι) v))) := by
  simp only [support_realVec]
  have hz (i : ι) (he : v i = 0) : q i = 0 := by simpa using (hc i).1 (by simp [he])
  intro k hk
  cases k with
  | inl i =>
    by_cases hi : i ∈ I
    · exact (hk (hide_of_mem q (show i ∈ (I : Set ι) from hi))).elim
    simpa [mem_support, hi] using mt (hz i) (by simpa [mem_support, hi] using hk)
  | inr j =>
    change F j ⬝ᵥ hide (I : Set ι) q ≠ 0 at hk
    change F j ⬝ᵥ hide (I : Set ι) v ≠ 0
    rw [(hf j).eval hq] at hk
    rw [(hf j).eval hv]
    by_cases hj : ∃ i ∈ paired I c a b, L i = j
    · obtain ⟨i, hi, rfl⟩ := hj
      rw [hs.value ht hi]
      rw [(hs.conforms hc).value ht hi] at hk
      exact mul_ne_zero (left_ne_zero_of_mul hk) (mt (hz _) (right_ne_zero_of_mul hk))
    exact (hk (no_label hj _)).elim

theorem Sparse.circuit (hf : ExchangeForms V I c a b L F) (hV : UnitSpace V)
    (ht : Survivors I c a b L t ε) (hs : Sparse I c a b L t v) (hv : realVec v ∈ V)
    (hq : Circuit (graph (project V I) F) (graphVec F (hide (I : Set ι) v))) :
    ∃ u, Circuit V u ∧ hide (I : Set ι) u = hide (I : Set ι) v ∧ Sparse I c a b L t u := by
  let q := hide (I : Set ι) v
  have hn : realVec q ≠ 0 := by
    intro he
    apply hq.elementary.ne
    rw [real_graphVec, show realVec (hide (I : Set ι) v) = 0 from he, map_zero]
  obtain ⟨i, hi⟩ := exists_coord hn
  have hiI : i ∉ (I : Set ι) := fun h ↦ hi (by simp [q, h])
  have hie : q i = v i := hide_of_notMem v hiI
  have hiv : realVec v i ≠ 0 := by simpa [hie] using hi
  obtain ⟨u, hu, hc, hui⟩ := conformalAt hV.stable hv hiv
  have hm : realVec (graphVec F (hide (I : Set ι) u)) ∈ graph (project V I) F := by
    rw [real_graphVec, ← hide_realVec]
    exact graphMap_mem _ (hide_mem _ hu.elementary.mem)
  obtain ⟨d, hd⟩ := hq.elementary.line hm (hs.graph_support hf ht hv hu.elementary.mem hc)
  have he := hq.content hd (.inl i)
  simp only [graphVec_inl, hide_of_notMem _ hiI] at he
  have hu1 : (u i).natAbs = 1 := by have := abs_le.mp (hV.unit u hu i); omega
  have hv1 : (v i).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, hu1.symm.trans he⟩
  have hm' : 0 < (v i : ℝ) * (u i : ℝ) := hc.strict (by simpa using hui)
  have heq : u i = v i := by
    have hh : 0 < v i * u i := by exact_mod_cast hm'
    rcases (show u i = 1 ∨ u i = -1 by omega) with h|h <;>
      rw [h] at hh <;> simp only [mul_one, mul_neg] at hh <;> omega
  have hd1 : d = 1 := by
    have hdi := congrFun hd (.inl i)
    simp only [Pi.smul_apply, smul_eq_mul, realVec_apply, graphVec_inl,
      hide_of_notMem _ hiI, heq] at hdi
    exact mul_right_cancel₀ hiv (hdi.symm.trans (one_mul _).symm)
  rw [hd1, one_smul] at hd
  have hh := realVec_injective hd
  exact ⟨u, hu, funext fun j ↦ congrFun hh (.inl j), hs.conforms hc⟩

theorem Labels.graphLift (hl : Labels V I c a b L) (s : ColoringSetup V I p r)
    (hc : Valid V I c) (hab : a ≠ b) (hf : ExchangeForms V I c a b L F)
    (ht : Survivors I c a b L t ε)
    (hq : Circuit (graph (project V I) F) (graphVec F q)) :
    ∃ u, Circuit V u ∧ hide (I : Set ι) u = q ∧ Sparse I c a b L t u := by
  obtain ⟨v, hv, rfl⟩ := latticeLift s.unit (graph_base hq.elementary.mem)
  obtain ⟨w, hw, he, hs⟩ := hl.clear hc hab ht hv
  rw [← he] at hq ⊢
  exact hs.circuit hf s.unit ht hw hq

theorem Labels.graphUnit (hl : Labels V I c a b L) (s : ColoringSetup V I p r)
    (hc : Valid V I c) (hab : a ≠ b) (hf : ExchangeForms V I c a b L F) :
    UnitSpace (graph (project V I) F) := by
  refine ⟨stable_graph (stable_project s.unit.stable _) _, fun w hw k ↦ ?_⟩
  obtain ⟨q, _, rfl⟩ := graph_lattice hw.elementary.mem
  obtain ⟨t, ht⟩ := hl.survivors s hc hab (ε := fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
  obtain ⟨u, hu, rfl, hs⟩ := hl.graphLift s hc hab hf ht hw
  cases k with
  | inl i =>
    by_cases hi : i ∈ (I : Set ι)
    · simp [hi]
    rw [graphVec_inl, hide_of_notMem _ hi]
    exact s.unit.unit _ hu i
  | inr j =>
    rw [graphVec_inr, (hf j).eval hu.elementary.mem]
    by_cases hj : ∃ i ∈ paired I c a b, L i = j
    · obtain ⟨i, hi, rfl⟩ := hj
      rw [hs.value ht hi, one_mul]
      exact s.unit.unit _ hu _
    rw [no_label hj, abs_zero]
    decide

/-- Realize either extremal sign of the total marks by choosing survivor sides. -/
theorem Labels.extreme (hl : Labels V I c a b L) (s : ColoringSetup V I p r)
    (hc : Valid V I c) (hab : a ≠ b) (hf : ExchangeForms V I c a b L F)
    (hq : Circuit (graph (project V I) F) (graphVec F q))
    {d : ℤ} (hd : d = 1 ∨ d = -1) :
    ∃ u, Circuit V u ∧ hide (I : Set ι) u = q ∧
      ∑ i ∈ paired I c a b, u i = d * markCount F q := by
  let ε := fun j ↦ if 0 ≤ F j ⬝ᵥ q then d else -d
  have hε (j) : ε j = 1 ∨ ε j = -1 := by
    unfold ε; split <;> omega
  obtain ⟨t, ht⟩ := hl.survivors s hc hab hε
  obtain ⟨u, hu, he, hs⟩ := hl.graphLift s hc hab hf ht hq
  refine ⟨u, hu, he, ?_⟩
  rw [hs.sum ht hε, markCount, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← (hf j).eval hu.elementary.mem, he]
  by_cases hh : 0 ≤ F j ⬝ᵥ q
  · simp [ε, hh, abs_of_nonneg hh]
  · simp [ε, hh, abs_of_neg (lt_of_not_ge hh)]

end GroupOptimization.TrimodularIP.Representatives
