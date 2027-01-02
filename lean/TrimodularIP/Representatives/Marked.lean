import TrimodularIP.Representatives.Expansion
import TrimodularIP.Representatives.Marks

/-! # Repeated internal marks, the interface used in rainbow rounding -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {h k r q : ι → ℤ} {p : ℕ} {D : Set ι}
  {x b : ι → ℝ} {δ β : ℝ}

omit [Fintype ι] in
theorem hide_le {α : Type} [Preorder α] [Zero α] {z : ι → α} (hz : 0 ≤ z) (D : Set ι) :
    hide D z ≤ z := by
  intro i
  by_cases hi : i ∈ D
  · rw [hide_of_mem _ hi]; exact hz i
  exact (hide_of_notMem _ hi).le

omit [Fintype ι] in
theorem pad_nn {α : Type} [Preorder α] [Zero α] {z : ι → α} (κ : Type) (hz : 0 ≤ z) :
    0 ≤ pad κ z := by
  rintro (i|j)
  · exact hz i
  · exact le_rfl

theorem subprice (hb : 0 ≤ b) {x y : ι → ℝ} (h : x ≤ y) : b ⬝ᵥ x ≤ b ⬝ᵥ y :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hb i)

theorem cheap_vanish (hv : UnitSpace V) (hb : 0 ≤ b)
    (hc : ∀ r, Cheap (inside V Set.univ) (row b) δ r → h ⬝ᵥ r = 0)
    (hq : realVec q ∈ V) (hn : 0 ≤ q) (hp : b ⬝ᵥ realVec q < δ) : h ⬝ᵥ q = 0 := by
  have he : (↑(0 : ℕ) : ℤ) ∣ h ⬝ᵥ q := by
    apply fromPositive hv hq hn (G := neutral 0 h)
    intro r hr hrn hs
    have hle : realVec r ≤ realVec q := by
      intro i
      have hi : 0 ≤ q i := hn i
      have hu := abs_le.mp (hv.unit _ hr i)
      have h0 : r i ≠ 0 → q i ≠ 0 := fun h ↦ hs h
      simp only [realVec_apply]
      exact_mod_cast (show r i ≤ q i by omega)
    change (↑(0 : ℕ) : ℤ) ∣ h ⬝ᵥ r
    rw [hc r ⟨circuit_restrict hr (Set.subset_univ _),hrn,(subprice hb hle).trans_lt hp⟩]
    exact dvd_zero _
  simpa using he

namespace Expansion

variable (e : Expansion V D F p h k r)
include e
theorem problem (hb : 0 ≤ b) (hc : Covers (project V D) p k b β) (hd : 0 < δ)
    (hgap : δ * 216 ≤ β) :
    ∃ T g, T ⊆ (support (pad κ r))ᶜ ∧ Disjoint T (internal ι κ : Set (ι ⊕ κ)) ∧
      ColoringProblem (project (expanded V D F) T) (internal ι κ) p (pad κ r) g
        (support (pad κ r))ᶜ (row (pad κ b)) δ β := by
  have hnn : 0 ≤ pad κ b := by
    rintro (i|j)
    · exact hb i
    · exact le_rfl
  apply e.setup.reduce (fun i hi ↦ not_ne_iff.mp hi) e.character'
  refine ⟨fun x _ hx ↦ dotProduct_nonneg_of_nonneg hnn hx,?_,hd,hgap⟩
  intro q hq hn hch
  have hq' := circuit_inside hq
  rw [expanded_project] at hq'
  obtain ⟨v,hv,rfl⟩ := graph_lattice hq'.elementary.mem
  have hcv := Copies.circuit (F := (0 : κ → ι → ℤ)) (fun _ ↦ .inl rfl) hq'
  have hv' : 0 ≤ v := fun i ↦ hn (.inl i)
  change β ≤ pad κ b ⬝ᵥ realVec _
  rw [graph_zero,cast_pad,dot_pad]
  rw [graph_zero,dot_pad] at hch
  exact hc v hcv hv' hch

end Expansion

theorem Expansion.rainbow (e : Expansion V D F p h k 0)
    (hb : 0 ≤ b) (hc : Covers (project V D) p k b β) (hd : 0 < δ)
    (hgap : δ * 216 ≤ β) :
    ∃ C : κ → Fin p, ∀ v : ι → ℤ, realVec v ∈ V → 0 ≤ v →
      b ⬝ᵥ realVec v < δ → ∀ i : Fin p,
      (p : ℤ) * (∑ j, if C j = i then F j ⬝ᵥ v else 0) = h ⬝ᵥ v := by
  obtain ⟨T,g,_,ht,P⟩ := e.problem hb hc hd hgap
  obtain ⟨c,G,_,hg,hz⟩ := P.switches
  have hS : (support (pad κ (0 : ι → ℤ)))ᶜ = Set.univ := by
    rw [show pad κ (0 : ι → ℤ) = 0 by ext j; cases j <;> rfl]
    simp
  rw [hS] at hz
  have hT (j : κ) : Sum.inr j ∉ T := fun h ↦ Set.disjoint_left.mp ht h (internal_right j)
  refine ⟨fun j ↦ c (.inr j), fun v hv hn hp i ↦ ?_⟩
  let u := hide T (expandVec D F v)
  let y := hide (internal ι κ : Set (ι ⊕ κ)) u
  have hu : realVec u ∈ project (expanded V D F) T := by
    rw [← hide_realVec]
    exact hide_mem _ (expand_mem _ _ hv)
  have hy : realVec y ∈ project (project (expanded V D F) T) (internal ι κ) := by
    rw [← hide_realVec]
    exact hide_mem _ hu
  have hye : y = hide T (pad κ (hide D v)) := by
    unfold y u
    rw [hide_hide,Set.union_comm,← hide_hide,hide_expand,graph_zero]
  have hyn : 0 ≤ y := by rw [hye]; exact hide_nonneg _ (pad_nn _ (hide_nonneg _ hn))
  have hyc : pad κ b ⬝ᵥ realVec y < δ := by
    rw [hye,← hide_realVec,cast_pad,← hide_realVec]
    have hvn : 0 ≤ realVec v := fun i ↦ by simpa using hn i
    apply lt_of_le_of_lt (subprice (pad_nn κ hb) (hide_le (pad_nn κ (hide_nonneg D hvn)) T))
    rw [dot_pad]
    exact (subprice hb (hide_le hvn D)).trans_lt hp
  have he := cheap_vanish (unit_project P.unit _) (pad_nn κ hb) (h := G i)
    (fun q hq ↦ hz _ hq i) hy hyn hyc
  have hue (j : κ) : u (.inr j) = F j ⬝ᵥ v := by simp [u,hT]
  have hint : gain (internal ι κ) (pad κ (0 : ι → ℤ)) ⬝ᵥ u = h ⬝ᵥ v := by
    rw [gain,add_dotProduct,indicator_dot,← e.eval _ hv]
    simp [internal,hue,show pad κ (0 : ι → ℤ) = 0 by ext j; cases j <;> rfl]
  have hh := (hg i).eval hu
  rw [show hide (internal ι κ : Set (ι ⊕ κ)) u = y from rfl,he,color_eval,hint] at hh
  have he' := (sub_eq_zero.mp hh.symm).symm
  simpa [part,sum_filter,internal,hue] using he'

theorem coloringSwitchMarks : ColoringSwitchMarks := by
  intro ι κ _ _ V X D c p δ β hv hmod hbound _ hx hpos hn hc hz hp hd hgap
  let F : κ → ι → ℤ := fun j ↦ Pi.single (X j) 1
  let h := ∑ j, F j
  have ef (j) (v : ι → ℤ) : F j ⬝ᵥ v = v (X j) := by simp [F]
  have eh (v : ι → ℤ) : h ⬝ᵥ v = ∑ j, v (X j) := by
    calc
      _ = ∑ j, F j ⬝ᵥ v := by
        simp only [h,dotProduct,Finset.sum_apply,sum_mul]
        rw [sum_comm]
      _ = _ := by simp [ef]
  obtain ⟨x,hm,hx',hs⟩ := hpos
  obtain ⟨b,hb,he⟩ := nonneg_dual c hc
  have hzero : b ⬝ᵥ x = 0 := (he x hm).trans (hz _ (mem_inside.mpr ⟨hm,hs.subset⟩))
  have hbi (i) (hi : i ∈ D) : b i = 0 := by
    have he' := (sum_eq_zero_iff_of_nonneg (f := fun j ↦ b j * x j)
      (fun j _ ↦ mul_nonneg (hb j) (hx' j))).mp hzero i (mem_univ _)
    exact (mul_eq_zero.mp he').resolve_right (show i ∈ support x by rwa [hs])
  obtain ⟨k,_,hk⟩ := characterDescent hv (by omega : 0 < p) (S := D) (h := h)
    (fun v hv' hs' ↦ by rw [eh]; exact hn v (mem_inside.mpr ⟨hv',by simpa using hs'⟩))
  have e : Expansion V D F p h k 0 := by
    refine ⟨hv,hmod,fun j ↦ .inr ⟨X j,1,by decide,rfl⟩,
      fun q hq ↦ by rw [eh]; exact hbound _ hq,hk,⟨x,hm,hs.subset,?_⟩,?_⟩
    · intro j
      have hf : realVec (F j) = Pi.single (X j) (1:ℝ) := by
        ext i
        by_cases hi : i = X j <;> simp [F,hi]
      rw [hf,single_dotProduct,one_mul]
      exact lt_of_le_of_ne (hx' _) (Ne.symm (show X j ∈ support x by rw [hs]; exact hx j))
    · intro v _
      simp [eh,ef]
  have cov : Covers (project V D) p k b β := by
    intro q hq hpos' hch
    rw [← hs] at hq
    obtain ⟨v,hv',he',hposv⟩ := nonnegativeLift hv hm hx' hq
    rw [hs] at he' hposv
    subst q
    have hvn : 0 ≤ v := by
      intro i
      by_cases hi : i ∈ D
      · exact hposv i hi
      simpa [hi] using hpos' i
    have hch' : ¬(p : ℤ) ∣ h ⬝ᵥ v := fun h' ↦ hch ((hk _ hv'.elementary.mem).dvd_iff.mpr h')
    rw [eh] at hch'
    have hprice := hp v hv' hvn hch'
    rw [← he _ hv'.elementary.mem] at hprice
    rw [← hide_realVec]
    exact hprice.trans_eq (sum_congr rfl fun i _ ↦ by
      by_cases hi : i ∈ D
      · simp [hbi i hi]
      simp [hi])
  obtain ⟨C,hC⟩ := e.rainbow hb cov hd hgap
  refine ⟨C, fun q hq hqn hlow i ↦ ?_⟩
  rw [← he _ hq] at hlow
  simpa [ef,eh] using hC q hq hqn hlow i

end GroupOptimization.TrimodularIP.Representatives
