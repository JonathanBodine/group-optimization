import TrimodularIP.Representatives.Working

/-! # Rank-increasing recolorings, Proposition 4.7

At each step keep the whole set of already corrected cheap circuits.
Its span grows strictly. The relation Recolors counts simultaneous
component switches, without a claim about the cost of finding a witness.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {d : Fin p} {S : Set ι}
  {h : ι → ℤ} {b₀ : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {c' : ι → Fin p} {G' : Fin p → ι → ℤ}

def Change (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (c c' : ι → Fin p) : Prop :=
  Valid V I c ∧ Valid V I c' ∧
    ∃ a b L σ, a ≠ b ∧ Labels V I c a b L ∧ (∀ j, IsSign (σ j)) ∧ c' = switched c a b L σ

inductive Recolors (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) :
    ℕ → (ι → Fin p) → (ι → Fin p) → Prop
  | refl (c : ι → Fin p) : Recolors V I 0 c c
  | step {n : ℕ} {c d e : ι → Fin p} : Change V I c d → Recolors V I n d e → Recolors V I (n+1) c e

def FixedColors (G : Fin p → ι → ℤ) (q : ι → ℤ) : Prop := ∀ i, G i ⬝ᵥ q = 0

def correctedSpan (U : Submodule ℝ (ι → ℝ)) (b₀ : (ι → ℝ) →ₗ[ℝ] ℝ)
    (δ : ℝ) (G : Fin p → ι → ℤ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {x | ∃ q, Cheap U b₀ δ q ∧ FixedColors G q ∧ realVec q = x}

variable {U : Submodule ℝ (ι → ℝ)}

theorem corrected_le : correctedSpan U b₀ δ G ≤ U := by
  apply Submodule.span_le.mpr
  rintro x ⟨q,hq,_,rfl⟩
  exact hq.circuit.elementary.mem

theorem corrected_zero (hq : realVec q ∈ correctedSpan U b₀ δ G) : FixedColors G q := by
  intro i
  have he : correctedSpan U b₀ δ G ≤ LinearMap.ker (row (realVec (G i))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,_,hv,rfl⟩
    change realVec (G i) ⬝ᵥ realVec v = 0
    rw [realVec_dot, hv i, Int.cast_zero]
  have hh : realVec (G i) ⬝ᵥ realVec q = 0 := he hq
  simpa [realVec_dot] using hh

theorem rank_growth (hq : Cheap U b₀ δ q) (hne : ¬ FixedColors G q)
    (hz : FixedColors G' q)
    (hkeep : ∀ v, Cheap U b₀ δ v → FixedColors G v → FixedColors G' v) :
    Module.finrank ℝ (correctedSpan U b₀ δ G) < Module.finrank ℝ (correctedSpan U b₀ δ G') := by
  have hle : correctedSpan U b₀ δ G ≤ correctedSpan U b₀ δ G' := by
    apply Submodule.span_mono
    rintro _ ⟨v,hv,he,rfl⟩
    exact ⟨v,hv,hkeep v hv he,rfl⟩
  by_contra! h
  apply hne
  apply corrected_zero (U := U) (b₀ := b₀) (δ := δ)
  rw [Submodule.eq_of_le_of_finrank_le hle h]
  exact Submodule.subset_span ⟨q,hq,hz,rfl⟩

namespace ColoringProblem

variable (P : ColoringProblem V I p r h S b₀ δ β)
include P

theorem switch_pair (hc : Valid V I c) (hg : ColorForms V I r c G)
    (hab : a ≠ b) (hd : p = 3 → d ≠ a ∧ d ≠ b) :
    ∃ c' G', Change V I c c' ∧ ColorForms V I r c' G' ∧
      ∀ v, Cheap (inside (project V I) S) b₀ δ v →
        (p = 3 → G d ⬝ᵥ v = 0) → FixedColors G' v := by
  obtain ⟨L,hl⟩ := label_exists V I c a b
  obtain ⟨F,hf⟩ := hl.descend P.toColoringSetup hc hab
  have ctrl := hl.control P.toColoringSetup hc hab hf hg hd P.zero
  obtain ⟨σ,hs,he⟩ := ctrl.cancel (unit_inside (unit_project P.unit _) _)
    (P.working_color hg d) (P.color_prices hg d)
  have hc' := hl.switch_valid hc σ
  obtain ⟨G',hg',_⟩ := colorForms P.toColoringSetup hc'
  refine ⟨_,G',⟨hc,hc',a,b,L,σ,hab,hl,hs,rfl⟩,hg',fun v hv hz ↦ ?_⟩
  have hm := (circuit_inside hv.circuit).elementary.mem
  apply P.corrected (d := d) hg' hab hv.circuit.elementary.mem
  · rw [(hf.switch hab hs).difference hab P.toColoringSetup hg' hm]
    simp only [smul_dotProduct, smul_eq_mul, he _ hv hz, mul_zero]
  · intro hp
    obtain ⟨hda,hdb⟩ := hd hp
    refine ⟨hda,hdb,?_⟩
    obtain ⟨x,hx,rfl⟩ := latticeLift P.unit hm
    rw [(hg' d).eval hx,third_row I r c hda hdb,← (hg d).eval hx,hz hp]

theorem advance (hc : Valid V I c) (hg : ColorForms V I r c G)
    (hq : Cheap (inside (project V I) S) b₀ δ q) (hne : ¬ FixedColors G q) :
    ∃ c' G', Change V I c c' ∧ ColorForms V I r c' G' ∧
      Module.finrank ℝ (correctedSpan (inside (project V I) S) b₀ δ G) <
      Module.finrank ℝ (correctedSpan (inside (project V I) S) b₀ δ G') := by
  obtain ⟨a,b,d,hab,hd⟩ := P.choose_pair hc hg hq
  obtain ⟨c',G',hch,hg',he⟩ := P.switch_pair hc hg hab (d := d)
    (fun hp ↦ ⟨(hd hp).1,(hd hp).2.1⟩)
  exact ⟨c',G',hch,hg',rank_growth hq hne (he q hq (fun hp ↦ (hd hp).2.2))
    (fun v hv hh ↦ he v hv (fun _ ↦ hh d))⟩

theorem finish (hc : Valid V I c) (hg : ColorForms V I r c G)
    (n : ℕ) (hn : Module.finrank ℝ (inside (project V I) S) ≤
      Module.finrank ℝ (correctedSpan (inside (project V I) S) b₀ δ G) + n) :
    ∃ k ≤ n, ∃ c' G', Recolors V I k c c' ∧ Valid V I c' ∧ ColorForms V I r c' G' ∧
      ∀ q, Cheap (inside (project V I) S) b₀ δ q → FixedColors G' q := by
  induction n generalizing c G with
  | zero =>
    refine ⟨0,le_rfl,c,G,.refl _,hc,hg,fun q hq ↦ ?_⟩
    apply corrected_zero (U := inside (project V I) S) (b₀ := b₀) (δ := δ)
    rw [Submodule.eq_of_le_of_finrank_le corrected_le (by simpa using hn)]
    exact hq.circuit.elementary.mem
  | succ n ih =>
    by_cases he : ∀ q, Cheap (inside (project V I) S) b₀ δ q → FixedColors G q
    · exact ⟨0,by omega,c,G,.refl _,hc,hg,he⟩
    push Not at he
    obtain ⟨q,hq,hne⟩ := he
    obtain ⟨c',G',hch,hg',hr⟩ := P.advance hc hg hq hne
    obtain ⟨k,hk,c'',G'',hw,hc'',hg'',hz⟩ := ih hch.2.1 hg' (by omega)
    exact ⟨k+1,by omega,c'',G'',.step hch hw,hc'',hg'',hz⟩

/-- Proposition 4.7(a), also for a nonempty exceptional set J after
restricting to the cheap circuits disjoint from J. -/
theorem switches :
    ∃ c : ι → Fin p, ∃ G, Valid V I c ∧ ColorForms V I r c G ∧
      ∀ q, Cheap (inside (project V I) S) b₀ δ q → FixedColors G q := by
  obtain ⟨c,hc⟩ := P.exists_valid
  obtain ⟨G,hg,_⟩ := colorForms P.toColoringSetup hc
  obtain ⟨_,_,c',G',_,hc',hg',hz⟩ :=
    P.finish hc hg (Module.finrank ℝ (inside (project V I) S)) (by omega)
  exact ⟨c',G',hc',hg',hz⟩

end ColoringProblem

end GroupOptimization.TrimodularIP.Representatives
