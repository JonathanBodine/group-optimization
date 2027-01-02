import TrimodularChallenges.ColorsSigns
import TrimodularIP.Representatives.ColorsContract
import TrimodularIP.RepresentativeCode.SignList

/-! # Lemmas 4.5 and 4.6 in terms of the original base circuits -/

namespace GroupOptimization.TrimodularIP
open Circuits Representatives Function Finset
open scoped Classical

namespace Recoloring
variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {I : Finset ι}
  {p : ℕ} {r q : ι → ℤ} {c : ι → Fin p} {F : ι → ι → ℤ}

theorem third (a b : Fin p) : ∃ d : Fin p, p = 3 → d ≠ a ∧ d ≠ b := by
  by_cases hp : p = 3
  · subst p
    exact (by decide : ∀ a b : Fin 3, ∃ d : Fin 3, 3 = 3 → d ≠ a ∧ d ≠ b) a b
  exact ⟨a,fun e ↦ (hp e).elim⟩

theorem charged_iff (s : ColoringSetup V I p r) {G : Fin p → ι → ℤ}
    (hg : ColorForms V I r c G) (d : Fin p) (hq : realVec q ∈ project V I) :
    Charged V I p r q ↔ ¬ (p : ℤ) ∣ G d ⬝ᵥ q := by
  have eq (v : ι → ℤ) : hide (I : Set ι) v =
      (fun i ↦ if i ∈ (I : Set ι) then 0 else v i) := by
    ext i
    by_cases hi : i ∈ (I : Set ι) <;> simp [hi]
  constructor
  · rintro ⟨v,hv,he,hn⟩
    have h := (hg.congr d v hv).dvd_iff
    rw [eq,he] at h
    exact fun hd ↦ hn (h.mp hd)
  obtain ⟨v,hv,rfl⟩ := latticeLift s.unit hq
  exact fun hn ↦ ⟨v,hv,(eq v).symm,fun hd ↦ hn ((hg.congr d v hv).dvd_iff.mpr hd)⟩

theorem CheapPair.count {price : ι → ℝ} {δ : ℝ} (h : CheapPair V price δ F q)
    (hg : Sites.UnitSpace (graph V F)) : markCount F q = 2 := by
  have he : markCount F q =
      ∑ j ∈ univ.filter (fun j ↦ F j ⬝ᵥ q ≠ 0), (1 : ℤ) := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : F j ⬝ᵥ q ≠ 0
    · rw [ite_eq_left hj]
      rcases formSign hg h.1 hj with e | e <;> simp [e]
    simp [not_ne_iff.mp hj]
  rw [he,sum_const,h.2.2.2]
  norm_num

end Recoloring

theorem balancedExchangeRatio : BalancedExchangeRatio := by
  intro ι _ V I p r c a b L F U W H hw hc hab hl hf i hi B hB hn j k q t hq ht hsq hst
  have s := H.setup
  obtain ⟨G,hg,_⟩ := colorForms s hc
  obtain ⟨d,hd⟩ := Recoloring.third a b
  have labels : Labels V I c a b L := hl
  have zero : ∀ z, realVec z ∈ inside (project V I) (Recoloring.offSupport r) → r ⬝ᵥ z = 0 := by
    intro z hz
    apply sum_eq_zero
    intro u _
    by_cases hu : z u = 0
    · rw [hu,mul_zero]
    have hm : u ∈ Recoloring.offSupport r := (mem_inside.mp hz).2
      (show realVec z u ≠ 0 by simpa using hu)
    rw [(mem_filter.mp hm).2,zero_mul]
  have ctrl := labels.control s hc hab (Recoloring.exchanges_iff.mp hf) hg hd zero
  have unit : Sites.UnitSpace W := unit_inside (unit_project s.unit _) _
  have sub : piece W i ⊆ (Recoloring.offSupport r : Set ι) := by
    rintro u ⟨v,hv,_,hu⟩
    exact (mem_inside.mp hv.elementary.mem).2 (show realVec v u ≠ 0 by simpa using hu)
  have base {v} (hv : realVec v ∈ inside W (piece W i)) : realVec v ∈ project V I :=
    (mem_inside.mp (mem_inside.mp hv).1).1
  obtain ⟨v,hv,he⟩ := hw i hi
  have bal : Balanced (inside W (piece W i)) p (G d) B := by
    intro u hu hs
    exact by_contra fun e ↦ hn _ (mem_inside.mp hu).1 hs
      ((Recoloring.charged_iff s hg d (base hu)).mpr e)
  have rest {u : ι → ℤ} (hu : Circuit U u) (hs : support u ⊆ B) :
      Circuit (inside W (piece W i)) u :=
    circuit_restrict (circuit_restrict hu ((hs.trans hB).trans sub)) (hs.trans hB)
  exact unambiguousSignRatio (unit_inside unit _) (connectedPiece unit i)
    (ctrl.inside (piece W i)) ⟨v,hv,(Recoloring.charged_iff s hg d (base hv)).mp he⟩
    bal (rest hq hsq) (rest ht hst) hsq hst

theorem consistentExchangeSigns : ConsistentExchangeSigns := by
  constructor
  · intro ι _ V I p r price δ β c a b L F H hc hab hl hf
    obtain ⟨_,P⟩ := H.problem
    obtain ⟨G,hg,_⟩ := colorForms P.toColoringSetup hc
    obtain ⟨d,hd⟩ := Recoloring.third a b
    have labels : Labels V I c a b L := hl
    have ctrl := labels.control P.toColoringSetup hc hab (Recoloring.exchanges_iff.mp hf) hg hd P.zero
    obtain ⟨σ,hs,he⟩ := consistentSigns (unit_inside (unit_project P.unit _) _)
      (P.working_color hg d) ctrl (P.color_prices hg d)
    exact ⟨σ,hs,fun q hq ↦ he q ⟨hq.1,hq.2.1,hq.2.2.1⟩ (hq.count ctrl.graphTU)⟩
  obtain ⟨program,s,t,run⟩ := RepresentativeCode.timedConsistentSigns
  refine ⟨program,s,t,?_⟩
  intro m n p V I r price δ β c a b L F H hc hab hl hf Q hQ
  obtain ⟨_,P⟩ := H.problem
  have labels : Labels V I c a b L := hl
  have forms := Recoloring.exchanges_iff.mp hf
  have hg := unit_graph_inside (labels.graphUnit P.toColoringSetup hc hab forms) (Recoloring.offSupport r)
  exact run P hc hab labels forms Q (fun i ↦ ⟨(hQ i).1,(hQ i).2.1,(hQ i).2.2.1⟩)
    (fun i ↦ (hQ i).count hg)

end GroupOptimization.TrimodularIP
