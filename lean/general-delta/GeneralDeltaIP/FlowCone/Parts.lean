import GeneralDeltaIP.FlowCone.Slice

/-! # The two possible boundary patterns of a binary shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

structure Part (f : I → Dart V) (S : Finset V) (e : I) (z x : I → ℤ) : Prop where
  sub : within (slice f S z) x
  bit : bits x
  valid : ∀ v ∈ S, flux f x v = 0
  tight : 2 * x e = load f x S

theorem part {w : V} (hw : w ∉ S) (hit : crosses S (f e))
    (sub : within (slice f S z) x) (bit : bits x)
    (flow : flux (replace f e S w hw) x = 0) :
    Part f S e z x := by
  refine ⟨sub,bit,?_,?_⟩
  · intro v hv
    have eq := congrFun flow v
    rw [flux_apply] at eq ⊢
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i _
    rw [end_in hw hv]
  have eq := congrFun flow w
  simpa [out_flux hw hw sub hit, sub_eq_zero] using eq

def light (f : I → Dart V) (S : Finset V) (e : I) :=
  (univ.erase e).filter fun i ↦ crosses S (f i)

theorem Part.count (hit : crosses S (f e)) (hx : Part f S e z x) :
    ∑ i ∈ light f S e, x i = x e := by
  have eq := hx.tight
  unfold load at eq
  rw [← add_sum_erase _ _ (mem_univ e),ite_eq_left hit] at eq
  rw [light,sum_filter]
  omega

theorem Part.pattern (hit : crosses S (f e)) (hx : Part f S e z x) :
    (∀ i, crosses S (f i) → x i = 0) ∨
    ∃ k ∈ light f S e, x e = 1 ∧ (∀ i ∈ light f S e, x i = if i = k then 1 else 0) := by
  let t := (light f S e).filter fun i ↦ x i = 1
  have size : (t.card : ℤ) = x e := by
    calc
      _ = ∑ i ∈ t, (1:ℤ) := by simp
      _ = ∑ i ∈ light f S e, x i := by
          unfold t
          rw [sum_filter]
          exact sum_congr rfl (fun i _ ↦ by rcases hx.bit i with h|h <;> simp [h])
      _ = _ := hx.count hit
  rcases hx.bit e with u|u
  · left
    intro i hi
    by_cases a : i = e
    · rw [a,u]
    rcases hx.bit i with h|h
    · exact h
    have mem : i ∈ t := by simp [t,light,a,hi,h]
    have := card_pos.mpr ⟨_,mem⟩
    omega
  obtain ⟨k,hk⟩ := card_eq_one.mp (show t.card = 1 by omega)
  have mem (i) : i ∈ light f S e ∧ x i = 1 ↔ i = k := by
    have h : i ∈ t ↔ i = k := by rw [hk,mem_singleton]
    exact mem_filter.symm.trans h
  refine .inr ⟨k,((mem k).mpr rfl).1,u,?_⟩
  intro i hi
  split
  · next h => exact ((mem i).mpr h).2
  · next h => exact (hx.bit i).resolve_right fun b ↦ h ((mem i).mp ⟨hi,b⟩)

end GroupOptimization.GeneralDeltaIP.Flow.Cone
