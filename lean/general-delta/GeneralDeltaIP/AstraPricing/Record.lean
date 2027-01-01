import GeneralDeltaIP.AstraPricing.Bound
import GeneralDeltaIP.AstraPricing.Policy

/-! # Previously recorded levels can never violate again -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace Job

variable {k : ℕ} {J : Job k} {X : J.Family} {m : ℕ} {A : Quote k} {x : J.Point}
variable {xs : List J.Point} {ans : Option J.Point}

def Record (J : Job k) (X : J.Family) (xs : List J.Point) :=
  (xs.map (J.F *ᵥ ·)).Nodup ∧
  ∀ x ∈ xs, x ∈ X ∧ ∀ y ∈ X, J.F *ᵥ y = J.F *ᵥ x → J.profit y ≤ J.profit x

theorem length_le (h : J.Record X xs) : xs.length ≤ J.levels X := by
  have e : (xs.map (J.F *ᵥ ·)).toFinset ⊆ X.image (J.F *ᵥ ·) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact mem_image_of_mem _ (h.2 x hx).1
  simpa [levels,List.toFinset_card_of_nodup h.1] using card_le_card e

theorem add_level (h : J.Record X xs) (o : J.best (J.filter X m) (J.ask (J.policy m xs)) (some x))
    (v : J.bad (J.policy m xs) x) : J.Record X (x :: xs) := by
  obtain ⟨a,p⟩ := mem_filter.mp o.1
  constructor
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,h.1⟩
    rintro e
    obtain ⟨y,t,eq⟩ := List.mem_map.mp e
    have g := (h.2 y t).2 _ a eq.symm
    have r : J.residual y = J.residual x := by rw [residual,residual,eq]
    have s : J.eligible m y := by rwa [eligible,r]
    have l := (minimum J m xs).1.2 y t s
    rw [r] at l
    exact (good_iff.mpr ((by exact_mod_cast g : (J.profit x : ℚ) ≤ J.profit y).trans l)) v
  intro y t
  rcases List.mem_cons.mp t with rfl|t
  · refine ⟨a,fun z hz eq ↦ ?_⟩
    have r : J.residual z = J.residual y := by rw [residual,residual,eq]
    have u := o.2 z (mem_filter.mpr ⟨hz,by rwa [eligible,r]⟩)
    rw [prices,prices,r] at u
    exact (mul_le_mul_iff_left₀ (J.policy m xs).pos).mp (by linarith)
  exact h.2 y t

theorem unviolated (o : J.best (J.filter X m) (J.ask (J.policy m xs)) ans)
    (v : ¬ J.violation (J.policy m xs) ans) :
    J.bound X m (J.policy m xs).value (J.policy m xs).vec := by
  refine ⟨(minimum J m xs).1.1,fun y hy ↦ good_iff.mp ?_⟩
  cases ans with
  | none => exact (notMem_empty y (o ▸ hy)).elim
  | some x =>
    have g : ¬ J.bad (J.policy m xs) x := fun a ↦ v ⟨x,rfl,a⟩
    have h := o.2 y hy
    rw [prices,prices] at h
    unfold bad at *
    omega

theorem intercept (h : J.Record X xs)
    (b : J.bound X m (J.policy m xs).value (J.policy m xs).vec) (c : J.admits X m) :
    J.certificate X m (J.policy m xs).value (J.policy m xs).vec := by
  obtain ⟨z,w,⟨a,t⟩,s⟩ := c
  have l := (minimum J m xs).2 z w
    ⟨a,fun y hy he ↦ t y (mem_filter.mpr ⟨(h.2 y hy).1,he⟩)⟩
  refine ⟨b,?_⟩
  rcases s with rfl|⟨y,e,rfl⟩
  · exact .inl (le_antisymm l b.1)
  exact .inr ⟨y,e,le_antisymm l (support_exact b e)⟩

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
