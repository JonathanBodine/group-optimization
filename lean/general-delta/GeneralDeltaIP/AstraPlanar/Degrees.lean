import GeneralDeltaChallenges.AstraPlanarGrid
import GeneralDeltaIP.FlowScalar.Boundary

/-! # Degrees and topological order in the active grid -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

def incident (x : Arc p m → ℤ) (f : Arc p m → Node) (u : Node) :=
  univ.filter fun e ↦ x e = 1 ∧ f e = u

@[simp] theorem mem_incident {f : Arc p m → Node} {u} {e} :
    e ∈ incident x f u ↔ x e = 1 ∧ f e = u := by simp [incident]

private theorem degree (hx : Binary x) (f : Arc p m → Node) (u) :
    ((incident x f u).card : ℤ) = ∑ e, unit (f e) u * x e := by
  rw [incident,← sum_boole]
  refine sum_congr rfl fun e _ ↦ ?_
  have h := hx.1 e
  unfold Bit at h
  rcases show x e = 0 ∨ x e = 1 by omega with a|a <;> simp [a,unit]

theorem balance (hx : Binary x) (b r a) :
    (incident x head (.inr (b,r,a))).card = (incident x tail (.inr (b,r,a))).card := by
  have h := hx.2 b r a
  unfold net inc at h
  simp only [sub_mul,sum_sub_distrib,← degree hx] at h
  omega

theorem bounds (hx : Binary x) (u) :
    (incident x head u).card ≤ 1 ∧ (incident x tail u).card ≤ 1 := by
  rcases u with i | ⟨b,r,a⟩
  · constructor <;> apply card_le_one.mpr <;> rintro ⟨r,a,k⟩ h ⟨s,c,l⟩ g <;>
      replace h := (mem_incident.mp h).2 <;> replace g := (mem_incident.mp g).2 <;>
      fin_cases k <;> fin_cases l <;>
      simp [head,tail,west,south,ite_eq_iff,Fin.ext_iff] at h g ⊢ <;> omega
  · rw [← balance hx, and_self]
    cases b
    · rw [balance hx]
      apply card_le_one.mpr
      rintro ⟨s,c,k⟩ h ⟨t,d,l⟩ g
      replace h := (mem_incident.mp h).2
      replace g := (mem_incident.mp g).2
      fin_cases k <;> fin_cases l <;>
        simp [tail,west,ite_eq_iff,Fin.ext_iff] at h g ⊢
      omega
    · apply card_le_one.mpr
      rintro ⟨s,c,k⟩ h ⟨t,d,l⟩ g
      replace h := (mem_incident.mp h).2
      replace g := (mem_incident.mp g).2
      fin_cases k <;> fin_cases l <;>
        simp [head,south,ite_eq_iff,Fin.ext_iff] at h g ⊢
      omega

theorem left {i} {e : Arc p m} (h : tail e = .inl i) : i < p := by
  rcases e with ⟨r,a,k⟩
  fin_cases k <;> simp [tail,west,ite_eq_iff] at h
  omega

theorem right {i} {e : Arc p m} (h : head e = .inl i) : p ≤ i ∧ i < p + m := by
  rcases e with ⟨r,a,k⟩
  fin_cases k <;> simp [head,south,ite_eq_iff] at h
  omega

def level (p m : ℕ) : Node → ℕ
  | .inl i => if i < p then 0 else 2*(p+m)+4
  | .inr (b,r,a) => 2*(p-r+a) + (if b then 1 else 0)

theorem increasing (e : Arc p m) :
    level p m (tail e) < level p m (head e) ∧ level p m (head e) ≤ 2*(p+m)+4 := by
  rcases e with ⟨r,a,k⟩
  fin_cases k <;> simp [tail,head,west,south] <;> (try split_ifs) <;> simp [level] <;> (try split_ifs) <;> omega

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
