import GeneralDeltaIP.Paper3.KpChargeAtom

/-!
# Cells with at most one visible contact
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i e : E} {x w : Bits E} {a : M}

def dark (vis : Visible X t f g R Y) (dark : sees X t f R i = ∅) :
    Choice X t f g R Y i := by
  have zero (w) (hw : w ∈ privateSpace X t i) : ordinary R f w = 0 := by
    ext z
    rcases z with a|e
    · by_contra nz
      rcases ordinary_support (i := i) (R := R) (f := f) hw
          (show Sum.inl a ∈ support (ordinary R f w) from nz) with hit|bad
      · simp [dark] at hit
      exact Sum.inl_ne_inr bad
    exact rfl
  have c : Core (privateSpace X t i) (t ⁻¹' {i}) f g R Y i (sees X t f R i) :=
    { pins := t ⁻¹' {i}
      inside := Set.Subset.rfl
      resp := 0
      support := by simp
      kills := by simp
      read := fun _ _ _ _ off ↦ ⟨0,fun _ h ↦ by simp [off _ h]⟩
      conserve := fun _ h ↦ (zero _ h).symm
      graph := .inr ⟨fun _ ↦ rfl,by simp [dark]⟩ }
  exact c.choice vis

theorem spoke_word (vis : Visible X t f g R Y) (ha : a ∈ sees X t f R i) :
    ∃ x, Pair.Elementary (privateSpace X t i) x ∧ f x a = 1 := by
  obtain ⟨_,⟨w,hw,rfl⟩,nz⟩ := ha.1
  let eval := (LinearMap.proj a).comp f
  obtain ⟨x,ex,hit,_⟩ := together _ _ (Spokes.component vis ha) eval eval
    ⟨w,hw,nz⟩ ⟨w,hw,nz⟩
  exact ⟨x,ex,nz_one hit⟩

omit [Fintype E] [Fintype M] in
theorem sub_clean (small : (sees X t f R i).Subsingleton) : CleanWord X t f g R i x :=
  fun _ h _ k ne ↦ (ne (small h k)).elim

theorem singleton (vis : Visible X t f g R Y) (ha : a ∈ sees X t f R i)
    (small : (sees X t f R i).Subsingleton) : Nonempty (Choice X t f g R Y i) := by
  obtain ⟨x,ex,_⟩ := spoke_word vis ha
  obtain ⟨e,he⟩ := Function.ne_iff.mp ex.2.1
  have sx := (Section.mem.mp ex.1).2
  obtain ⟨p,_⟩ := pivot (Spokes.component vis ha) sx sx ⟨e,he⟩
  exact ⟨atomChoice vis ex p (sub_clean small) he⟩

theorem shift_at (vis : Visible X t f g R Y) (ha : a ∈ sees X t f R i)
    (small : (sees X t f R i).Subsingleton) (sub : support w ⊆ t ⁻¹' {i})
    (act : w ∉ privateSpace X t i) :
    ∃ c d : Choice X t f g R Y i, c.resp w (.inl a) ≠ d.resp w (.inl a) := by
  obtain ⟨x,ex,fx⟩ := spoke_word vis ha
  obtain ⟨e,he⟩ := Function.ne_iff.mp ex.2.1
  obtain ⟨p,busy⟩ := pivot (Spokes.component vis ha) sub (Section.mem.mp ex.1).2 ⟨e,he⟩
  obtain ⟨u,hu,v,hv,diff⟩ := residual_slots ex.1 ex.2.1 (p.supported w) (busy act)
  let q : Pivot (privateSpace X t i) (t ⁻¹' {i}) (support x) := p
  refine ⟨atomChoice vis ex q (sub_clean small) hu,atomChoice vis ex q (sub_clean small) hv,?_⟩
  have one : ordinary R f x (.inl a) = 1 := (Set.indicator_of_mem ha.2 _).trans fx
  simp only [atomChoice_eq,Pi.add_apply,Pi.smul_apply,one,smul_eq_mul,mul_one,ne_eq,
    add_right_inj]
  exact diff

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
