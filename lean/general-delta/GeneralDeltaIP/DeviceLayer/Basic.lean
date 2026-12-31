import GeneralDeltaIP.DeviceTouch.Basic
import GeneralDeltaIP.DeviceRegular.Results

/-! # Layers before the first or after a previous triangle edge -/

namespace GroupOptimization.GeneralDeltaIP.Device.Touch

open Relations Binary Function Replication
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {e : Fin 3 → E} {A B : Set E}

namespace Layer

theorem restrict (reg : Regular U) (B : Set E) : Regular (U.map (keep B)) := by
  apply copyBits _ _ reg
  intro v
  by_cases hv : v ∈ B
  · exact .inr ⟨v,fun x _ ↦ Set.indicator_of_mem hv x⟩
  exact .inl fun x _ ↦ Set.indicator_of_notMem hv x

theorem before (reg : Regular U) (miss : ¬ ∃ i, e i ∈ B) :
    Regular (U.map ((keep B).comp (omitOne e))) := by
  have eq : (keep B).comp (omitOne e) = keep B := by
    apply LinearMap.ext
    intro x
    change B.indicator (omitOne e x) = B.indicator x
    apply Set.indicator_congr
    intro v hv
    apply other
    rintro ⟨i,rfl⟩
    exact miss ⟨i,hv⟩
  rw [eq]
  exact restrict reg B

/-- A previously seen difference pins both of its endpoints. Every new
difference then reads just a single coordinate or zero. -/
theorem after (inj : Injective e) (sub : A ⊆ B)
    (reg : Regular (padded U (touch e A) (touch e B))) {i : Fin 3} (hi : e i ∈ A) :
    Regular ((padded U (touch e A) (touch e B)).map (omitOne e)) := by
  have off (j : Fin 3) (ne : j ≠ i) :
      ∀ x ∈ padded U (touch e A) (touch e B), x (e j) = 0 := by
    have hit : e j ∈ touch e A := .inr ⟨⟨j,rfl⟩,i,hi,inj.ne ne⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (Set.indicator_of_mem (mono e sub hit) x).trans ((Wing.mem_center_iff.mp hx).2 _ hit)
  apply copyBits _ _ reg
  intro v
  by_cases h : v ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨l,lj⟩ := exists_ne j
    obtain ⟨k,kj,kl⟩ := third j l
    by_cases li : l = i
    · subst l
      refine .inr ⟨e i,fun x hx ↦ ?_⟩
      rw [mate lj.symm kj.symm kl.symm,off _ kl _ hx,add_zero]
    refine .inr ⟨e k,fun x hx ↦ ?_⟩
    rw [mate lj.symm kj.symm kl.symm,off _ li _ hx,zero_add]
  exact .inr ⟨v,fun x _ ↦ other h x⟩

end Layer

end GroupOptimization.GeneralDeltaIP.Device.Touch
