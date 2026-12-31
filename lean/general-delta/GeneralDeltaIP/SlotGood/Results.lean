import GeneralDeltaIP.SlotHints.Results
import GeneralDeltaIP.SlotLinks.Results

/-! # Three sufficient forms for the local schema -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}
    {y : Fin s → Fin m → Bits r} {A : Finset (Fin k)} {B : Finset (Fin m)}
    {a : Fin k → Fin m} {i L : Fin s}

variable {t : Trial r n m} {u : Fin m → Bits r}

private theorem varies_self {α : Type} {w : Fin m → α} {j l : Fin m} (eq : g j = g l)
    (ne : w j ≠ w l) : g j ∈ active g w :=
  mem_filter.mpr ⟨mem_univ _,j,l,rfl,eq.symm,ne⟩

theorem empty_good (h : fits g t u) (o : Fin m) (none : active g t.z = ∅) :
    Schema.good ⟨fun _ ↦ g o,0⟩ g t u := by
  obtain ⟨_,_,X,sh,paths,_⟩ := h
  refine ⟨⟨fun _ ↦ 0,X,sh,paths,fun _ ↦ sh.root,?_⟩,?_⟩
  · intro j
    change (0 : Bits r) + 0 ∈ X
    rw [add_zero]
    exact sh.root
  intro v
  refine ⟨fun j l _ ↦ rfl,fun j l eq ↦ ?_⟩
  have same : t.z j = t.z l := by
    by_contra ne
    have mem : g j ∈ active g t.z := varies_self eq ne
    rw [none] at mem
    exact notMem_empty _ mem
  simp only [Schema.apply,Pi.zero_apply,same,sub_self]

theorem lone_good (hm : 0 < m) (h : fits g t u) :
    ∃ tie : Links k m, Schema.good ⟨tie.cls ∘ g,tie.relative g t.z⟩ g t u := by
  obtain ⟨tie,valid,preserve⟩ := exceptional hm h
  refine ⟨tie,valid,fun v ↦ ⟨preserve v,?_⟩⟩
  intro j l eq
  simp only [Schema.apply,Function.comp_apply,Links.relative,eq]
  abel

theorem common_good (h : fits g t u) (o : Fin m) (w : Fin m → Bits r)
    (base : ∃ j, ∀ l, w l = u l - u j) :
    Schema.good ⟨fun _ ↦ g o,w⟩ g t u := by
  obtain ⟨j,eq⟩ := base
  obtain ⟨_,agr,X,sh,paths,marks⟩ := h
  refine ⟨⟨fun _ ↦ u j,X,sh,paths,fun _ ↦ marks _,?_⟩,?_⟩
  · intro l
    change u j + w l ∈ X
    rw [eq,add_sub_cancel]
    exact marks _
  intro v
  refine ⟨fun a b e ↦ ?_,fun a b e ↦ ?_⟩
  · simp only [Schema.apply,eq,e]
  simp only [Schema.apply,eq]
  rw [← agr _ _ e]
  abel

def defaultAdvice (L : Fin s) (o : Fin m) : Advice s k m :=
  ⟨L,⟨id,fun _ ↦ o,fun _ ↦ ∅,fun _ ↦ o,fun _ ↦ o⟩,o,fun _ ↦ o,fun _ ↦ constantHint L o⟩

end GroupOptimization.GeneralDeltaIP.PathSlots
