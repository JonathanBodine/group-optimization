import GeneralDeltaIP.FlowCone.Vertices

/-! # Collapse the exterior to a single vertex with a prescribed heavy edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable {w : V}

def active (S : Finset V) (d : Dart V) := d.tail.1 ∈ S ∨ d.head.1 ∈ S

def slice (f : I → Dart V) (S : Finset V) (z : I → ℤ) : I → ℤ :=
  fun i ↦ if active S (f i) then z i else 0

def replace (f : I → Dart V) (e : I) (S : Finset V) (w : V) (hw : w ∉ S)
    (i : I) : Dart V :=
  if a : (f i).tail.1 ∈ S then
    if (f i).head.1 ∈ S then f i
    else ⟨(f i).tail, (w, !decide (i = e)), fun h ↦ hw ((show (f i).tail.1 = w from h) ▸ a)⟩
  else if b : (f i).head.1 ∈ S then
    ⟨(w, decide (i = e)), (f i).head, fun h ↦ hw ((show (f i).head.1 = w from h.symm) ▸ b)⟩
  else f i

omit [Fintype I] in
theorem crosses.active {d : Dart V} (h : crosses S d) : active S d := by
  unfold crosses at h
  unfold Cone.active
  tauto

omit [Fintype I] in
theorem slice_cross {i : I} (h : crosses S (f i)) (z : I → ℤ) :
    slice f S z i = z i := by simp [slice,h.active]

omit [Fintype I] in
theorem slice_nonzero {i : I} (h : slice f S z i ≠ 0) : active S (f i) ∧ z i ≠ 0 := by
  simpa [slice,ite_eq_right_iff] using h

omit [Fintype I] in
theorem end_in {i : I} (hw : w ∉ S) {v : V} (hv : v ∈ S) :
    Values (replace f e S w hw) i v = Values f i v := by
  have ne : v ≠ w := fun h ↦ hw (h ▸ hv)
  unfold Values replace
  split_ifs with a b d
  · rfl
  · have hn : v ≠ (f i).head.1 := fun h ↦ b (h ▸ hv)
    simp [Dart.val, atom, ne,hn]
  · have hn : v ≠ (f i).tail.1 := fun h ↦ a (h ▸ hv)
    simp [Dart.val, atom, ne,hn]
  · rfl

omit [Fintype I] in
theorem end_out {i : I} (hw : w ∉ S) {v : V} (hv : v ∉ S) (h : active S (f i)) :
    Values (replace f e S w hw) i v =
      if v = w ∧ crosses S (f i) then (if i = e then 1 else -1) else 0 := by
  have ne {u} (hu : u ∈ S) : v ≠ u := fun he ↦ hv (he.symm ▸ hu)
  unfold active at h
  by_cases a : (f i).tail.1 ∈ S
  · by_cases b : (f i).head.1 ∈ S
    · simp [Values,replace,a,b,Dart.val,atom,crosses,ne a,ne b]
    by_cases g : v = w <;> by_cases r : i = e <;>
      simp [Values,replace,a,b,Dart.val,atom,crosses,ne a,sgn,g,r] <;> grind
  have b := h.resolve_left a
  by_cases g : v = w <;> by_cases r : i = e <;>
    simp [Values,replace,a,b,Dart.val,atom,crosses,ne b,sgn,g,r] <;> grind

end GroupOptimization.GeneralDeltaIP.Flow.Cone
