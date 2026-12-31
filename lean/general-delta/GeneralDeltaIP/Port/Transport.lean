import GeneralDeltaChallenges.Restore
import GeneralDeltaIP.Port.Push

/-! # Preserving all equations of bounded width across an expansion

Only the actual space must admit lifts. For the comparison, the push
identity holds on every pair that matches, even at lower marker rank.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Port

variable {ι κ μ : Type} {k : ℕ} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V R : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Covers.of_matching {a : μ → ι} {b : μ → κ}
    (h : Covers k V R) (ha : Reads P a) (hl : Lifts P V a b) :
    Covers k (matching P V a b) (matching P R a b) := by
  intro f hs hf
  obtain ⟨g,hg,he⟩ := Port.push f ha hs hf
  have hv : V ≤ LinearMap.ker g := by
    intro y hy
    obtain ⟨x,hx,hm⟩ := hl y hy
    have hw : Sum.elim x y ∈ matching P V a b :=
      mem_matching.mpr ⟨mem_directSum.mpr ⟨hx,hy⟩,hm⟩
    exact LinearMap.mem_ker.mpr ((he (Sum.elim x y) hx hm).trans (LinearMap.mem_ker.mp (hf hw)))
  intro z hz
  obtain ⟨hp,hm⟩ := mem_matching.mp hz
  obtain ⟨hx,hy⟩ := mem_directSum.mp hp
  exact LinearMap.mem_ker.mpr ((he z hx hm).symm.trans (LinearMap.mem_ker.mp (h g hg hv hy)))

private theorem matching_empty (P : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    matching P V (Empty.elim : Empty → ι) Empty.elim = directSum P V := by
  ext z
  rw [mem_matching]
  exact ⟨And.left,fun hz ↦ ⟨hz,fun j ↦ j.elim⟩⟩

theorem Covers.directSum (h : Covers k V R) (P : Submodule (ZMod 2) (ι → ZMod 2)) :
    Covers k (Binary.directSum P V) (Binary.directSum P R) := by
  rw [← matching_empty,← matching_empty]
  exact h.of_matching (fun _ hg ↦ Or.inl (fun x hx ↦ hg x hx (fun j ↦ j.elim)))
    (fun _ _ ↦ ⟨0,P.zero_mem,fun j ↦ j.elim⟩)

theorem Covers.matching_edge (h : Covers k V R) {i : ι} (hi : Nonloop P i) (j : κ) :
    Covers k (matching P V (fun _ : Unit ↦ i) (fun _ ↦ j))
      (matching P R (fun _ : Unit ↦ i) (fun _ ↦ j)) :=
  h.of_matching (reads_edge hi) (lifts_edge hi j)

theorem Covers.matching_triangle (h : Covers k V R) {a : Fin 3 → ι} {b : Fin 3 → κ}
    (ha : Triangle P a) (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    Covers k (matching P V a b) (matching P R a b) :=
  h.of_matching (reads_triangle ha) (lifts_triangle ha hb)

end GroupOptimization.GeneralDeltaIP.Binary
