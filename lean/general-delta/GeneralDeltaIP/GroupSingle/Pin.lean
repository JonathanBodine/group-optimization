import GeneralDeltaChallenges.RelationLiteral
import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.GroupReps.Basic

/-! # Pinning a coordinate that detects every retained swap

A short word would be a swap in a single group and be detected. If
one detected swap is available, it can be used to impose the pin
without losing any codewords.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Single

open Finset Module Block Function Wing
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {D : Set M}

theorem clean (grp : Grouped T L s r g C) (even : EvenMarks T)
    (test : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → g a = g b → Detects L d a b) :
    Clean (center (restricted L D) {Sum.inl d}) := by
  intro x hx nx
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  obtain ⟨old,sub⟩ := mem_restricted.mp mem
  by_contra! lt
  have zero : collapse g (marks E M x) = 0 := by
    by_contra nz
    exact lt.not_ge ((grp.weight _ (grp.code old) nz).trans (collapse_wt g _))
  have nz : marks E M x ≠ 0 := fun h ↦
    nx (grp.inj old L.zero_mem (h.trans (map_zero _).symm))
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
  have small : wt (marks E M x) ≤ 2 := by
    unfold wt at lt ⊢
    rw [← Nat.card_coe_set_eq] at lt ⊢
    exact Pair.support_le_two (even _ (grp.le old)) (by omega)
  obtain ⟨a,ne,eq⟩ := light_pair (z := marks E M x) (even _ (grp.le old)) small hb
  have same : g a = g b := by
    rw [eq,collapse_pair] at zero
    by_contra h
    have hit : g a ∈ support (pair (g a) (g b)) := mem_pair.mpr (.inl ⟨rfl,h⟩)
    exact hit (congrFun zero _)
  have ha : a ∈ support (marks E M x) := by rw [eq,mem_pair]; exact .inl ⟨rfl,ne⟩
  obtain ⟨y,⟨hy,marks_eq⟩,ny⟩ := test a (sub ha) b (sub hb) ne same
  have xy := grp.inj old hy (eq.trans marks_eq.symm)
  exact ny (xy ▸ pin _ rfl)

theorem onto (grp : Grouped T L s r g C) {f : I → M} (rep : Reps L g f)
    (sub : Set.range f ⊆ D) {x : Bits (E ⊕ M)} (hx : x ∈ restricted L D)
    (nx : x (.inl d) = 1) (zero : codeMap E g x = 0) :
    C ≤ (center (restricted L D) {Sum.inl d}).map (codeMap E g) := by
  intro c hc
  rw [← Representatives.onto grp rep] at hc
  obtain ⟨y,hy,rfl⟩ := hc
  obtain ⟨mem,sy⟩ := mem_restricted.mp hy
  have hy' : y ∈ restricted L D := mem_restricted.mpr ⟨mem,sy.trans sub⟩
  refine ⟨y - y (.inl d) • x,mem_center_iff.mpr ⟨(restricted L D).sub_mem hy'
    ((restricted L D).smul_mem _ hx),?_⟩,by simp [zero]⟩
  rintro i (rfl : i = Sum.inl d)
  simp [nx]

omit [Fintype I] in
theorem strict {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [Module.Finite (ZMod 2) U]
    (H : Submodule (ZMod 2) U) (code : U →ₗ[ZMod 2] Bits I)
    (le : C ≤ H.map code) {z : U} (hz : z ∈ H) (nz : z ≠ 0)
    (zero : code z = 0) : finrank (ZMod 2) C < finrank (ZMod 2) H := by
  let F := code.domRestrict H
  let w : H := ⟨z,hz⟩
  have hw : w ∈ LinearMap.ker F := LinearMap.mem_ker.mpr zero
  have nw : w ≠ 0 := fun h ↦ nz (congrArg Subtype.val h)
  have : Nontrivial (LinearMap.ker F) :=
    ⟨⟨⟨w,hw⟩,0,fun h ↦ nw (congrArg Subtype.val h)⟩⟩
  have pos : 0 < finrank (ZMod 2) (LinearMap.ker F) := Module.finrank_pos
  have lt := (Nat.lt_add_of_pos_right pos).trans_eq F.finrank_range_add_finrank_ker
  rw [show F = code.domRestrict H from rfl,LinearMap.range_domRestrict] at lt
  exact (Submodule.finrank_mono le).trans_lt lt

end GroupOptimization.GeneralDeltaIP.Relations.Single
