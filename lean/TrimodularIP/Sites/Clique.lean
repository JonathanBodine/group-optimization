import TrimodularIP.Sites.Painting

/-!
# Lemma 5.4, four mutually adjacent marks

Orient the three edges of a triangle cyclically. Every pair of the
four marks induces exactly one transition from an absent to a present
mark along this cycle. The corresponding sum of three auxiliary
positions therefore halves the total on all pair rays. The two TU
splits make this impossible on an integral triangle.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Clique

variable {m : Fin 4 → ι} {i j k l : Fin 4} {p q r x a : ι → ℤ}

/-- The coordinate Zᵢⱼ detects the transition from i absent to j present. -/
theorem transition (hv : UnitSpace V) (hall : AllPairs V m) (he : Excludes V m)
    (hm : Mandatory V m) (i j : Fin 4) (hne : j ≠ i) :
    ∃ z : ι, (∀ q, Circuit V q → 0 ≤ q → weight m q = 2 →
      q z = if q (m i) = 0 then q (m j) else 0) ∧
      ∀ x, ConePoint V x → weight m x = 0 → x z = 0 := by
  obtain ⟨a,ha⟩ := shade_exists hv he i
  obtain ⟨z,hz⟩ := opposite_vertex hv hall he hm ha ⟨j,hne⟩
  refine ⟨z,fun q hq hn hw ↦ ?_,fun x hx hw ↦
    ha.vanish hx (by rw [hw,zero_marks hx.2 hw];simp) z z.property.1⟩
  split
  · next h =>
    obtain ⟨k,hk,h⟩ := avoid_color hq hn hw h hv
    rw [hz k hk q h, h.2.2.2]
    simp [hne,eq_comm]
  · next h =>
    have h0 : 0 ≤ q (m i) := hn _
    have := (abs_le.mp (hv.unit q hq (m i))).2
    exact ha.vanish ⟨hq.elementary.mem,hn⟩ (by omega) z z.property.1

theorem impossible (hv : UnitSpace V) (hall : AllPairs V m) (he : Excludes V m)
    (hm : Mandatory V m) : False := by
  obtain ⟨a,ha,haz⟩ := transition hv hall he hm 0 1 (by decide)
  obtain ⟨b,hb,hbz⟩ := transition hv hall he hm 1 2 (by decide)
  obtain ⟨c,hc,hcz⟩ := transition hv hall he hm 2 0 (by decide)
  let f : (ι → ℤ) →+ ℤ := {
    toFun := fun x ↦ 2 * (x a + x b + x c) - weight m x
    map_zero' := by simp [weight]
    map_add' := by intros; simp only [Pi.add_apply,weight_add];ring }
  have eq (x) : f x = 2 * (x a + x b + x c) - weight m x := rfl
  have pair (q) (hq : Circuit V q) (hn : 0 ≤ q) (hw : weight m q = 2) : f q = 0 := by
    rw [eq,ha q hq hn hw,hb q hq hn hw,hc q hq hn hw,hw]
    have bin (i : Fin 4) : 0 ≤ q (m i) ∧ q (m i) ≤ 1 :=
      ⟨hn _,(abs_le.mp (hv.unit _ hq _)).2⟩
    have h₀ := bin 0
    have h₁ := bin 1
    have h₂ := bin 2
    have h₃ := bin 3
    simp [weight,Fin.sum_univ_succ] at hw
    split_ifs <;> omega
  have hfull (x) (hx : FullPoint V m x) : f x = 0 := by
    obtain ⟨q,r,z,hq,hqn,hqw,hr,hrn,hrw,hz,hzw,hs,_⟩ := perfect_matching hv he hx
    rw [hs,map_add,map_add,pair _ hq hqn hqw,pair _ hr hrn hrw,eq,
      haz z hz hzw,hbz z hz hzw,hcz z hz hzw,hzw]
    decide
  obtain ⟨p,hp⟩ := hall 0 1 (by decide)
  obtain ⟨q,hq⟩ := hall 1 2 (by decide)
  obtain ⟨r,hr⟩ := hall 2 0 (by decide)
  obtain ⟨x,hx⟩ := triangle_exists hv hall 3
  have h := triangle_identity hv hall f hfull (by unfold Others;decide) hp hq hr hx
  rw [pair p hp.1 hp.2.1 (hp.total (by decide)),pair q hq.1 hq.2.1 (hq.total (by decide)),
    pair r hr.1 hr.2.1 (hr.total (by decide)),eq,weight_three hx] at h
  omega

/-- Four-mark interface for the proof of Lemma 8.5. -/
theorem noFourMarkClique (hv : UnitSpace V) (_ : Injective m) (hall : AllPairs V m)
    (he : Excludes V m) : False := by
  obtain ⟨_,hV,hA,hE,hM⟩ := minimal_pairs hv hall he
  exact impossible hV hA hE hM

end Clique

/-- **Four mutually adjacent marks (Lemma 5.4)**. A four-clique is
encoded as an injection with arbitrary real nonnegative witnesses
for all of its pairs. Zero marks and unmarked positions are allowed. -/
theorem four_mutually_adjacent (hv : UnitSpace V) (M : Finset ι)
    (he : ∀ q, Circuit V q → 0 ≤ q →
      (∑ i ∈ M, q i) ≠ 1 ∧ (∑ i ∈ M, q i) ≠ 4) :
    ¬ ∃ m : Fin 4 → ι, Injective m ∧ (∀ j, m j ∈ M) ∧
      ∀ a b, a ≠ b → ∃ x ∈ V, 0 ≤ x ∧ ∀ i ∈ M, x i ≠ 0 ↔ i = m a ∨ i = m b := by
  rintro ⟨m,hm,hM,ha⟩
  obtain ⟨_,_,hV,hA,hE,hM'⟩ := Clique.restrict_marks hv M hm hM he ha
  exact Clique.impossible hV hA hE hM'

end GroupOptimization.TrimodularIP.Sites
