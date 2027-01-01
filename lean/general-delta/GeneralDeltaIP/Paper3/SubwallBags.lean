import GeneralDeltaIP.Paper3.SubwallLinear
import GeneralDeltaIP.WingChart.Basic

/-!
# Keeping the branch sets connected while balancing binary gains
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open Grid WallGraph Interior

open Wall Subdivision

variable {R : I → Set V} {l h : J → I}

def withinBags (a b : E → V) (R : I → Set V) :=
  {e | ∃ i, a e ∈ R i ∧ b e ∈ R i}

def fits (a b : E → V) (z : Bits E) (p : Bits V) :=
  {e | p (a e) + p (b e) = z e}

/-- Prescribe the gains on a coordinate basis of the internal edges.
The basis is found by column elimination. -/
theorem internal [Fintype E] (G : Model a b Set.univ l h R) (z : Bits E) :
    ∃ p, ∀ i, Tied a b (fits a b z p) (R i) := by
  let S := withinBags a b R
  let W := project (graph a b) S
  obtain ⟨P⟩ := Wing.chart_exists W Set.univ
  obtain ⟨v,⟨_,⟨p,rfl⟩,rfl⟩,_,values⟩ := (P.basis (z ∘ Subtype.val)).exists
  refine ⟨p,?_⟩
  intro i q agree
  let g (x) := if x ∈ R i then q x else 0
  let y := restrictCoords (ZMod 2) S (Clique.cuts a b g)
  have zero : y = 0 := by
    apply (P.basis 0).unique _ ⟨W.zero_mem,Set.subset_univ _,fun _ _ ↦ rfl⟩
    refine ⟨⟨_,⟨g,rfl⟩,rfl⟩,Set.subset_univ _,?_⟩
    rintro e ⟨_,he⟩
    obtain ⟨j,ha,hb⟩ := e.property
    change g (a e.val) + g (b e.val) = 0
    by_cases eq : j = i
    · subst j
      have match' : e.val ∈ fits a b z p := values e ⟨Set.mem_univ _,he⟩
      have same := agree _ ha _ hb ⟨e.val,match',Or.inl ⟨rfl,rfl⟩⟩
      simp [g,ha,hb,same,CharTwo.add_self_eq_zero]
    have x : a e.val ∉ R i := fun ha' ↦ eq (G.apart _ _ _ ha ha')
    have y : b e.val ∉ R i := fun hb' ↦ eq (G.apart _ _ _ hb hb')
    simp [g,x,y]
  have same (e : E) (ha : a e ∈ R i) (hb : b e ∈ R i) : q (a e) = q (b e) := by
    have eq : g (a e) + g (b e) = 0 := congrFun zero ⟨e,⟨i,ha,hb⟩⟩
    simp [g,ha,hb] at eq
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ eq
  apply G.tied i q
  rintro _ ha _ hb ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact same e ha hb
  exact (same e hb ha).symm

/-- Extend an adjustment by a constant on each branch. -/
theorem adjust (G : Model a b Set.univ l h R) (u : Bits I) :
    ∃ q : Bits V, ∀ i, ∀ x ∈ R i, q x = u i := by
  have ex (x) : ∃ c, ∀ i, x ∈ R i → c = u i := by
    by_cases hit : ∃ i, x ∈ R i
    · obtain ⟨i,hx⟩ := hit
      exact ⟨u i,fun j hy ↦ congrArg u (G.apart _ _ _ hx hy)⟩
    exact ⟨0,fun j hy ↦ (hit ⟨j,hy⟩).elim⟩
  choose q hq using ex
  exact ⟨q,fun i x hx ↦ hq x i hx⟩

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
