import GeneralDeltaChallenges.AstraRegularWall
import GeneralDeltaIP.Paper3.BinaryWall
import GeneralDeltaIP.Width.Balanced

/-! # Walls with no clique exclusion

A complete graph on the vertices of a cone over a grid contains the cone
by restriction. Hence the extra case omitted by the earlier threshold is
covered on the dual side by the cone argument.
-/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Function GroupOptimization.GeneralDeltaIP.Flag
open Paper.S3
open scoped Classical

theorem smallSides : SmallSides := by
  intro E _ U s w size mono control width
  obtain ⟨S, low, balanced⟩ := balanced_cut U size
  exact balanced.trans (Nat.mul_le_mul_left _ ((control S).trans (mono (low.trans width))))

theorem gridGrowth : GridGrowth := by
  intro s mono m
  obtain ⟨b, h⟩ := binaryGridGrowth s mono (max 4 m) (le_max_left _ _)
  exact ⟨b, fun U size control ↦
    (h U size control).trans (Grid.gradient_minor (le_max_right _ _))⟩

namespace Cones

open Grid Prune Replication

variable {n : ℕ}

private def a : Cone n → Option (Vertex n)
  | .inl (.inl (i,j)) => some (i.castSucc, j)
  | .inl (.inr (i,j)) => some (i, j.castSucc)
  | .inr v => some v

private def b : Cone n → Option (Vertex n)
  | .inl (.inl (i,j)) => some (i.succ, j)
  | .inl (.inr (i,j)) => some (i, j.succ)
  | .inr _ => none

private theorem no_reverse (e f : Cone n) : a e = b f → b e ≠ a f := by
  rcases e with (⟨i,j⟩|⟨i,j⟩)|v <;> rcases f with (⟨s,t⟩|⟨s,t⟩)|u <;>
    simp [a,b,Fin.ext_iff] <;> intros <;> omega

private theorem unique_edge (e f : Cone n) : a e = a f → b e = b f → e = f := by
  rcases e with (⟨i,j⟩|⟨i,j⟩)|v <;> rcases f with (⟨s,t⟩|⟨s,t⟩)|u <;>
    simp [a,b,Fin.ext_iff] <;> intros <;> omega

private theorem swap : ∀ x y : ZMod 2, x - y = y - x := by decide

theorem clique (n : ℕ) : ∃ p, HasMinor (Clique.gradient p) (cone n) := by
  let p := Fintype.card (Option (Vertex n))
  let v := Fintype.equivFin (Option (Vertex n))
  have ne (e : Cone n) : v (a e) ≠ v (b e) := fun eq ↦
    no_reverse e e (v.injective eq) (v.injective eq).symm
  let f : Cone n → Clique.Edge p := fun e ↦
    if h : v (a e) < v (b e) then ⟨(v (a e),v (b e)),h⟩
    else ⟨(v (b e),v (a e)),lt_of_le_of_ne (le_of_not_gt h) (ne e).symm⟩
  have inj : Injective f := by
    intro e d eq
    unfold f at eq
    split_ifs at eq <;> simp only [Subtype.mk.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at eq
    · exact unique_edge _ _ eq.1 eq.2
    · exact (no_reverse _ _ eq.1 eq.2).elim
    · exact (no_reverse _ _ eq.2 eq.1).elim
    · exact unique_edge _ _ eq.2 eq.1
  have edge (x : Bits (Fin p)) (e : Cone n) :
      Clique.difference p x (f e) = x (v (a e)) - x (v (b e)) := by
    unfold f
    split
    · rfl
    · exact swap _ _
  have eq : copies (Clique.gradient p) f = cone n := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨fun i ↦ x (v (some i)) - x (v none), ?_⟩
      funext e
      change _ = Clique.difference p x (f e)
      rw [edge]
      rcases e with (⟨i,j⟩|⟨i,j⟩)|w <;> simp [a,b,rays,difference]
    rintro ⟨x,rfl⟩
    let z : Bits (Fin p) := fun i ↦ (v.symm i).elim 0 x
    refine ⟨_,⟨z,rfl⟩,?_⟩
    funext e
    change Clique.difference p z (f e) = _
    rw [edge]
    rcases e with (⟨i,j⟩|⟨i,j⟩)|w <;> simp [z,a,b,rays,difference]
  refine ⟨p,?_⟩
  rw [← eq]
  exact (Minor.refl (U := Clique.gradient p)).has.read_inj inj

open Mosaic


private theorem apexProjection : ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → HasMinor U (cone n) →
    ∃ S : Set E, HasMinor (project U S) (cone m) ∧ Clique.Graphical (project U S) := by
  intro k m
  obtain ⟨r,draw⟩ := regularGrids (m+2)
  obtain ⟨n,prune⟩ := Retain.apex k r
  refine ⟨n,?_⟩
  intro E _ U length minor
  obtain ⟨S,reg,small⟩ := prune U length minor
  obtain ⟨T,deep,graph⟩ := inside U _ S ((draw _ reg).2 small)
  exact ⟨T,deep.trans (cone_minor (by omega)),graph.resolve_right (forceCone _ _ (by omega) deep)⟩


open BoxGrid Interior

private theorem conePatterns : ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → HasMinor U (Prune.cone n) → Patterns U m := by
  intro k m
  obtain ⟨n,keep⟩ := apexProjection k (m+4)
  refine ⟨n,?_⟩
  intro E _ U count minor
  obtain ⟨S,cone,graph⟩ := keep U count minor
  obtain ⟨P,f,inj,off,read⟩ := (readMinor _ _).mp cone
  exact Patterns.inside (graphicPatterns _ m graph ((readMinor _ _).mpr
    ⟨P,_,inj.comp Sum.inl_injective,fun i ↦ off _,Mosaic.ordinary read⟩))

end Cones

theorem walls : Walls := by
  intro k r large
  obtain ⟨q, force⟩ := Cones.conePatterns k (2*r)
  obtain ⟨p, cone⟩ := Cones.clique q
  obtain ⟨n, draw⟩ := wallThreshold k p r (by omega)
  refine ⟨n, ?_⟩
  intro E _ U m size length minor
  by_cases h : HasMinor (dual U) (Clique.gradient p)
  · exact .inr (Wall.fromPatterns (force _ (by rwa [dual_eq]) (h.trans cone)))
  exact draw U length h (minor.trans (Grid.gradient_minor size))

end GroupOptimization.GeneralDeltaIP.Astra.Regular
