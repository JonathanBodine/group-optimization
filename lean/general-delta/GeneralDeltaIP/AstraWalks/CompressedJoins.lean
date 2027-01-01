import GeneralDeltaChallenges.AstraWalksPathRank
import GeneralDeltaIP.AstraWalks.NodeMenger

/-! # Projecting a path family to object nodes -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {S T₀ : Finset (Node I P)}

variable [Fintype I] [Fintype P]

theorem compressed {Q : DirPath (walkGraph f p)} (h : joins (walkGraph f p) S T₀ Q) :
    ∃ R : DirPath (steps f p), R.start ∈ S ∧ R.finish ∈ T₀ ∧
      ∀ x ∈ R.verts, Sum.inl x ∈ Q.verts := by
  obtain ⟨x,m,y,n,l,r⟩ := h
  have u := ofWalk Q.toDirWalk
  change fromTo _ Q.start Q.finish _ at u
  rw [l,r] at u
  let X := univ.filter fun z : Node I P ↦ Sum.inl z ∉ Q.verts
  have a : WalkAvoiding (steps f p) x y X :=
    avoid (down u).1 (fun z b c ↦ (mem_filter.mp c).2 (in_node.mpr b))
  obtain ⟨R,d,e,g⟩ := walkAvoiding_simple a
  exact ⟨R,d.symm ▸ m,e.symm ▸ n,fun z b ↦ Classical.byContradiction fun t ↦
    g _ b (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

theorem compressedJoins {n : ℕ} (h : disjointPaths f p S T₀ n) :
    Joins (steps f p) S T₀ n := by
  obtain ⟨Q,m,d⟩ := h
  choose R a b c using fun i ↦ compressed (m i)
  let A : Linkage (steps f p) n := ⟨R,fun i j ne z x y ↦ d ne _ (c _ z x) (c _ z y)⟩
  unfold Joins
  have dec : (fun a b : Node I P ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Node I P)) := Subsingleton.elim _ _
  rw [dec]
  refine ⟨A,?_,?_⟩
  · intro z w
    obtain ⟨i,_,rfl⟩ := mem_image.mp w
    exact a i
  intro z w
  obtain ⟨i,_,rfl⟩ := mem_image.mp w
  exact b i

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports