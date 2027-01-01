import GeneralDeltaIP.Paper3.SparseProtected

/-!
# Lifting a star partition through the singleton cells
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}

open Grid (Vertex)
open Interior (left right)
open Finset
open BoxGrid (Bridge Tied Distinct)
open Wall (Site Link lo hi kept)
open Tracks (col row Mark owner inside)
open Perimeter (spacing stripWidth usable ratio)
open Subdivision (source target Steps)


variable {a z : E → V} {l u : F → W} {q' : V → W}

theorem pullBridge (model : Switch.Model a z l u q') {S T : Set W}
    (edge : Bridge l u S T) : Bridge a z (q' ⁻¹' S) (q' ⁻¹' T) := by
  obtain ⟨e,he⟩ := edge
  obtain ⟨i,hi⟩ := model.edges e
  refine ⟨i,?_⟩
  simp only [Set.mem_preimage,Set.mem_singleton_iff] at hi ⊢
  rcases hi with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t]
  · exact he
  exact he.symm.imp And.symm And.symm

theorem pullTied (model : Switch.Model a z l u q') {S : Set W}
    (connected : Tied l u S) : Tied a z (q' ⁻¹' S) := by
  intro w steady
  choose f hf using model.onto
  have same (v) (hv : q' v ∈ S) : w v = w (f (q' v)) := by
    refine model.cells (q' v) w ?_ v rfl _ (hf _)
    intro e h g
    exact steady e (show q' (a e) ∈ S from (Eq.symm h) ▸ hv)
      (show q' (z e) ∈ S from (Eq.symm g) ▸ hv)
  have tie (e : F) (s : l e ∈ S) (t : u e ∈ S) : w (f (l e)) = w (f (u e)) := by
    obtain ⟨i,h⟩ := model.edges e
    have aux (v y) (eq : q' v = y) (hy : y ∈ S) : w v = w (f y) :=
      eq ▸ same v (eq.symm ▸ hy)
    rcases h with ⟨b,c⟩|⟨b,c⟩
    · have le : q' (a i) = l e := b
      have ri : q' (z i) = u e := c
      exact (aux _ _ le s).symm.trans
        ((steady i (show q' (a i) ∈ S by rwa [le]) (show q' (z i) ∈ S by rwa [ri])).trans
          (aux _ _ ri t))
    have le : q' (z i) = l e := c
    have ri : q' (a i) = u e := b
    exact (aux _ _ le s).symm.trans
      ((steady i (show q' (a i) ∈ S by rwa [ri]) (show q' (z i) ∈ S by rwa [le])).symm.trans
        (aux _ _ ri t))
  intro v hv y hy
  exact (same v hv).trans
    ((connected (w ∘ f) tie _ hv _ hy).trans (same y hy).symm)

theorem pullStar (model : Switch.Model a z l u q') {t : W → Option J}
    (star : Switch.Star l u t) : Switch.Star a z (t ∘ q') :=
  ⟨star.1.comp model.onto,fun j ↦ pullTied model (star.2.1 j),
    fun j ↦ pullBridge model (star.2.2 j)⟩

theorem pullMoves (model : Switch.Model a z l u q') {x : R → V} {g : R → J}
    (fixed : Switch.Fixed q' (Set.range x)) (move : Switch.Movable l u (q' ∘ x) g) :
    Switch.Movable a z x g := by
  obtain ⟨ref,move⟩ := move
  refine ⟨ref ∘ q',?_⟩
  intro b
  obtain ⟨t,star,same,hit⟩ := move b
  refine ⟨t ∘ q',pullStar model star,?_,hit⟩
  intro v hv
  apply same
  rintro ⟨i,eq⟩
  exact hv ⟨i,(fixed _ (Set.mem_range_self i) v (Eq.symm eq)).symm⟩

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
