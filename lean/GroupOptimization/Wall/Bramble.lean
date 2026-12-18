module

public import GroupOptimization.Wall.Components
import all GroupOptimization.EP.QuotientWallBridge

/-!
# The bramble of generating strong components

Bramble reduction for Theorem 1.3. All centers are chosen before finding the wall.
-/

namespace GroupOptimization.Wall

open LinkageWall BrambleWall RootedWall GainGraphs PackingTransversals Finset
open scoped Classical

universe u v z

variable {V : Type u} {E : Type v} {G : Type z} [AddCommGroup G]
  {D : GainMultidigraph V E G} {k S q N w : ℕ}

/-- The property in Paper II §7.3, with one fixed wall for every deletion. -/
@[expose] public def Closing (T : WallSubdivision D.digraph q) (N : ℕ) : Prop :=
  ∀ X : Finset V, X.card < N → ∃ Q, IsSCCAfter D.digraph X Q ∧ Near T X Q ∧ Generates D Q

variable [Fintype V] [Fintype E] [Fintype G]

omit [Fintype E] [Fintype G] in
/-- A common bramble from components containing every surviving
nonzero cycle, with at least one such cycle after two deletions. -/
public theorem bramble_of_centers
    (persist : ∀ {X : Finset V}, X.card ≤ 2*S →
      ∃ C : SimpleCycle D, C.verts ⊆ univ \ X ∧ C.gain ≠ 0)
    (hc : ∀ X : Finset V, X.card < S →
      ∃ Q, IsSCCAfter D.digraph X Q ∧ Generates D Q ∧
        ∀ C : SimpleCycle D, C.verts ⊆ univ \ X → C.gain ≠ 0 → C.verts ⊆ Q) :
    ∃ (ℬ : Finset (Finset V)) (Q : Finset V → Finset V),
      SimpleIsIntersectingBramble D.digraph ℬ ∧ SimpleHittingNumberGe ℬ S ∧ Centers D.digraph ℬ S Q ∧
      ∀ X : Finset V, X.card < S → Generates D (Q X) := by
  choose! Q hQ hg hall using hc
  let ℬ := (univ.filter fun X : Finset V ↦ X.card < S).image Q
  have mem {B} : B ∈ ℬ ↔ ∃ X : Finset V, X.card < S ∧ Q X = B := by simp [ℬ]
  have meet (X Y : Finset V) (hx : X.card < S) (hy : Y.card < S) :
      (Q X ∩ Q Y).Nonempty := by
    have hu := card_union_le X Y
    obtain ⟨C,hC,hn⟩ := persist (X := X ∪ Y) (by omega)
    have h₁ : C.verts ⊆ univ \ X :=
      hC.trans (sdiff_subset_sdiff Subset.rfl subset_union_left)
    have h₂ : C.verts ⊆ univ \ Y :=
      hC.trans (sdiff_subset_sdiff Subset.rfl subset_union_right)
    exact ⟨C.start,mem_inter.mpr ⟨hall X hx C h₁ hn (cycle_start_mem C),
      hall Y hy C h₂ hn (cycle_start_mem C)⟩⟩
  refine ⟨ℬ,Q,⟨?_,?_⟩,?_,?_,hg⟩
  · intro B hb
    obtain ⟨X,hx,rfl⟩ := mem.mp hb
    exact scc_strong (hQ X hx)
  · intro B hb C hc
    obtain ⟨X,hx,rfl⟩ := mem.mp hb
    obtain ⟨Y,hy,rfl⟩ := mem.mp hc
    exact meet X Y hx hy
  · intro X hit
    by_contra! hx
    obtain ⟨v,hv⟩ := hit _ (mem.mpr ⟨X,hx,rfl⟩)
    exact (scc_mem (hQ X hx) (mem_inter.mp hv).1).1 (mem_inter.mp hv).2
  · intro X hx
    refine ⟨hQ X hx,?_⟩
    intro B hb free v hv
    obtain ⟨Y,hy,rfl⟩ := mem.mp hb
    obtain ⟨z,hz⟩ := meet X Y hx hy
    obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
    have hs := scc_strong (hQ Y hy)
    exact ((scc_mem (hQ X hx) hzx).2 v).mpr
      ⟨strong_walk hs hzy hv free,strong_walk hs hv hzy free⟩

public theorem Critical.bramble (h : Critical D k S) :
    ∃ (ℬ : Finset (Finset V)) (Q : Finset V → Finset V),
      SimpleIsIntersectingBramble D.digraph ℬ ∧ SimpleHittingNumberGe ℬ S ∧ Centers D.digraph ℬ S Q ∧
      ∀ X : Finset V, X.card < S → Generates D (Q X) :=
  bramble_of_centers (fun hx ↦ h.persists hx) (fun _ hx ↦ h.center hx)

public theorem Critical.wall (h : Critical D k (N*w)) (hw : 0 < w)
    (hn : 1 ≤ N) (hq : N < q) (hu : Unrooted.{u} q w) :
    ∃ T : WallSubdivision D.digraph q, Closing (D := D) T N := by
  obtain ⟨ℬ,Q,hb,ht,hc,hg⟩ := h.bramble
  have wide : N ≤ N*w := Nat.le_mul_of_pos_right _ hw
  obtain ⟨T,hr⟩ := localize hu hn hq hb ht (Q := Q) (fun X hx ↦ hc X (hx.trans_le wide))
  exact ⟨T,fun X hx ↦ ⟨Q X,(hc _ (hx.trans_le wide)).1,
    (near_iff ..).mpr (hr X hx),hg _ (hx.trans_le wide)⟩⟩

end GroupOptimization.Wall
