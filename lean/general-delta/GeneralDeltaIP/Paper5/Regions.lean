import GeneralDeltaChallenges.Paper5Spectrum
import GeneralDeltaIP.FlowEquality.Region

/-! # Assemble realized gains on the surviving physical graph

This strengthens Flow.Equality.Solved in the earlier proof. In particular
the words used on one side of a split avoid the vertices deleted on both sides.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset GainGraphs PackingTransversals WallAccess BrambleWall Packing GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Critical
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R T U X : Finset V} {S : Finset (State V)} {d k : ℕ}

def Survives (f : I → Dart V) (γ : I → G) (R : Finset V) (d : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ d ∧ ∀ g ∈ gains f γ (R \ X), Realized f γ (R \ X) g

theorem Survives.weaken (h : Survives f γ R d) (le : d ≤ k) : Survives f γ R k := by
  obtain ⟨X,small,ok⟩ := h
  exact ⟨X,small.trans le,ok⟩

theorem Survives.prepend (h : Survives f γ (R \ X) d) (le : X.card + d ≤ k) :
    Survives f γ R k := by
  obtain ⟨Y,small,ok⟩ := h
  refine ⟨X ∪ Y,(card_union_le ..).trans ((Nat.add_le_add_left small _).trans le),?_⟩
  rw [← sdiff_sdiff_left]
  exact ok

theorem Survives.inside (h : Survives f γ R d) :
    ∃ X ⊆ R, X.card ≤ d ∧ ∀ g ∈ gains f γ (R \ X), Realized f γ (R \ X) g := by
  obtain ⟨X,small,ok⟩ := h
  refine ⟨R ∩ X, inter_subset_left, (card_le_card inter_subset_right).trans small, ?_⟩
  rwa [show R \ (R ∩ X) = R \ X by ext; simp]

theorem Survives.split [Fintype V] (block : Block f R S)
    (h : Survives f γ (sites S) d) (k' : Survives f γ (R \ sites S) k) :
    Survives f γ R (d+k) := by
  obtain ⟨X,hX,small,a⟩ := h.inside
  obtain ⟨Y,hY,tiny,b⟩ := k'.inside
  refine ⟨X ∪ Y,(card_union_le ..).trans (Nat.add_le_add small tiny),?_⟩
  have le : gains f γ (R \ (X ∪ Y)) ≤ gains f γ (sites S \ X) ⊔
      gains f γ ((R \ sites S) \ Y) := by
    apply gains_le.mpr
    intro C sub
    have within := sites_sub.mpr sub
    have inside := within.trans sdiff_subset
    by_cases dis : Disjoint (sites S) (sites C.verts)
    · apply le_sup_right (α := AddSubgroup G)
      apply cycle_mem
      intro v hv
      obtain ⟨hr,hxy⟩ := mem_sdiff.mp (within hv)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hr,disjoint_right.mp dis hv⟩,
        fun hy ↦ hxy (mem_union_right _ hy)⟩
    apply le_sup_left (α := AddSubgroup G)
    apply cycle_mem
    have hs : sites C.verts ⊆ sites S := by
      rcases block.orient inside (cycle_strong C) (cycle_live C) dis with e | e
      · exact sites_mono e
      simpa only [sites_reverse] using sites_mono e
    exact fun _ hv ↦ mem_sdiff.mpr ⟨hs hv,fun hx ↦
      (mem_sdiff.mp (within hv)).2 (mem_union_left _ hx)⟩
  intro g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp (le hg)
  refine (a x hx).add (b y hy) (Disjoint.mono sdiff_subset sdiff_subset
    disjoint_sdiff_self_right) ?_ ?_
  · intro v hv
    obtain ⟨inf,avoid⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨block.sub inf, fun h ↦ (mem_union.mp h).elim avoid
      (fun hy ↦ (mem_sdiff.mp (hY hy)).2 inf)⟩
  intro v hv
  obtain ⟨inf,avoid⟩ := mem_sdiff.mp hv
  obtain ⟨hr,no⟩ := mem_sdiff.mp inf
  exact mem_sdiff.mpr ⟨hr, fun h ↦ (mem_union.mp h).elim (fun hx ↦ no (hX hx)) avoid⟩


end GroupOptimization.GeneralDeltaIP.Paper.S5
