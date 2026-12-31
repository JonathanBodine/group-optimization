import GeneralDeltaIP.FlowEqualityGeometry.Test
import GeneralDeltaIP.RobustMarks.Remove

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- Three disjoint candidates, each missed by the deletions made for the others. -/
structure Batch (M : Rack f γ R h l t) where
  idx : Fin 3 ↪ Fin t
  X : Fin 3 → Finset V
  Y : Finset V
  sub : ∀ j, X j ⊆ Y
  size : Y.card ≤ l
  good : ∀ i j, i ≠ j → idx j ∉ M.dirty (X i)

namespace Batch

variable {M : Rack f γ R h l t} (B : Batch M)

def free (j : Fin 3) (x : State V) := x.1 ∉ M.bulk (B.idx j)

def Mark (x : State V) (d : Bool) (a : G) : Prop :=
  ∀ j, B.free j x → M.Exposed (B.idx j) (B.X j) d x a

theorem small (j) : (B.X j).card ≤ l := (card_le_card (B.sub j)).trans B.size

theorem usable {j : Fin 3} (hx : B.free j x) (hy : x.1 ∈ (↑(R \ B.Y) : Set V)) :
    x.1 ∈ M.around (B.idx j) (B.X j) :=
  ⟨sdiff_subset_sdiff (Subset.refl _) (B.sub j) hy,hx⟩

theorem one {i j : Fin 3} (hx : ¬ B.free i x) (hy : ¬ B.free j x) : i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (M.apart (B.idx.injective.ne ne))
    (not_not.mp hx) (not_not.mp hy)

theorem third (x y : State V) : ∃ j, B.free j x ∧ B.free j y := by
  by_contra! h
  have hx : ∀ i j : Fin 3, i ≠ j → ¬ B.free i x → B.free j x :=
    fun _ _ ne hi hj ↦ ne (B.one hi (fun h ↦ h hj))
  by_cases a : B.free 0 x
  · have b := h 0 a
    have c : ¬ B.free 1 x := fun c ↦ (by decide : (0 : Fin 3) ≠ 1) (B.one b (h 1 c))
    exact (by decide : (0 : Fin 3) ≠ 2) (B.one b (h 2 (hx 1 2 (by decide) c)))
  exact (by decide : (1 : Fin 3) ≠ 2) (B.one (h 1 (hx 0 1 (by decide) a))
    (h 2 (hx 0 2 (by decide) a)))

theorem mark {i} (hx : ¬ B.free i x) : ∃ d a, B.Mark x d a := by
  obtain ⟨u,a,eq,access⟩ := M.contact (B.idx i) x.1 (not_not.mp hx)
  obtain ⟨d,hd⟩ : ∃ d, read d x = u := by
    rcases mate_cases eq with rfl|e
    · exact ⟨true,rfl⟩
    exact ⟨false,e.symm⟩
  refine ⟨d,a,fun j hj ↦ ?_⟩
  have ne : j ≠ i := fun h ↦ hx (h ▸ hj)
  exact fun k hk ↦ hd.symm ▸ access (B.idx j) (B.idx.injective.ne ne)
    (B.X j) (B.small j) (B.good j i ne) k hk

theorem center {k : Fin M.n} (hk : k ∉ M.miss B.Y) : B.Mark (M.mid k) true 0 :=
  fun j _ ↦ M.center (B.idx j) _ (B.small j) k (fun h ↦ hk (M.mono (B.sub j) h))

theorem flip {d} (hx : B.Mark x d a) : B.Mark (mate x) (!d) a := by
  intro j hj k hk
  rw [read_not]
  exact hx j hj k hk

/-- Propagate a law on trips between consecutive marked positions.
An endpoint may itself be on the boundary of a protected region. -/
theorem bridge
    (Q : Bool → G → Bool → G → G → Prop)
    (trans : ∀ d a e b z g m n, Q d a e b m → Q e b z g n → Q d a z g (m+n))
    (step : ∀ j x y d e a b c, M.Exposed (B.idx j) (B.X j) d x a →
      M.Exposed (B.idx j) (B.X j) e y b →
      Trip f γ (M.around (B.idx j) (B.X j)) Set.univ x y c → Q d a e b c)
    {d e c} (hx : B.Mark x d a) (hy : B.Mark y e b)
    (p : Trip f γ (↑(R \ B.Y)) Set.univ x y c) : Q d a e b c := by
  let sectionPath (x z : State V) (g : G) :=
    ∀ j, B.free j x → B.free j z →
      Trip f γ (M.around (B.idx j) (B.X j)) Set.univ x z g
  have close {u v i j s t r} (hu : B.Mark u i s) (hv : B.Mark v j t)
      (p : sectionPath u v r) : Q i s j t r := by
    obtain ⟨l,hl,hk⟩ := B.third u v
    exact step l _ _ _ _ _ _ _ (hu l hl) (hv l hk) (p l hl hk)
  suffices ∀ {z y c}, Trip f γ (↑(R \ B.Y)) Set.univ z y c →
      ∀ {d x a e b g}, B.Mark x d a → B.Mark y e b →
        sectionPath x z g → Q d a e b (g+c) by
    simpa using this p hx hy (g := 0) (fun _ h _ ↦ .nil (B.usable h p.first))
  intro z y c p
  induction p with
  | nil =>
    intro d x a e b g hx hy sec
    rw [add_zero]
    exact close hx hy sec
  | @head z v y c hz i _ go rest ih =>
    intro d x a e b g hx hy sec
    have edge : sectionPath z v (γ i) := fun _ h k ↦
      .single (B.usable h hz) (B.usable k rest.first) (Set.mem_univ _) go
    by_cases empty : ∀ j, B.free j z
    · rw [← add_assoc]
      exact ih hx hy (fun j h k ↦ (sec j h (empty j)).trans (edge j (empty j) k))
    obtain ⟨j,hj⟩ := not_forall.mp empty
    obtain ⟨s,r,mark⟩ := B.mark hj
    exact trans _ _ _ _ _ _ _ _ (close hx mark sec) (ih mark hy edge)

end Batch

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
