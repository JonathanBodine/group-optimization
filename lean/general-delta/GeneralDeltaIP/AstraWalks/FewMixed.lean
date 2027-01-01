import GeneralDeltaIP.AstraWalks.GreedySites
import GeneralDeltaIP.AstraWalks.Reduce
import GeneralDeltaIP.AstraWalks.LostDisplays

/-! # Bounding all mixed objects by local loss and a disjoint collection of supports -/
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
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}
open Rational
variable {δ : Diff (Link f p) ℂ} {v : V} {e : Transition f p}
  {t : Two (FieldOf f p)} {o : Node I P}

variable [Fintype V] [Fintype I] [Fintype P]

theorem nearby_active (h : ¬ Disjoint (vertexSet δ t) X) :
    ∃ i j, ¬Disjoint (Equality.active (dirs f p) δ (t i j)) (nearby f p X) := by
  obtain ⟨v,m,x⟩ := not_disjoint_iff.mp h
  obtain ⟨e,a,b⟩ := (mem_filter.mp m).2
  have l : ∃ i j, δ (.inl e) (t i j) ≠ 0 := by
    by_contra! no
    exact b (Matrix.ext fun i j ↦ no i j)
  obtain ⟨i,j,k⟩ := l
  exact ⟨i,j,not_disjoint_iff.mpr ⟨e.val.1.1,active_mem.mpr ⟨e,Or.inl rfl,k⟩,
    mem_filter.mpr ⟨mem_univ _,e.val.1,rfl,(v,true),a.1,x⟩⟩⟩

theorem neighborhood (hd : Partial δ) (A : Finset (Node I P)) (Θ : Node I P → Two (FieldOf f p))
    (joint : Joint (space (discrepancy f p γ ψ g)) (transfer f p) A)
    (rep : ∀ u ∈ A, basisChange (transfer f p) (paint f p γ ψ g) (discrepancy f p γ ψ g) u (Θ u))
    (cut : Isolated (dirs f p) (sources I P) R (nearby f p X)) :
    (A.filter fun u ↦ ¬Disjoint (vertexSet δ (Θ u)) X).card ≤ 20*R.card := by
  let B := A.filter fun u ↦ ¬Disjoint (vertexSet δ (Θ u)) X
  have sub : B ⊆ A := filter_subset _ _
  choose! i j m using fun u (h : u ∈ B) ↦ nearby_active (mem_filter.mp h).2
  obtain ⟨d,varies,_,live⟩ := many (variation hd) (s := 0) (fun _ ↦ map_zero _) B
    (fun u ↦ Θ u (i u) (j u)) m
  obtain ⟨W,dim,lose⟩ := lost_displays γ ψ g cut varies
  refine ((joint.mono sub).loss W (fun u h ↦ lose u _ (rep _ (sub h)) ?_)).trans dim
  exact fun eq ↦ live _ h (congrArg (fun T ↦ T (i u) (j u)) eq)

theorem fewMixed : FewMixed := by
  intro V I P G _ _ _ _ f p γ ψ g q c pack M N Y b₀ low A Θ joint ok
  obtain ⟨δ,hd⟩ := exists_partial (Link f p) ℂ
  have free (u) (m : u ∈ A) : objFree M Y u := by
    have t := joint ∅ (empty_subset _) u m (notMem_empty _)
    rw [hull_empty] at t
    exact t
  apply greedy_sites pack A (fun u ↦ vertexSet δ (Θ u)) (b₀ := 21*b₀)
  · exact fun i m ↦ site_negative hd (free i m) (ok i m).1 (ok i m).2
  intro i m
  obtain ⟨R,lim,cut⟩ := isolate_site pack hd low (free i m) (ok i m).1
  exact (neighborhood hd A Θ joint (fun u l ↦ (ok u l).1) cut).trans
    (Nat.mul_le_mul (by decide) lim)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
