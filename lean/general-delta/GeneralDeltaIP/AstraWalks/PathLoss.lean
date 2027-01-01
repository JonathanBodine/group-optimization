import GeneralDeltaIP.AstraWalks.Fleet

/-! # Losses to path, column and box deletions -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}


def pathHit (P : Linkage D n) (X : Finset V) :=
  univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x.1 ∈ X

theorem path_loss (P : Linkage D n) (X : Finset V) :
    (pathHit P X).card ≤ 2*X.card := by
  let Y := X ×ˢ (univ : Finset Bool)
  let Z (v : State V) := univ.filter (fun i ↦ v ∈ (P.paths i).verts)
  have m (v) : (Z v).card ≤ 1 := card_le_one.mpr fun i a j b ↦ by
    by_contra e
    exact P.disjoint e (mem_filter.mp a).2 (mem_filter.mp b).2
  refine (card_le_card ?_).trans ((card_biUnion_le_card_mul Y Z 1
    (fun v _ ↦ m v)).trans (by simp [Y,mul_comm]))
  intro i p
  obtain ⟨x,k,u⟩ := (mem_filter.mp p).2
  exact mem_biUnion.mpr ⟨x,mem_product.mpr ⟨u,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,k⟩⟩

def endpointLoss (O : Box r w) (l : ℕ) (e : Fin n ↪ Fin w) :=
  univ.filter fun i ↦ (e i).val ∈ O.cols l

theorem endpoint_loss {d : ℕ} (h : O.standard l τ d) (e : Fin n ↪ Fin w) :
    (endpointLoss O l e).card ≤ 3*l := by
  have c := h.2.2
  rw [← card_range (3*l)]
  refine card_le_card_of_injOn (fun i ↦ (e i).val - 3*l*d) ?_ ?_
  · intro i p
    have k := (mem_filter.mp p).2
    simp only [Box.cols,Set.mem_Icc] at k
    apply mem_range.mpr
    dsimp only
    omega
  intro i p j q z
  have k := (mem_filter.mp p).2
  have u := (mem_filter.mp q).2
  simp only [Box.cols,Set.mem_Icc] at k u
  dsimp only at z
  exact e.injective (by omega)

variable {P : Fleet F pos f side n}

def damage (P : Fleet F pos f side n) (O : Box r w) (l : ℕ) (X : Finset V) :=
  pathHit P.paths X ∪ hits (F.column ∘ P.src) univ X ∪ hits (F.column ∘ P.dst) univ X ∪
    endpointLoss O l P.src ∪ endpointLoss O l P.dst

theorem losses (P : Fleet F pos f side n) {d : ℕ} (h : O.standard l τ d) (X : Finset V) :
    (damage P O l X).card ≤ 4*X.card+6*l := by
  have b (e : Fin n ↪ Fin w) := hits_bound (F.column ∘ e) univ X
    (fun _ _ d ↦ F.cols_disjoint (e.injective.ne d))
  unfold damage
  refine (card_union_le ..).trans ?_
  refine le_trans (Nat.add_le_add (card_union_le ..) (endpoint_loss h _)) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add (card_union_le ..) (endpoint_loss h _)) le_rfl) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (card_union_le ..)
    (b _)) le_rfl) le_rfl) ?_
  have := path_loss P.paths X
  have := b P.src
  omega

theorem good_path {i : Fin n} (h : O.Proper l τ τ) (p : 0 < l)
    (live : i ∉ damage P O l X) :
    (∀ x ∈ (P.paths.paths i).verts, x.1 ∉ X) ∧
    F.column (P.src i) ⊆ grounds F O X ∧ F.column (P.dst i) ⊆ grounds F O X := by
  simp only [damage,pathHit,hits,endpointLoss,mem_union,mem_filter,mem_univ,true_and,
    not_or,not_not,Function.comp_apply,not_exists,not_and] at live
  exact ⟨live.1.1.1.1,freeColumn h p _ live.1.2 live.1.1.1.2,freeColumn h p _ live.2 live.1.1.2⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
