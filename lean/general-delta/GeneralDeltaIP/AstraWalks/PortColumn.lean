import GeneralDeltaIP.AstraWalks.PortLinks
import GeneralDeltaIP.AstraWalks.FreeRows

/-! # Counting damaged columns after subdivision -/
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

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}

variable {K : Cut F O} {J : Split f (Port O)} {p q : Port O}

variable {X : Finset (Site V O)} {j k : Fin w} {i t : Fin r}


def col (F : Mosaic D r w) (O : Box r w) (j : Fin w) : Set (Site V O) :=
  {v | match v with
    | .inl x => x ∈ F.column j
    | .inr o => o.1.val = j}

theorem columns (F : Mosaic D r w) (O : Box r w) :
    Pairwise fun j k ↦ Disjoint (col F O j) (col F O k) := by
  intro j k n
  apply Set.disjoint_left.mpr
  rintro (v|p) h e
  · exact Set.disjoint_left.mp (F.cols_disjoint n) h e
  exact n ((show p.1.val = j from h).symm.trans e)

theorem intact_iff : intact F X j ↔ col F O j ⊆ (X : Set _)ᶜ := by
  constructor
  · rintro h (v|p) m
    · exact h.1 _ m
    exact h.2 _ m
  exact fun h ↦ ⟨fun x m ↦ h (show Sum.inl x ∈ col F O j from m),
    fun p m ↦ h (show Sum.inr p ∈ col F O j from m)⟩

theorem intact.free (p : intact F X j) : F.column j ⊆ (X.toLeft : Set V)ᶜ := by
  intro v h
  exact fun z ↦ p.1 _ h (by simpa using (show v ∈ X.toLeft from z))

theorem intact.pin (h : intact F X p.1.val) : Sum.inr p ∉ X := h.2 p rfl

theorem someIntact (F : Mosaic D r w) (e : Fin n ↪ Column O) (h : X.card < n) :
    ∃ i, intact F X (e i).val := by
  obtain ⟨i,p⟩ := freeIn (columns F O) (fun i ↦ (e i).val)
    (fun _ _ z ↦ e.injective (Subtype.ext z)) h
  exact ⟨i,intact_iff.mpr p⟩

theorem room (o : O.Proper l τ υ) : Nonempty (Fin l ↪ Column O) := by
  unfold Box.Proper at o
  let j (i : Fin l) : Fin w := ⟨O.left.val+i.val,by omega⟩
  have t (i : Fin l) : (j i).val ∈ O.cols 0 := by simp [Box.cols,j]; omega
  refine ⟨⟨fun i ↦ ⟨j i,t i⟩,?_⟩⟩
  intro i k h
  have g : j i = j k := congrArg Subtype.val h
  simpa [j,Fin.ext_iff] using g

theorem old_bound (X : Finset (Site V O)) : X.toLeft.card ≤ X.card := by
  exact card_le_card_of_injOn Sum.inl (by intro x h; simpa using h)
    (Sum.inl_injective.injOn)

def kill (F : Mosaic D r w) (pos : 0 < r) (X : Finset (Site V O)) : Finset V :=
  let W := hits (col F O) univ X
  X.toLeft ∪ W.image (fun j ↦ (F.top pos j).1) ∪ W.image (fun j ↦ (F.bottom pos j).1)

theorem kill_size (F : Mosaic D r w) (pos : 0 < r) (X : Finset (Site V O)) :
    (kill F pos X).card ≤ 3*X.card := by
  have h := hits_bound _ univ X (columns F O)
  unfold kill
  exact (card_union_le ..).trans ((Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (old_bound X) (card_image_le.trans h))) (card_image_le.trans h)).trans
      (by omega))

theorem survivor {pos : 0 < r} (h : (F.top pos j).1 ∉ kill F pos X ∨
    (F.bottom pos j).1 ∉ kill F pos X) : intact F X j := by
  by_contra n
  have m : j ∈ hits (col F O) univ X := mem_filter.mpr ⟨mem_univ _,fun z ↦ n (intact_iff.mpr z)⟩
  rcases h with e|e
  · exact e (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ m)))
  exact e (mem_union_right _ (mem_image_of_mem _ m))

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
