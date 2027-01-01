import GeneralDeltaIP.AstraWalks.OffsetsTests
import GeneralDeltaIP.AstraWalks.StandardBoxes

/-! # A separated box free of all marked incidence indices -/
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

variable [AddCommGroup G] {χ : AddChar G ℂ} {g g' : G}

open Tape

variable {M : Finset (Mosaic.Tag r w)}

def Spare (M : Finset (Mosaic.Tag r w)) (O : Box r w) (l : ℕ) :=
  ∀ z ∈ M, z.1.1.val ∉ O.rows l ∧ z.2.1.1.val ∉ O.rows l

theorem spareBox {B : Fin n → Box r w} (c : Separated B l τ υ)
    (h : 2*M.card < n) : ∃ i, Spare M (B i) l := by
  let R := M.image fun z ↦ z.1.1.val
  let S := M.image fun z ↦ z.2.1.1.val
  have k : (R ∪ S).card < n := (card_union_le _ _).trans_lt
    ((Nat.add_le_add card_image_le card_image_le).trans_lt (by rwa [← two_mul]))
  obtain ⟨i,p⟩ := freeIndex (L := fun i ↦ (B i).rows l) (fun _ _ e ↦ (c.2 e).1) k
  exact ⟨i,fun z e ↦ ⟨fun m ↦ p m (mem_union_left _ (mem_image_of_mem _ e)),
    fun m ↦ p m (mem_union_right _ (mem_image_of_mem _ e))⟩⟩

theorem widenJourney {E : Set I} (h : Journey f γ E A x y g) (e : A ⊆ B) :
    Journey f γ E B x y g := by
  induction h with
  | here h => exact .here _ (e h)
  | move _ a b c ih => exact .move ih a b (e c)

theorem offers (k : Extract F (strip r w τ υ) M f γ (test F χ g) m)
    (s : Spare M O l) (h : O.Proper l τ υ) (hl : 0 < l) :
    Offered F O f γ χ g l τ υ m := by
  have sub : O.region l ⊆ strip r w τ υ := by
    simp only [Box.region,Box.rows,strip,Set.ofPred_subset_ofPred,Set.mem_Icc]
    unfold Box.Proper at h
    intro a
    omega
  intro X b
  obtain ⟨x,y,e,z,u,v,a,d,n⟩ := k _ sub (fun z e m ↦ (s z e).1 m.1) X b ∅ (by simp)
  have fwd (x) (p : Touch F (strip r w τ υ) M X ∅ x) :
      Contact F O X l τ υ x := by
    obtain ⟨i,j,y,k,g,a,d,t,q⟩ := p
    exact ⟨_,_,_,k,g,a,d,(s _ t).1,(s _ t).2,q⟩
  refine ⟨x,y,e,fwd x u,fwd y v,?_,widenJourney n
    (Set.compl_subset_compl.mpr (Set.union_subset_union_right _
      (O.padded (by have := h.1; omega) hl)))⟩
  intro eq
  apply d
  change phase χ z = _ at a
  change phase χ (z+e) = _
  rw [map_add,eq,a]
  abel

theorem offersAll [Fintype V] [Fintype G] {g : ℕ} (eq : g = Fintype.card G) (hg : 2 ≤ g)
    (fam : Family f γ Ω (budget g m)) (h : F.nailProperty Ω τ υ (budget g m))
    {B : Fin n → Box r w} (c : Separated B l τ υ)
    (k : 4*rules g*pieces g m < n) (hl : 0 < l) :
    ∃ i, ∀ χ : AddChar G ℂ, χ ≠ 1 → ∀ a, Offered F (B i) f γ χ a l τ υ m := by
  obtain ⟨M,b,p⟩ := testMarks eq hg fam h
  obtain ⟨i,a⟩ := spareBox (M := M) c (by
    rw [mul_assoc] at b k
    omega)
  exact ⟨i,fun χ d z ↦ offers (p χ d z) a (c.1 i) hl⟩

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
