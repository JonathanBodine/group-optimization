import GeneralDeltaIP.AstraWalks.PathRank
import GeneralDeltaIP.AstraWalks.Stripe
import GeneralDeltaIP.AstraWalks.SideRank

/-! # A small diagonal rank cuts same-side walks -/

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
variable [Fintype I] [Fintype P] {d : Bool}

open private walk_of from GeneralDeltaIP.FlowEquality.Access

theorem reaches_path {U : Type} {D : Digraph U} {S X : Finset U} {z : U}
    (a : Access D S X z) : ∃ x ∈ S, ∃ R : DirPath D, R.start = x ∧ R.finish = z ∧
      ∀ y ∈ R.verts, y ∉ X := by
  obtain ⟨x,m,q⟩ := walk_of a
  exact ⟨x,m,walkAvoiding_simple q⟩

def atOne (f : I → Dart V) (p : P → State V) : I ⊕ P → V
  | .inl i => (f i).tail.1
  | .inr j => (p j).1

theorem side_cut [Fintype V] (h : FewCycles f q)
    (low : (blockAt (responseAt f p γ 1) side d d).rank ≤ 10*c+10) :
    ∃ X : Finset V, X.card ≤ 10*c+10+q ∧ separated f p side d X := by
  let l := fun i : Side side d ↦ (leaf i.val : Node I P)
  let m := fun i : Side side d ↦ (source i.val : Node I P)
  rcases nodeMenger f p (startAt I side d) (univ.image l) (10*c+10+q+1) with u|u
  · have r := pathRank f p γ 1 m l q _ h u
    have eq : (T f p γ 1)⁻¹.submatrix (mate ∘ m) l =
        blockAt (responseAt f p γ 1) side d d := rfl
    rw [eq] at r
    omega
  obtain ⟨Z,n,block⟩ := u
  let X := Z.image (fun x ↦ atOne f p x.1)
  refine ⟨X,card_image_le.trans (by omega),?_⟩
  intro i a b
  have banned {x : Node I P} (t : x ∈ Z) : x ∈ ban f p X := by
    have s : atOne f p x.1 ∈ X := mem_image_of_mem _ t
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases x with ⟨y,z⟩
    cases y with
    | inl => exact .inl (by simpa [atOne] using s)
    | inr => exact (by simpa [atOne,through] using s)
  have reach := Access.shrink b (Y := Z) fun _ t ↦ banned t
  have path := reaches_path reach
  obtain ⟨x,e,R,u,v,o⟩ := path
  obtain ⟨Q,l₁,l₂,sub⟩ := liftSimple R
  obtain ⟨y,t,w⟩ := block Q ⟨x,e,leaf i,mem_image.mpr ⟨⟨i,a⟩,mem_univ _,rfl⟩,
    l₁.trans (congrArg Sum.inl u),l₂.trans (congrArg Sum.inl v)⟩
  exact o y (sub y w) t

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports