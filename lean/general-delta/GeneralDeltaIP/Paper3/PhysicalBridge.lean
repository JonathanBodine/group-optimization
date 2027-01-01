import GeneralDeltaIP.Paper3.PhysicalPoints

/-! # Finding a representative crossing edge and reading its adjusted gain -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Bridge

variable {n d v : ℕ} {a b : Fin d → Fin v} {R : Vertex n → Set (Fin v)}

def joins (a b : Fin d → Fin v) (R : Vertex n → Set (Fin v))
    (i j : Vertex n) (e : Fin d) : Prop :=
  a e ∈ R i ∧ b e ∈ R j ∨ a e ∈ R j ∧ b e ∈ R i

theorem hit (G : Model a b Set.univ left right R) (e : Edge n) :
    ∃ f, joins a b R (left e) (right e) f := by
  obtain ⟨x,hx,y,hy,f,_,h⟩ := G.crosses e
  refine ⟨f,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨hx,hy⟩
  exact Or.inr ⟨hy,hx⟩

def transfer (G : Model a b Set.univ left right R) (w : Bits (Fin d))
    (p : Bits (Fin v)) (e : Edge n) :=
  let f := pick (hit G e)
  w f + (p (a f) + p (b f))

theorem flipped {m : ℕ} {R : Vertex (2*m) → Set (Fin v)}
    (t : Tile m) (e : Fin d) :
    joins a b R (point (Diamond.corner t)) (point (middle t)) e ↔
    joins a b R (left (labels t)) (right (labels t)) e := by
  rcases link_spec t with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  rw [l,r]
  exact or_comm

end Bridge

open OddPivot Bridge

theorem sumCode {Ω : Type} {E : Env Ω} {x y : Ω → ZMod 2}
    (X : SP E fun i ↦ .bit (decide (x i ≠ 0)))
    (Y : SP E fun i ↦ .bit (decide (y i ≠ 0))) :
    SP E fun i ↦ .bit (decide (x i + y i ≠ 0)) :=
  ((X.conj Y.neg).disj (X.neg.conj Y)).iff fun i ↦
    (by decide : ∀ a b : ZMod 2,
      (a ≠ 0 ∧ ¬ b ≠ 0 ∨ ¬ a ≠ 0 ∧ b ≠ 0) ↔ a + b ≠ 0) _ _

variable {Ω : Type} {E : Env Ω} {v d n : Ω → ℕ}
    {a b : ∀ i, Fin (d i) → Fin (v i)}
    {R : ∀ i, Vertex (n i) → Set (Fin (v i))} {z : ∀ i, Bits (Fin (d i))}
    {p : ∀ i, Bits (Fin (v i))}

theorem joinsCode {x y : ∀ i, Fin (n i+1)} {s t : ∀ i, Fin (n i+1)}
    {e : ∀ i, Fin (d i)}
    (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i)) (j : SP E fun i ↦ .idx (e i).val)
    (X : SP E fun i ↦ .idx (x i).val) (Y : SP E fun i ↦ .idx (y i).val)
    (S : SP E fun i ↦ .idx (s i).val) (T : SP E fun i ↦ .idx (t i).val) :
    SP E fun i ↦ .bit (decide (joins (a i) (b i) (R i) (x i,y i) (s i,t i) (e i))) := by
  have u := A.get (i := e) j
  have w := B.get (i := e) j
  exact (((memberCode r u X Y).conj (memberCode r w S T)).disj
    ((memberCode r u S T).conj (memberCode r w X Y))).iff fun _ ↦ Iff.rfl

theorem gainCode {e : ∀ i, Fin (d i)}
    (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i))
    (W : SP E fun i ↦ BinaryCode.vector (z i)) (P : SP E fun i ↦ BinaryCode.vector (p i))
    (j : SP E fun i ↦ .idx (e i).val) :
    SP E fun i ↦ .bit (decide (z i (e i) + (p i (a i (e i)) + p i (b i (e i))) ≠ 0)) :=
  sumCode (W.get (i := e) j)
    (sumCode (P.get (i := fun i ↦ a i (e i)) (A.get (i := e) j))
      (P.get (i := fun i ↦ b i (e i)) (B.get (i := e) j)))

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
