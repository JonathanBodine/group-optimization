import GeneralDeltaIP.Paper6.ArityRead

/-! # A linear measurement of one cell reads a single edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Terminal
namespace Input
variable {u : Labels m n → Labels m n} {V : Type} [Fintype V]
  {t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V)}

def Cell (B : Input h m n) (u : Labels m n → Labels m n) (D : Set (Labels m n)) :=
  D = ∅ ∨ (∃ j, D = physical m '' fiber (B.parts u) j) ∨
    (∃ k, D = {anchor n k})

theorem endpoint {E : Type} [Fintype E] [Nonempty E] {v : Bits E}
    (s : Simple v) : ∃ a b, ∀ x, v ⬝ᵥ x = x b - x a := by
  rcases s with rfl|⟨a,b,rfl⟩
  · obtain ⟨a⟩ := ‹Nonempty E›
    exact ⟨a,a,fun _ ↦ by rw [zero_dotProduct,sub_self]⟩
  refine ⟨b,a,fun x ↦ ?_⟩
  rw [pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]
  exact (by decide : ∀ a b : F, a + b = a - b) _ _

omit [Fintype V] in
theorem anchor_simple (k : Link m) (z : Bits (Labels m n)) :
    ({anchor n k} : Set (Labels m n)).indicator z ∘ Sum.inl = 0 ∧
      Simple (boundary t (({anchor n k} : Set (Labels m n)).indicator z)) := by
  have left : ({anchor n k} : Set (Labels m n)).indicator z ∘ Sum.inl = 0 := by
    ext i
    simp [anchor]
  have right : ({anchor n k} : Set (Labels m n)).indicator z ∘ Sum.inr =
      Pi.single k (z (anchor n k)) := by
    ext i
    by_cases h : i = k <;> simp [h,Pi.single_apply,anchor]
  refine ⟨left,?_⟩
  rw [boundary_def,left,map_zero,zero_add,right]
  rcases (by decide : ∀ a : F, a = 0 ∨ a = 1) (z (anchor n k)) with eq|eq
  · left
    simp [eq]
  right
  rw [eq,mulVec_single_one,incidence_bit,finish_root]
  refine ⟨.inl k.val.1,.inl k.val.2,?_⟩
  ext (i|i)
  · change (Pi.single k.val.1 1 - Pi.single k.val.2 1 : Bits (Site m)) i = _
    simp [pair,Pi.single_apply,(by decide : ∀ a b : F, a - b = a + b)]
  simp [terminal,pair]

theorem Drawing.selected (d : Drawing (B := B) u V t) {D : Set (Labels m n)}
    (cell : B.Cell u D) {z} (hz : z ∈ dual (rowSpace B.board)) :
    D.indicator z ∈ B.augmented u ∧ Simple (boundary t (D.indicator z)) := by
  rcases cell with rfl|⟨j,rfl⟩|⟨k,rfl⟩
  · rw [Set.indicator_empty]
    exact ⟨Submodule.zero_mem _,.inl (map_zero _)⟩
  · let J := fiber (B.parts u) j
    have left : (physical m '' J).indicator z ∘ Sum.inl = J.indicator (z ∘ Sum.inl) := by
      ext i
      simp [physical,Set.indicator]
    have right : (physical m '' J).indicator z ∘ Sum.inr = 0 := by
      ext i
      simp [physical]
    have h := d.cells.1 {j} (z ∘ Sum.inl) ((d.cycles z).mp hz).1
    constructor
    · change (physical m '' J).indicator z ∘ Sum.inl ∈ B.pieces u
      rw [left]
      exact h
    rw [boundary_def,left,right,mulVec_zero,map_zero,map_zero,add_zero]
    by_cases eq : t (J.indicator (z ∘ Sum.inl)) = 0
    · exact .inl eq
    obtain ⟨a,b,_,same⟩ := Pins.local_pair d.cells h (Set.support_indicator_subset ..) eq
    exact .inr ⟨a,b,same⟩
  obtain ⟨left,done⟩ := anchor_simple (t := t) k z
  refine ⟨?_,done⟩
  change ({anchor n k} : Set (Labels m n)).indicator z ∘ Sum.inl ∈ B.pieces u
  rw [left]
  exact Submodule.zero_mem _

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
