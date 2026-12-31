import GeneralDeltaChallenges.ReturnPanel
import GeneralDeltaIP.Connections.Results

/-! # Identifying a protected site by its physical cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

theorem Mesh.injective (M : Mesh f h w) : Function.Injective (fun a ↦ (M.root a).1) :=
  fun i j h ↦ M.separate (M.mem i) (by rw [show (M.root i).1 = (M.root j).1 from h]; exact M.mem j)

namespace Panel

theorem atCol_inj (P : Panel h w m n) : Function.Injective P.atCol :=
  fun _ _ eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem atRow_inj (P : Panel h w m n) : Function.Injective P.atRow :=
  fun _ _ eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem index_inj (P : Panel h w m n) : Function.Injective P.index :=
  fun _ _ eq ↦ Prod.ext (P.atRow_inj (congrArg Prod.fst eq)) (P.atCol_inj (congrArg Prod.snd eq))

theorem diff (P : Panel h w m n) : P.upper ≠ P.lower := by
  have := P.tall
  simp [upper,lower,Fin.ext_iff]
  omega

theorem separated (P : Panel h w m n) (M : Mesh f h w) : Separated (P.ports M) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ eq
  have pos (b : Bool) (r : Fin n) : (P.ports M (b,r)).1 =
      (M.root (P.index (if b then P.lower else P.upper,r))).1 := by cases b <;> rfl
  simp only [pos] at eq
  obtain ⟨rows,rfl⟩ := Prod.mk.inj (P.index_inj (M.injective eq))
  cases d <;> cases e <;> simp_all [diff,Ne.symm P.diff]

theorem in_strip (P : Panel h w m n) (M : Mesh f h w) :
    P.zone M ⊆ P.strip M := by
  rintro _ ⟨⟨i,j⟩,_,hv,_⟩
  exact ⟨P.atRow i,j,hv⟩

theorem in_zone (P : Panel h w m n) (M : Mesh f h w) :
    P.room M ⊆ P.zone M := by
  rintro _ ⟨i,j,x,rfl,_,hx⟩
  exact hx.1

theorem root_in (P : Panel h w m n) (M : Mesh f h w) (i : Fin m × Fin n) :
    (M.root (P.index i)).1 ∈ P.zone M :=
  ⟨i,Set.mem_univ _,M.mem _,fun _ ↦ rfl⟩

end Panel

end GroupOptimization.GeneralDeltaIP.Flow
