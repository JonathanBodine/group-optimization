import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}

variable {Ω : Type*} {E : Env Ω} {N P R S : Ω → ℕ} {M : ∀ u, Mat ℚ (P u) (N u)}
    {A : ∀ u, Mat ℤ (P u) (N u)} {B : ∀ u, Mat ℤ (R u) (N u)}
    {K : ∀ u, Fin (S u) → Fin (N u)}

theorem equationProgram {X Y : ∀ u, Mat ℤ (S u) (N u)}
    (hn : SP E (fun u ↦ .idx (N u))) (hk : SP E (fun u ↦ .indices fun j ↦ (K u j).val))
    (hx : SP E (fun u ↦ .mat (overQ (X u)))) (hy : SP E (fun u ↦ .mat (overQ (Y u)))) :
    SP E (fun u ↦ .mat (equations (K u) (X u) (Y u))) := by
  refine (hx.len.mul hn).vec fun F l hl ↦ ?_
  have row := (hn.pull l).unpackRow (hx.len.pull l) hl
  have col := (hn.pull l).unpackVertex (hx.len.pull l) hl
  have pivot := (hk.pull l).indexAt row
  have a := ((hy.pull l).line row).entry col
  have b := ((hx.pull l).line row).entry col
  refine (hn.pull l).vector fun G r hi ↦ ?_
  have u := (hi.eqFin (pivot.pull r)).iteQ (a.pull r) (Run.zeroQ G)
  have v := (hi.eqFin (col.pull r)).iteQ (b.pull r) (Run.zeroQ G)
  exact (u.subQ v).congr fun i ↦ by simp only [equations,Matrix.of_apply,Pi.sub_apply,
    Pi.single_apply,overQ,Matrix.map_apply,Int.coe_castRingHom]

structure Task where
  n : ℕ
  p : ℕ
  r : ℕ
  A : Mat ℤ p n
  B : Mat ℤ r n
  a : TotallyUnimodular A
  b : TotallyUnimodular B
  same : Agrees A B

namespace Task
variable (I : Task)

def size := I.p + I.r + I.n

def src := Value.pair (.idx I.n) (.pair (.integerMatrix I.A) (.integerMatrix I.B))

theorem left : Basis I.A (indices I.A) := indices_basis I.A

theorem right : Basis I.B (indices I.A) := transfer I.a I.b I.same I.left

theorem active : Active (equations (indices I.A) I.left.table I.right.table) :=
  compatible I.a I.b I.same I.left I.right rfl (rank_eq I.a I.b I.same).symm

def neg := negative I.active

def output : Value := .vec I.n fun i ↦ .bit (I.neg i)

theorem words : Time size (fun I ↦ I.src.words) := by
  have hp : Time size p := Small.base.mono fun I ↦ by unfold size; omega
  have hr : Time size r := Small.base.mono fun I ↦ by unfold size; omega
  have hn : Time size n := Small.base.mono fun I ↦ by unfold size; omega
  have vec := (hn.add hn).add (.const 1)
  have mat := fun {m : Task → ℕ} (h : Time size m) ↦ ((h.mul vec).add h).add (.const 1)
  refine (((hn.add (.const 1)).add (((mat hp).add (mat hr)).add (.const 1))).add (.const 1)).mono
    fun I ↦ ?_
  have ma : (Value.integerMatrix I.A).words = _ := Value.mat_words (overQ I.A)
  have mb : (Value.integerMatrix I.B).words = _ := Value.mat_words (overQ I.B)
  rw [src,Value.words,Value.words,Value.words,ma,mb]

def env : Env Task :=
  ⟨fun _ ↦ silent,size,src,fun I B ↦ I.src.width ≤ B,words,Small.budget fun _ _ h ↦ h⟩

theorem program : SP env output := by
  have arg : SP env src := Run.arg env
  have m : SP env (fun I ↦ .mat (overQ I.A)) := arg.snd.fst
  have t := m.transposed arg.fst
  have k := t.greedyOrder t.len.empty (fun I ↦ rank_transpose (overQ I.A))
  have ha := chartProgram arg.snd.fst arg.fst k a left
  have hb := chartProgram arg.snd.snd arg.fst k b right
  exact readProgram (equationProgram arg.fst k ha hb) arg.fst active

theorem correct :
    let M := I.A * diagonal (sign ∘ I.neg)
    (∀ x, M *ᵥ x = 0 ↔ I.B *ᵥ x = 0) ∧
      ∀ x, Circuits.realMat M *ᵥ x = 0 ↔ Circuits.realMat I.B *ᵥ x = 0 := by
  have hr := (rank_eq I.a I.b I.same).symm
  have ht := works (I.left.tu I.a) (I.right.tu I.b)
    (samePattern I.a I.b I.same I.left I.right rfl hr) I.active
  refine ⟨fun x ↦ ?_,signed_iff (Int.castRingHom ℝ) I.a I.b I.left I.right rfl hr I.neg ht⟩
  simpa only [show ⇑(RingHom.id ℤ) = id from rfl, Matrix.map_id] using!
    signed_iff (RingHom.id ℤ) I.a I.b I.left I.right rfl hr I.neg ht x

end Task
end GroupOptimization.GroupConstrainedIP.Resign
