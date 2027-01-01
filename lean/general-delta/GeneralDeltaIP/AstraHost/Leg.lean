import GeneralDeltaIP.AstraHost.Arrows
import GroupOptimization.TU.NetworkMatrices

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The incidence transformation determined by path coordinates -/

variable {m d n v : ℕ} {B : Board m}

theorem qinj {A : Mat ℤ v d} (h : Function.Injective (overQ A).mulVec) :
    Function.Injective A.mulVec := by
  intro x y e
  have c (u : Fin d → ℤ) : overQ A *ᵥ (fun i ↦ (u i : ℚ)) = fun i ↦ ((A *ᵥ u) i : ℚ) :=
    by ext i; simp [overQ,mulVec,dotProduct]
  have f := h (show overQ A *ᵥ (fun i ↦ (x i : ℚ)) = overQ A *ᵥ (fun i ↦ (y i : ℚ)) by
    rw [c,c,e])
  exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun f i)

theorem Dir.before {A : Mat ℤ v d} (h : Function.Injective A.mulVec) {x y}
    (g : Dir (A *ᵥ x) (A *ᵥ y)) : Dir x y := by
  rcases g with e|e
  · exact .inl (h e)
  exact .inr (h (by rw [e,mulVec_neg]))

def reverse (G : Digraph v n) : Digraph v n := ⟨G.head,G.tail⟩

theorem reverse_connected {G : Digraph v n} (h : G.Connected) : (reverse G).Connected := by
  intro i j
  induction h i j with
  | rel a b g =>
    obtain ⟨l,_,rfl,rfl⟩ := g
    exact .symm _ _ (.rel _ _ ⟨l,Set.mem_univ _,rfl,rfl⟩)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem inc_col (G : Digraph v n) (j) : G.incidence.col j = edge (G.head j) (G.tail j) := by
  ext i
  simp [edge,Digraph.incidence,Pi.single_apply,eq_comm]

structure Leg (B : Board m) where
  G : Digraph (B.d+1) B.n
  U : Mat ℤ (B.d+1) B.d
  connected : G.Connected
  injective : Function.Injective (overQ U).mulVec
  arcs : ∀ i, U *ᵥ B.H.col i = edge (G.tail i) (G.head i)

namespace Leg

def of_path {T : Digraph (B.d+1) B.d} {P : Digraph (B.d+1) B.n} (tree : T.Tree)
    (eq : pathMatrix T P = B.H) : Leg B := by
  have e : T.incidence * B.H = P.incidence := by
    rw [← eq]
    exact incidence_mul_path ⟨tree.1,fun _ ↦ tree.2 _ _⟩
  have conn : P.Connected := by
    obtain ⟨I,hI⟩ := B.units
    have c : P.incidence.submatrix id I = T.incidence := by
      rw [← e,Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hI,submatrix_id_id,Matrix.mul_one]
    intro i j
    induction tree.2 i j with
    | rel a b h =>
      obtain ⟨l,_,rfl,rfl⟩ := h
      have ne : T.head l ≠ T.tail l := fun r ↦ tree.1 l (r ▸ .refl _)
      have g : T.incidence.col l = P.incidence.col (I l) :=
        funext fun r ↦ (congrFun (congrFun c r) l).symm
      rw [inc_col,inc_col] at g
      have t := edge_eq ne g
      exact .rel _ _ ⟨I l,Set.mem_univ _,t.2.symm,t.1.symm⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  refine ⟨reverse P,T.incidence,reverse_connected conn,?_,fun i ↦ ?_⟩
  · apply Function.LeftInverse.injective (g := (overQ (cutMatrix T)).mulVec)
    intro x
    rw [mulVec_mulVec,← mapZ,cut_mul_forest tree.1]
    simp [overQ]
  rw [← col_mul_eq_mulVec_col,e,inc_col]
  rfl

variable (L : Leg B)

def rev : Leg B where
  G := reverse L.G
  U := -L.U
  connected := reverse_connected L.connected
  injective := by
    have h : overQ (-L.U) = -overQ L.U := by ext; simp [overQ]
    intro x y
    rw [h,neg_mulVec,neg_mulVec,neg_inj]
    exact L.injective.eq_iff.mp
  arcs i := by rw [neg_mulVec,L.arcs,flip]; rfl

theorem nonzero (x) (h : x ≠ 0) : L.U *ᵥ x ≠ 0 :=
  fun e ↦ h (qinj L.injective (e.trans (mulVec_zero _).symm))

theorem loopless (i) : L.G.tail i ≠ L.G.head i := by
  intro h
  exact L.nonzero _ (B.nz i) (by rw [L.arcs,h,edge,sub_self])

theorem simple : Function.Injective (ends L.G) := by
  intro i j e
  apply B.distinct
  apply Dir.before (qinj L.injective)
  rw [L.arcs,L.arcs]
  have u := L.loopless i
  have v := L.loopless j
  have h : L.G.tail i = L.G.tail j ∨ L.G.tail i = L.G.head j :=
    Finset.mem_insert.mp (show L.G.tail i ∈ ends L.G j by rw [← e];simp [ends]) |>.imp_right
      Finset.mem_singleton.mp
  have g : L.G.head i = L.G.tail j ∨ L.G.head i = L.G.head j :=
    Finset.mem_insert.mp (show L.G.head i ∈ ends L.G j by rw [← e];simp [ends]) |>.imp_right
      Finset.mem_singleton.mp
  rcases h with a|a <;> rcases g with b|b
  · exact (u (a.trans b.symm)).elim
  · exact .inl (by rw [a,b])
  · exact .inr (by rw [a,b,flip])
  exact (u (a.trans b.symm)).elim

end Leg

end GroupOptimization.GeneralDeltaIP.Astra.Host
