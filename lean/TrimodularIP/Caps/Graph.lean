import TrimodularIP.Caps.Stars
import TrimodularIP.Caps.Private
import TrimodularIP.Caps.Bound

/-! # Graphs of free pair witnesses on an extra lift -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {α : Type} {o : τ} {v : α → τ} {p : α → ι} {i j k l : ι}
  {a b e f : α} {r s : κ} {G : α → α → Prop}


structure PairRow (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (i j : ι) (r : κ) : Prop where
  free : Free D I (centered F r)
  left : Through D F I r i
  right : Through D F I r j

theorem PairRow.flip (h : PairRow D F I i j r) : PairRow D F I j i r :=
  ⟨h.free,h.right,h.left⟩

theorem pairRow [Fintype κ] {h : LocalData D F γ I} (hh : Hit h {i,j}) :
    ∃ r, PairRow D F I i j r := by
  obtain ⟨r,hf,hr⟩ := hit_single h hh
  exact ⟨r,hf,hr _ (by simp),hr _ (by simp)⟩

def graph (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (p : α → ι) (x : Fin n → ℝ) (a b : α) :=
  ∃ r, PairRow D F I (p a) (p b) r ∧ centered F r x = 2/3

theorem graph_symm (h : graph D F I p x a b) : graph D F I p x b a := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,hr.flip,he⟩

structure ExactTrace (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (p : α → ι) (u : τ → Fin n → ℝ) (v : α → τ) (o : τ) : Prop where
  extra : ∃ i, u o ∈ Lifts D I i
  pairs : ∀ a b, a ≠ b → ∃ r, PairRow D F I (p a) (p b) r
  trace : ∀ a b, a ≠ b → ∀ r, PairRow D F I (p a) (p b) r →
    ∀ e, centered F r (u (v e)) = if e = a ∨ e = b then 2/3 else -(1/3)

def omitPair (G : α → α → Prop) (a b e f : α) :=
  G e f ∧ ¬ (e = a ∧ f = b ∨ e = b ∧ f = a)

theorem ExactTrace.choose (E : ExactTrace D F I p u v o) (h : LocalData D F γ I)
    (hs : ∀ {i j}, G i j → G j i)
    (hw : ∀ i j, i ≠ j → G i j → graph D F I p (u o) i j)
    (hn : ∀ i j, i ≠ j → ¬ G i j → ∃ r, PairRow D F I (p i) (p j) r ∧
       centered F r (u o) ≠ 2/3) :
    PairTrace F u v o G := by
  refine ⟨hs,fun i j hij ↦ ?_⟩
  by_cases he : G i j
  · obtain ⟨r,hr,hr'⟩ := hw i j hij he
    exact ⟨r,E.trace _ _ hij _ hr,by rw [ite_eq_left he,hr']⟩
  obtain ⟨r,hr,hr'⟩ := hn _ _ hij he
  obtain ⟨l,hx⟩ := E.extra
  refine ⟨r,E.trace _ _ hij _ hr,?_⟩
  rw [ite_eq_right he]
  obtain ⟨q,hq,hq'⟩ := hx
  rw [← hq'] at hr' ⊢
  rw [(centered_lift h hq r).resolve_left hr'];norm_num

theorem ExactTrace.full (E : ExactTrace D F I p u v o) (h : LocalData D F γ I) :
    PairTrace F u v o (graph D F I p (u o)) := by
  apply E.choose h graph_symm (fun _ _ _ ↦ id)
  intro i j hij hn
  obtain ⟨r,hr⟩ := E.pairs _ _ hij
  exact ⟨r,hr,fun e ↦ hn ⟨_,hr,e⟩⟩

theorem ExactTrace.omit (E : ExactTrace D F I p u v o) (h : LocalData D F γ I)
    (hr : PairRow D F I (p a) (p b) r) (hm : centered F r (u o) ≠ 2/3) :
    PairTrace F u v o (omitPair (graph D F I p (u o)) a b) := by
  refine E.choose h (fun e ↦ ⟨graph_symm e.1,by have := e.2;tauto⟩) (fun _ _ _ e ↦ e.1) ?_
  intro i j hij hn
  by_cases he : graph D F I p (u o) i j
  · have hh := Classical.byContradiction (fun he' ↦ hn ⟨he,he'⟩)
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨r,hr,hm⟩
    exact ⟨r,hr.flip,hm⟩
  obtain ⟨s,hs⟩ := E.pairs _ _ hij
  exact ⟨s,hs,fun e ↦ he ⟨_,hs,e⟩⟩

end GroupOptimization.TrimodularIP.Caps
