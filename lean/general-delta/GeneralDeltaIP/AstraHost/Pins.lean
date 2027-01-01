import GeneralDeltaIP.AstraHost.Leg

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Choosing the orientation containing the prescribed terminals -/

variable {m : ℕ} {B : Board m}

namespace Leg

variable (L : Leg B)

abbrev X := L.U * B.W

theorem xi : Function.Injective L.X.col := by
  intro i j h
  rw [X,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col] at h
  exact B.w_inj (qinj L.injective h)

theorem zero : L.X.col 0 = 0 := by rw [X,col_mul_eq_mulVec_col,B.root,mulVec_zero]

theorem nz (i : Fin m) : L.X.col i.succ ≠ 0 :=
  fun e ↦ i.succ_ne_zero (L.xi (e.trans L.zero.symm))

theorem difference (i j) : Arrow (L.X.col i - L.X.col j) := by
  by_cases h : i = j
  · exact .inl (by rw [h,sub_self])
  obtain ⟨l,e⟩ := B.anchor _ _ h
  have u := e.map L.U
  rw [mulVec_sub,L.arcs,← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col] at u
  exact Arrow.dir (.inr ⟨_,_,rfl⟩) u

theorem directed (i) : Arrow (L.X.col i) := by simpa [L.zero] using L.difference i 0

def normal : Prop := ∃ v, ∀ i : Fin m, L.X v i.succ = -1

theorem side : L.normal ∨ L.rev.normal := by
  choose a b ne arrow using fun i ↦ (L.directed _).oriented (L.nz i)
  have h (i j) : a i = a j ∨ b i = b j :=
    meet (ne i) (ne j) (by rw [← arrow,← arrow]; exact L.difference ..)
  let k : Fin m := ⟨0,lt_of_lt_of_le (by decide) B.large⟩
  by_cases d : ∀ i, b i = b k
  · left
    refine ⟨b k,fun i ↦ ?_⟩
    change L.X.col i.succ (b k) = _
    rw [arrow,edge_neg (ne i)]
    exact (d i).symm
  obtain ⟨l,hl⟩ := not_forall.mp d
  have same (i) : a i = a k := by
    rcases h i k with e|e
    · exact e
    exact ((h i l).resolve_right (fun g ↦ hl (g.symm.trans e))).trans ((h l k).resolve_right hl)
  right
  refine ⟨a k,fun i ↦ ?_⟩
  change ((-L.U) * B.W).col i.succ (a k) = _
  rw [Matrix.neg_mul]
  change -(L.X.col i.succ (a k)) = _
  rw [arrow,(edge_pos (ne i)).mpr (same i).symm]

def oriented := if L.normal then L else L.rev

theorem spec : L.oriented.normal := by
  rw [oriented]
  split
  · assumption
  exact L.side.resolve_left (by assumption)

def checks (i : Fin (m+1)) (r : Fin (B.d+1)) :=
  if i = 0 then ∀ j : Fin m, L.X r j.succ = -1 else L.X r i = 1

theorem exists_pin (ok : L.normal) (i) : ∃ v, L.checks i v := by
  induction i using Fin.cases with
  | zero => simpa [checks,normal] using ok
  | succ i =>
    obtain ⟨a,b,ne,e⟩ := (L.directed _).oriented (L.nz i)
    refine ⟨a,?_⟩
    rw [checks,ite_eq_right i.succ_ne_zero]
    exact congrFun e a |>.trans ((edge_pos ne).mpr rfl)

def pin (ok : L.normal) (i) := Machine.pick (L.exists_pin ok i)

theorem pinned (ok : L.normal) (i) : L.X.col i = edge (L.pin ok i) (L.pin ok 0) := by
  induction i using Fin.cases with
  | zero => rw [L.zero,edge,sub_self]
  | succ i =>
    have f := Machine.pick_spec (L.exists_pin ok i.succ)
    rw [checks,ite_eq_right i.succ_ne_zero] at f
    have g := Machine.pick_spec (L.exists_pin ok 0)
    rw [checks,ite_eq_left rfl] at g
    obtain ⟨a,b,ne,e⟩ := (L.directed _).oriented (L.nz i)
    have u := (edge_pos ne (c := L.pin ok i.succ)).mp (by rw [← e]; exact f)
    have v := (edge_neg ne (c := L.pin ok 0)).mp (by rw [← e]; exact g i)
    rw [u,v,e]

theorem pin_inj (ok : L.normal) : Function.Injective (L.pin ok) := by
  intro i j e
  apply L.xi
  rw [L.pinned ok,L.pinned ok j,e]

def draw : Network B :=
  ⟨L.oriented.G,L.oriented.U,L.oriented.pin L.spec⟩

end Leg

end GroupOptimization.GeneralDeltaIP.Astra.Host
