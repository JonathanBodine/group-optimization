import TrimodularIP.SearchCode.Walk
import TrimodularIP.SearchCode.Projection

/-!
# Lemma 3.1 on explicit projected LPs

Only the projected LP, two machine units and the enclosing procedure's
data are encoded. The target subset and answer predicate are specifications.
A single integer-machine program has to meet the time and width bounds
on every rational point of every nonempty projected LP in the family.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates

/-- A uniform deterministic integer-machine procedure with relational answers. -/
def Procedure {Ω : Type} (x : Ω → Value) (ok : Ω → Value → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i, Runs q d e (size (x i)) (x i) (ok i)

theorem Procedure.iff_binary {Ω : Type} {x : Ω → Value} {ok : Ω → Value → Prop} :
    Procedure x ok ↔ ∃ y, Binary x y ∧ ∀ i, ok i (y i) := by
  constructor
  · rintro ⟨q,d,e,h⟩
    choose t y he hs ht hb hv using h
    exact ⟨y,Binary.of_runs (q := q) (d := d) (e := e)
      (fun i ↦ ⟨_,_,he i,hs i,ht i,hb i,rfl⟩),hv⟩
  rintro ⟨y,h,hy⟩
  exact Act.finish h hy

structure Problem where
  k : ℕ
  P : Shadow k
  data : Value
  S : Set (Point k)
  accept : Value → Prop
  box : ∀ w ∈ P.points, cube w
  sub : S ⊆ P.points

namespace Problem
open Code

variable (I : Problem)

/-- Source for a call on a rational point. -/
def query (u : Query I.k) := Value.pair (.pair (Seed.seed true) I.data) (.rats u)

def source := Value.pair (.pair (Seed.seed true) I.data) I.P.encode

def answers (u : Query I.k) (out : Value) :=
  ∃ r, out = encode r ∧ Valid I.S I.accept u (1/2) r

def result (out : Value) :=
  (∃ a, out = withResult a ∧ I.accept a) ∨ (out = noResult ∧ I.S = ∅)

def run (s : LPSolver) (oracle : Query I.k → Reply I.k Value) : Option Value :=
  if (I.P.test s).tag = 0 then none
  else if I.k = 0 then finish (oracle 0)
  else walk (ask (I.P.project s) oracle) (32 * I.k ^ 4 + 1) 0

theorem zero_mem (hne : I.P.points.Nonempty) (h : I.k = 0) :
    liftQ (0 : Query I.k) ∈ I.P.points := by
  obtain ⟨w,hw⟩ := hne
  have e : w = liftQ (0 : Query I.k) := by ext i; have := i.isLt; omega
  exact e ▸ hw

theorem run_valid {s : LPSolver} (ok : LPCorrect s) {oracle : Query I.k → Reply I.k Value}
    (good : ∀ u, liftQ u ∈ I.P.points → Valid I.S I.accept u (1/2) (oracle u)) :
    I.result (output (I.run s oracle)) := by
  unfold run
  split
  · rename_i h
    exact .inr ⟨rfl,Set.eq_empty_of_forall_notMem fun w hw ↦
      ((I.P.test_iff ok).mpr ⟨w,I.sub hw⟩) h⟩
  rename_i hn
  have hne := (I.P.test_iff ok).mp hn
  split
  · rename_i h0
    have v := good _ (I.zero_mem hne h0)
    cases e : oracle 0 with
    | inl a => rw [e] at v; exact .inl ⟨a,rfl,v⟩
    | inr b =>
      rw [e] at v
      refine .inr ⟨rfl,Set.eq_empty_of_forall_notMem fun w hw ↦ ?_⟩
      have hv := v.2 w hw
      have : IsEmpty (Fin I.k) := ⟨fun i ↦ by have := i.isLt; omega⟩
      norm_num [product] at hv
  rename_i h
  have hp := Nat.pos_of_ne_zero h
  have v := projectedSearch hp I.box I.sub
    (proj := I.P.project s) (fun y _ ↦ I.P.project_valid ok hp hne y) good
  cases e : walk (ask (I.P.project s) oracle) (32 * I.k ^ 4 + 1) 0 with
  | none => rw [e] at v; exact .inr ⟨rfl,v⟩
  | some a => rw [e] at v; exact .inl ⟨a,rfl,v⟩

variable {Ω : Type} {F : Ω → Problem}

/-- The subroutine receives no promise of a grid query. Only rational
membership in the displayed projection is assumed. -/
def TimedOracle (F : Ω → Problem) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i u, liftQ u ∈ (F i).P.points →
    Runs q d e (size ((F i).query u)) ((F i).query u) ((F i).answers u)

abbrev Oracle (F : Ω → Problem) := ∀ i, Query (F i).k → Reply (F i).k Value

def Implements (F : Ω → Problem) (a : Oracle F) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i u, liftQ u ∈ (F i).P.points →
    Runs q d e (size ((F i).query u)) ((F i).query u) (fun out ↦ out = encode (a i u))

theorem select_oracle (h : TimedOracle F) :
    ∃ a : Oracle F, Implements F a ∧
      ∀ i u, liftQ u ∈ (F i).P.points → Valid (F i).S (F i).accept u (1/2) (a i u) := by
  obtain ⟨q,d,e,hq⟩ := h
  have aux (i) (u : Query (F i).k) : ∃ r, liftQ u ∈ (F i).P.points →
      Runs q d e (size ((F i).query u)) ((F i).query u) (fun out ↦ out = encode r) ∧
        Valid (F i).S (F i).accept u (1/2) r := by
    by_cases h : liftQ u ∈ (F i).P.points
    · obtain ⟨t,v,he,hs,ht,hb,r,hr,hv⟩ := hq i u h
      exact ⟨r,fun _ ↦ ⟨⟨t,v,he,hs,ht,hb,hr⟩,hv⟩⟩
    exact ⟨.inr 0,fun h' ↦ (h h').elim⟩
  choose a ha using aux
  exact ⟨a,⟨q,d,e,fun i u h ↦ (ha i u h).1⟩,fun i u h ↦ (ha i u h).2⟩

variable {a : Oracle F}

theorem Implements.pull (h : Implements F a) {Ξ : Type} (π : Ξ → Ω) :
    Implements (fun i ↦ F (π i)) (fun i ↦ a (π i)) := by
  obtain ⟨q,d,e,h⟩ := h
  exact ⟨q,d,e,fun i ↦ h (π i)⟩

theorem Implements.call (h : Implements F a) (u : ∀ i, Query (F i).k)
    (hu : ∀ i, liftQ (u i) ∈ (F i).P.points) :
    Binary (fun i ↦ (F i).query (u i)) (fun i ↦ encode (a i (u i))) := by
  obtain ⟨q,d,e,h⟩ := h
  exact Binary.of_runs fun i ↦ h i (u i) (hu i)

end Problem
end GroupOptimization.TrimodularIP.Margin
