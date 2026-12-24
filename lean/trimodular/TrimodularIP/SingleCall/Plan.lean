import TrimodularIP.Program
import TrimodularChallenges.UnitProgram

/-!
# A single optional short query

A reduction must compute an optional unit-box instance before seeing any
reply. Its continuation must work uniformly for all correct replies.
Both stages use Paper II's charged machine without any external oracle.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

structure Query where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n

def message : Option Query → Value
  | none => noResult
  | some q => withResult (q.X.encoded q.w)

def reply : Option Query → Value → Prop
  | none => fun v ↦ v = noResult
  | some q => q.X.reply q.w

def fits (b : ℕ) : Option Query → Prop
  | none => True
  | some q => q.m ≤ b ∧ q.n ≤ b ∧ (overQ q.X.Q).rank = q.n ∧ RankMinors q.X.Q 3

def width (q : Option Query) := (message q).width

/-- Reuse the input in a larger family of runs, e.g. one per valid answer. -/
structure Access {Ω Δ : Type} (D : Env Δ) (E : Env Ω) (π : Δ → Ω) : Prop where
  dim : D.N = fun j ↦ E.N (π j)
  pre : ∀ j B, D.pre j B → E.pre (π j) B
  src : Act D (fun j ↦ E.src (π j))

/-- The first program produces either a skip marker or one short query.
The program for the second stage has access to the original input and a
single reply. Even its output must be computed by a uniform charged program. -/
def Once {Ω : Type} (E : Env Ω) (b : Ω → ℕ) (P : Ω → Value → Prop) : Prop :=
  ∃ q : Ω → Option Query,
    Act E (fun i ↦ message (q i)) ∧ (∀ i, fits (b i) (q i)) ∧
    Time E.N (fun i ↦ width (q i)) ∧
    ∀ {Δ : Type} (D : Env Δ) (π : Δ → Ω), Access D E π →
      ∀ {v : Δ → Value}, Act D v → (∀ i, reply (q (π i)) (v i)) →
        Computes D (fun i ↦ P (π i))

variable {Ω Δ : Type} {E : Env Ω} {D : Env Δ} {π : Δ → Ω}
  {b : Ω → ℕ} {P Q : Ω → Value → Prop}

theorem Access.act (h : Access D E π) {x : Ω → Value} (hx : Act E x) :
    Act D (fun i ↦ x (π i)) := by
  obtain ⟨_,hs⟩ := h.src
  obtain ⟨q,t,he,ht,hb⟩ := hx
  refine ⟨_,hs.comp (q := q) ⟨t ∘ π,fun i ↦ he (π i),?_,?_⟩⟩
  · rw [h.dim]
    exact ht.pull π
  rw [h.dim]
  exact (hb.pull π).restrict h.pre

end GroupOptimization.TrimodularIP.SingleCall
