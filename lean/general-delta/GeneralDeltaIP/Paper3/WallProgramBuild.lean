import GeneralDeltaIP.Paper3.WallProgramFrame

/-! # Entry models for both input geometries -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Grid Interior Subdivision

namespace Input

variable {G : Host} {n r h : ℕ}

theorem Chart.injective (P : Chart G r n) : Injective P.list.f := by
  cases P with
  | wall M e => exact M.edges.comp e.injective
  | grid M e => exact M.edges.comp e.injective

theorem Chart.build (P : Chart G r n) {m : ℕ} (fit : m+3 ≤ r) :
    Model (G.a ∘ P.list.f) (G.b ∘ P.list.f) Set.univ left right (P.list.bag (m := m)) := by
  cases P with
  | wall M e =>
    refine installation M e true (coords ∘ Subtype.val) (wall_grid fit) ?_ ?_
    · rintro p _ ⟨j,rfl⟩
      obtain ⟨i,_,h⟩ := horizontal (p := spot fit p false) (q := spot fit p true) rfl rfl
      refine ⟨i,?_⟩
      cases j <;> rcases h with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t]
    intro p x
    change cell true p (coords x.val) ↔ ∃ j, spot fit p j = x
    simp [cell,coords,spot,Bool.exists_bool,Subtype.ext_iff,Prod.ext_iff,Fin.ext_iff]
    omega
  | grid M e =>
    let cut : 0 + m ≤ r := by omega
    have g := enlarge (local_model (identity_model (left : Edge r → Vertex r) right) cut)
    refine installation M e false coords g ?_ ?_
    · intro p x h
      have eq : x = move cut p := h
      subst x
      exact ⟨.inl (⟨p.1.val,by omega⟩,(move cut p).2),Or.inl (by simp [left,move])⟩
    intro p x
    change cell false p (coords x) ↔ x = move cut p
    simp [cell,coords,move,Prod.ext_iff,Fin.ext_iff]

def factor (D B : ℕ) := 18^(2*D+2*B) * 4 + 3

theorem room {D B : ℕ} (fit : factor D B * G.t ≤ r) :
    Search.stage G.t (2*D+2*B)+3 ≤ r := by
  have := G.ht
  rw [factor,Nat.add_mul,Nat.mul_assoc] at fit
  unfold Search.stage
  omega

def initialNode (D B : ℕ) (P : Chart G r n) (fit : factor D B * G.t ≤ r) :
    Node G (2*D+2*B) := ⟨n,P.list.f,P.injective,_,P.build (room fit)⟩

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
