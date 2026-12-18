import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.LPData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Circuits

/-- Claim E.B. A false bit carries a Farkas certificate. A true bit carries a
feasible point, a vertex for full column rank. With no rows the second false bit
represents the implicit zero vector. -/
def FeasibilityReply {p n : ℕ} (A : Mat ℤ p n) (b : Vec ℚ p) (out : Value) :=
  (∃ y : Fractions p, out = .pair (.bit false) (.fractions y) ∧ Farkas A b y.val) ∨
  ∃ x : Fractions n,
    out = .pair (.bit true) (if p = 0 then .bit false else .fractions x) ∧
    (p = 0 → x.val = 0) ∧ overQ A *ᵥ x.val ≤ b ∧
    ((overQ A).rank = n → Vertex A b x.val)

/-- Lemma E.1. As in Lemma 2.1 the first two bits indicate feasibility and boundedness.
Read both before the payload, which is unused, a maximizer or a point and improving ray. -/
def ArbitraryColumnReply {p n : ℕ} (A : Mat ℤ p n) (b : Vec ℚ p) (c : Vec ℚ n)
    (out : Value) :=
  let F := fun x ↦ overQ A *ᵥ x ≤ b
  (out = .pair (.pair (.bit false) (.bit false)) (.bit false) ∧ ¬∃ x, F x) ∨
  ∃ x : Fractions n, F x.val ∧
    ((out = .pair (.pair (.bit true) (.bit true)) (.fractions x) ∧
        ∀ y, F y → c ⬝ᵥ y ≤ c ⬝ᵥ x.val) ∨
    ∃ v : Fractions n,
      out = .pair (.pair (.bit true) (.bit false)) (.pair (.fractions x) (.fractions v)) ∧
      overQ A *ᵥ v.val ≤ 0 ∧ 0 < c ⬝ᵥ v.val)

namespace Certificates
open LP

variable {p n : ℕ} {A : Mat ℤ p n} {b : Vec ℚ p} {c : Vec ℚ n} {z : Value}

def oneCol : Value → Value
  | .pair (.pair (.bit a) (.bit t)) (.pair x y) =>
    .pair (.pair (.bit a) (.bit t)) (if a then if t then x else .pair x y else .bit false)
  | _ => .bit false

def feas : Value → Value
  | .pair (.pair (.bit a) (.bit t)) (.pair x y) =>
    if a then .pair (.bit true) x else .pair (.bit false) (.pair x y)
  | _ => .bit false

theorem shape (h : LPReply A b c z) :
    ∃ (a t : Bool) (x y : Value), z = .pair (.pair (.bit a) (.bit t)) (.pair x y) := by
  rcases h with ⟨v,rfl,_⟩|⟨v,w,rfl,_⟩|⟨v,w,rfl,_⟩
  · exact ⟨_,_,_,_,rfl⟩
  · exact ⟨_,_,_,_,rfl⟩
  exact ⟨_,_,_,_,rfl⟩

theorem noPoint {y : Vec ℚ p} (h : Farkas A b y) : ¬∃ x, overQ A *ᵥ x ≤ b := by
  rintro ⟨x,hx⟩
  exact farkas (A := A) h.1 h.2.1 h.2.2 (real_feasible hx)

theorem oneCorrect (h : LPReply A b c z) : ArbitraryColumnReply A b c (oneCol z) := by
  rcases h with ⟨v,rfl,hv⟩|⟨v,w,rfl,hv,hw,hc⟩|⟨v,w,rfl,hv,hw,he,hc,_⟩
  · exact .inl ⟨rfl,noPoint hv⟩
  · exact .inr ⟨v,hv,.inr ⟨w,rfl,hw,hc⟩⟩
  refine .inr ⟨v,hv,.inl ⟨rfl,fun y hy ↦ ?_⟩⟩
  rw [hc,← he,mulVec_transpose,← dotProduct_mulVec,dotProduct_comm b]
  exact dotProduct_le_dotProduct_of_nonneg_left hy hw

theorem feasCorrect (hp : 0 < p) (h : LPReply A b 0 z) : FeasibilityReply A b (feas z) := by
  rcases h with ⟨v,rfl,hv⟩|⟨v,w,rfl,_,_,hc⟩|⟨v,w,rfl,hv,_,_,_,he⟩
  · exact .inl ⟨v,rfl,hv⟩
  · simp at hc
  exact .inr ⟨v,by rw [ite_eq_right hp.ne'];rfl,fun e ↦ (hp.ne' e).elim,hv,he⟩

theorem programs {Ω : Type} {E : Env Ω} {Z : Ω → Value}
    (hz : SP E Z)
    (s : ∀ u, ∃ (a t : Bool) (x y : Value), Z u = .pair (.pair (.bit a) (.bit t)) (.pair x y)) :
    SP E (fun u ↦ oneCol (Z u)) ∧ SP E (fun u ↦ feas (Z u)) := by
  choose a t x y e using s
  rw [funext e] at hz ⊢
  have flag := hz.fst.fst.holds
  have tag := hz.fst.snd.holds
  exact ⟨hz.fst.both (flag.ite (tag.ite hz.snd.fst hz.snd) (Run.no E)),
    flag.ite ((Run.yes E).both hz.snd.fst) ((Run.no E).both hz.snd)⟩

theorem arbitrary :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p (n+1))
      (b : Fractions p) (c : Fractions (n+1)),
      Runs q d e (p+n+1+B) (lpInput A b c B) (ArbitraryColumnReply A b.val c.val) := by
  obtain ⟨solve,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  let T := {I : Input // 0 < I.n}
  let E := Input.env.on (fun I ↦ 0 < I.n)
  have main := (Input.program prog).pull (Input.env.on_lift (fun I ↦ 0 < I.n))
  have post (u : T) := correct ok u.val.A u.val.b u.val.c
  have code := (programs main fun u ↦ shape (post u)).1
  have arg : Act E (fun I ↦ I.val.src) := Act.arg E rfl
  have run := Act.begin (E := E) (fun _ ↦ rfl) arg arg.snd.snd.snd (fun I ↦ I.property) code
  obtain ⟨q,d,e,proof⟩ := Act.finish (N := fun u : T ↦ u.val.size) (src := fun u ↦ u.val.src)
    (h := Input.words.pull (fun u : T ↦ u.val))
    (accept := fun u ↦ ArbitraryColumnReply u.val.A u.val.b.val u.val.c.val)
    run (fun u ↦ oneCorrect (post u))
  exact ⟨q,d,e,fun p n B A b c ↦ proof ⟨⟨p,n+1,B,A,b,c⟩,Nat.succ_pos _⟩⟩

end Certificates

end GroupOptimization.GroupConstrainedIP
