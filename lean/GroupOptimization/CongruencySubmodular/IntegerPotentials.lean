import GroupOptimization.Minimization.Seed.PotentialUniform

/-!
# Proposition 5.3. Minimization over integer potentials
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Finset GroupSFM GroupSFM.Machine

namespace Potentials

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- Proposition 5.3. The algorithm distinguishes three cases, returning a minimizer
in the finite case. -/
inductive Status (n : ℕ) where
  | infeasible
  | unbounded
  | optimal (φ : Fin n → ℤ)

/-- Proposition 5.3. A Boolean reports infeasibility or unboundedness. A vector
gives the exact signed binary height at each vertex, even when all oracle values vanish. -/
def output : Status n → Value
  | .infeasible => .bit false
  | .unbounded => .bit true
  | .optimal φ => .vec n fun v ↦ .signedBinary (φ v)

/-- Proposition 5.3. Unboundedness means that every rational threshold can be beaten.
The span bound is existential. Pairwise differences express max ψ − min ψ ≤ m − 1. -/
def Correct (E : List (Fin n × Fin n)) (o : Fin n) (labels : Fin n → G) (r : G)
    (f : Finset (Fin n) → ℚ) : Status n → Prop
  | .infeasible => ∀ φ, ¬ Feasible E o labels r φ
  | .unbounded => ∀ q : ℚ, ∃ φ, Feasible E o labels r φ ∧ extension f φ < q
  | .optimal φ =>
    Feasible E o labels r φ ∧
    (∀ ψ, Feasible E o labels r ψ → extension f φ ≤ extension f ψ) ∧
    ∃ ψ, Feasible E o labels r ψ ∧ extension f ψ = extension f φ ∧
      ∀ u v, ψ u - ψ v ≤ (↑(Fintype.card G - 1) : ℤ)

/-- Proposition 5.3. Explicit inputs are the fixed addition table, labels, target,
anchor and arcs. The algorithm accesses f only through its oracle. -/
def input (e : Fin (Fintype.card G) ≃ G) (E : List (Fin n × Fin n)) (o : Fin n)
    (labels : Fin n → G) (r : G) : Value :=
  .pair (.pair (.fixedTable e) (.pair (.labels e labels) (.groupIndex e r)))
    (.pair (.idx o.val) (.ofList .endpoints E))

def report : GroupSFM.Height.Status n → Status n
  | .infeasible => .infeasible
  | .unbounded _ _ => .unbounded
  | .optimal z _ => .optimal z

theorem encoded (s : GroupSFM.Height.Status n) : Seed.Pot.output s = output (report s) := by
  cases s <;> rfl

theorem transfer {E : List (Fin n × Fin n)} {o : Fin n} {labels : Fin n → G} {r : G}
    {f : Finset (Fin n) → ℚ} {s : GroupSFM.Height.Status n}
    (h : GroupSFM.Height.Correct E o f labels r s) : Correct E o labels r f (report s) := by
  have he (z) : Feasible E o labels r z ↔ GroupSFM.Height.Feasible E o labels r z :=
    ⟨fun a ↦ ⟨a.2.1,a.1,a.2.2⟩, fun a ↦ ⟨a.anchor,a.respects,a.label⟩⟩
  cases s with
  | infeasible => exact fun z hz ↦ h z ((he z).mp hz)
  | unbounded z d =>
    intro q
    obtain ⟨w,hw,hq⟩ := h.2.2.2 q
    exact ⟨w,(he w).mpr hw,hq⟩
  | optimal z v =>
    have hz := (he z).mpr h.1
    exact ⟨hz,fun w hw ↦ h.2.2.2 w ((he w).mp hw),z,hz,rfl,h.2.1⟩

theorem cost_le (m n a B d : ℕ) :
    (n+a+(m-1)*n+2+B)^d ≤ (2+n+a+B)^((m+1)*d) := by
  rw [pow_mul,pow_succ]
  refine Nat.pow_le_pow_left ?_ _
  have h : m ≤ (2+n+a+B)^m :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h' : m-1+1 ≤ (2+n+a+B)^m := by
    have := Nat.one_le_pow m (2+n+a+B) (by omega)
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right (2+n+a+B) h')
  rw [Nat.add_mul,one_mul]
  have := Nat.mul_le_mul_left (m-1) (show n ≤ 2+n+a+B by omega)
  omega

end Potentials

/-- Proposition 5.3 (Minimization over integer potentials). For fixed G one can
minimize the extension over anchored feasible potentials in deterministic strongly
polynomial time, detecting infeasibility and unboundedness. A finite optimum admits
a minimizer of span at most |G| − 1. -/
theorem integerPotentials :
  ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (e : Fin (Fintype.card G) ≃ G),
    ∃ (p : Code) (c b : ℕ), ∀ (n : ℕ) (E : List (Fin n × Fin n)) (hE : E.Nodup)
      (o : Fin n) (f : Finset (Fin n) → ℚ),
      let D := Potentials.domain E hE
      SubmodularOn D.family f → f ∅ = 0 → ∀ (labels : Fin n → G) (r : G),
        ∃ (t : Cost) (a : Potentials.Status n),
          Exec (D.oracle f) p (Potentials.input e E o labels r) t (Potentials.output a) ∧
          Potentials.Correct E o labels r f a ∧
          -- Count the vertices and implication arcs, with a shift of two for the polynomial.
          let s := 2 + n + E.length
          -- There are no input registers, so t.seen gives the largest external width.
          t.time ≤ s ^ c ∧ t.bits ≤ (s + t.seen) ^ b := by
  intro G _ _ e
  let m := Fintype.card G
  obtain ⟨p,c,b,run⟩ := Seed.Pot.uniform m
  refine ⟨p,(m+1)*(c*m),(m+1)*(b*m),?_⟩
  intro n E hE o f D hf h0 labels r
  have fam : (GroupSFM.Height.domain E).family = D.family := by
    ext X
    simp [GroupSFM.Height.domain,Presentation.Closed,D,Potentials.domain,Description.family]
  let L : IndexedLabels.{0} n := ⟨m,G,inferInstance,e,labels,r⟩
  let I : GroupSFM.Height.Instance.{0} :=
    ⟨n,o,E,L,f,by rw [fam]; exact hf,h0⟩
  have hk : Seed.Pot.k I ≤ m := by
    rw [Seed.Pot.k,IndexedLabels.order]
    exact Nat.sub_le m 1
  obtain ⟨t,he,ht,hb⟩ := run I hk
  have ho : I.oracle = D.oracle f := by
    change Oracle.mk n (fun X ↦ X ∈ (GroupSFM.Height.domain E).family) f = _
    rw [fam]
    rfl
  rw [ho,Potentials.encoded] at he
  refine ⟨t,Potentials.report (Seed.Pot.result I),he,?_,?_,?_⟩
  · have ans := Seed.Pot.correct I hE
    have same : I.L.instFintype = (inferInstance : Fintype G) := Subsingleton.elim ..
    rw [same] at ans
    exact Potentials.transfer ans
  · refine ht.trans ?_
    have cost := Potentials.cost_le m n E.length 0 (c*m)
    simp only [Nat.add_zero] at cost
    exact cost
  · exact hb.trans (Potentials.cost_le m n E.length t.seen (b*m))

end GroupOptimization.CongruencySubmodular
