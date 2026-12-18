import GroupOptimization.CongruencySubmodular.Offers.Uniform
import GroupOptimization.CongruencySubmodular.Lemmas.IsolationWithTables

/-!
# Theorem 6.2. Minimization with tables
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM Tables GroupSFM.Machine

/-- Fixed-group specialization of Theorem 6.2. The program and both degrees may
depend on the numbering of G and the bound d on the number of chains per table. -/
theorem minimizationWithTablesForFixedGroup (G : Type) [AddCommGroup G] [Fintype G]
    (e : Fin (Fintype.card G) ≃ G) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (p : Code) (c b : ℕ),
      ∀ (n : ℕ) (L : Finset (Finset (Fin n))), RingFamily L →
      ∀ (labels : Fin n → G) (offset r : G) (k : ℕ) (T : Fin k → Table (Fin n) G ℚ d),
        (∀ j, (T j).Valid L) → ∀ f : Finset (Fin n) → ℚ, SubmodularOn L f →
        Uncross L T (-f) → Solves e (depth (Fintype.card G) d) p c b L labels offset r T f := by
  classical
  obtain ⟨p,c,b,ok⟩ := Offers.solves e d (depth (Fintype.card G) d)
  refine ⟨p,c,b,?_⟩
  intro n L hL g a r k T hT f hf hu
  apply ok n L hL g a r k T hT f hf
  intro feasible
  obtain ⟨S,opt⟩ := Offers.minimum_exists e (f := f) feasible
  obtain ⟨P,Q,hp,hq,cp,cq,least⟩ := isolationWithTables G d hd (Fin n) L hL g a r T hT f hf hu S opt
  obtain ⟨w,hw⟩ := opt.1
  exact ⟨S,w,hw,P,Q,hq.mono_left hp,cp,cq,least⟩

/-- Theorem 6.2 (Minimization with tables). One deterministic oracle program works
for every finite abelian group G given by its addition table and every d ≥ 1.
It is strongly polynomial with time and register width degrees computable in (m,d), where m = |G|.
Given explicit tables satisfying (6.1) for −f, it returns a minimizing set and
options for (6.3) or reports infeasibility. It uses at most (n+1)^(2h+1) calls
with at most h inclusions and h+1 exclusions per call, where h = β(G,d,{0}) = O(dm²). -/
theorem minimizationWithTables :
    (∃ (p : Code) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G],
      let m := Fintype.card G
      ∀ (e : Fin m ≃ G) (d : ℕ), 1 ≤ d →
      ∀ (n : ℕ) (L : Finset (Finset (Fin n))), RingFamily L →
      ∀ (labels : Fin n → G) (offset r : G) (k : ℕ) (T : Fin k → Table (Fin n) G ℚ d),
        (∀ j, (T j).Valid L) → ∀ f : Finset (Fin n) → ℚ, SubmodularOn L f →
        Uncross L T (-f) →
        Solves e (depth m d) p (time (m, d)) (bits (m, d)) L labels offset r T f) ∧
    -- A single constant witnesses h(m,d) = O(d m²) on positive orders and arities.
    ∃ C : ℕ, ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → depth m d ≤ C * d * m ^ 2 := by
  constructor
  · classical
    obtain ⟨p,c,b,run⟩ := Offers.Runtime.Task.solve
    refine ⟨p,_,_,Offers.Runtime.Task.computable c,Offers.Runtime.Task.computable b,?_⟩
    intro G _ _ m e d hd n L hL g a r k T hT f hf hu
    let I : Offers.Instance G d := ⟨n,k,g,a,r,T,fun i _ ht ↦ ((hT i).2.2.2 _ ht).1⟩
    let u : Offers.Runtime.Task := ⟨G,inferInstance,inferInstance,inferInstance,e,d,I,hd⟩
    apply run u _ u.allowed L hL f hf
    change Offers.Covered L g a r T f (depth m (if k = 0 then 1 else d))
    intro feasible
    obtain ⟨S,opt⟩ := Offers.minimum_exists e (f := f) feasible
    obtain ⟨w,hw⟩ := opt.1
    refine ⟨S,w,hw,?_⟩
    split
    · -- The empty vector of tables carries no arity. Use the bound for one chain.
      subst k
      let T₁ : Fin 0 → Table (Fin n) G ℚ 1 := Fin.elim0
      have same (X v) : Feasible L g a r T₁ X v ↔ Feasible L g a r T X v := by
        simp [Feasible]
      have hopt : Minimal (fun X ↦ ∃ v, Minimum L g a r T₁ f X v) S := by
        simpa only [Minimum, same] using opt
      obtain ⟨P,Q,hp,hq,cp,cq,least⟩ := isolationWithTables G 1 le_rfl (Fin n)
        L hL g a r T₁ (fun j ↦ j.elim0) f hf (fun j ↦ j.elim0) S hopt
      exact ⟨P,Q,hq.mono_left hp,cp,cq,least⟩
    · obtain ⟨P,Q,hp,hq,cp,cq,least⟩ :=
        isolationWithTables G d hd (Fin n) L hL g a r T hT f hf hu S opt
      exact ⟨P,Q,hq.mono_left hp,cp,cq,least⟩
  · refine ⟨33,fun m d hm hd ↦ ?_⟩
    have h₁ : m ≤ d*m := Nat.le_mul_of_pos_left m hd
    have h₂ : d ≤ d*m := Nat.le_mul_of_pos_right d hm
    have hv : nu m d ≤ 16*(d*m) := by
      rw [nu,Nat.add_mul,one_mul,Nat.mul_assoc]
      omega
    calc
      depth m d ≤ m * (33 * (d*m)) :=
        Nat.mul_le_mul (Nat.sub_le ..) (by omega)
      _ = _ := by ring

end GroupOptimization.CongruencySubmodular
