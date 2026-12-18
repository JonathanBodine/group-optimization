import GroupOptimization.Minimization.Seed.Short
import GroupOptimization.Minimization.Seed.Silent

namespace GroupOptimization.GroupSFM.Machine.Seed

structure Limit (N B i k : ℕ) (a : Cost) (y : Value) : Prop where
  work : a.time ≤ i * unitCost N
  calls : a.calls = k
  bits : a.bits ≤ max B a.seen
  out : y.width ≤ max B a.seen

abbrev Call := Value → Cost → Value → Prop

def Probe {α : Type} (c : Call) (N B : ℕ) (x : Value) (p : Code)
    (R : α → Prop) (e : α → Value) (i k : ℕ) :=
  ∀ post, (∀ u, R u → ∀ a, Limit N B i k a (e u) → post a (e u)) → WithRequests c p x post

namespace Probe

variable {α β : Type} {c : Call} {N B i j k l n : ℕ} {x y : Value} {p q : Code}
variable {R : α → Prop} {S : β → Prop} {e : α → Value} {f : β → Value}

theorem pre (h : Short silent N B x p y i) (r : Probe c N B y q R e j k) :
    Probe c N B x (.comp p q) R e (i+j+1) k := by
  intro post out
  obtain ⟨a,ha,ht,hb,hs⟩ := h
  apply quiet ha
  apply r
  intro u hu b h
  apply out u hu
  have hp := positiveCost N
  have hc := (noQueries ha).1
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  constructor <;> simp only [Cost.join,Nat.add_mul] <;> omega

theorem pure (h : Short silent N B x p y i) (hy : y.width ≤ B) :
    Probe c N B x p (fun _ : Unit ↦ True) (fun _ ↦ y) i 0 := by
  intro post out
  obtain ⟨a,ha,ht,hb,hs⟩ := h
  exact quiet ha _ (out () trivial a ⟨ht,(noQueries ha).1,hb.trans (le_max_left ..),
    hy.trans (le_max_left ..)⟩)

theorem pair (a : Probe c N B x p R e i k) (b : Probe c N B x q S f j l)
    (hw : ∀ u, R u → ∀ v, S v → 2*(e u).words + 2*(f v).words + 2 ≤ 8*N+80) :
    Probe c N B x (.pair p q) (fun z : α × β ↦ R z.1 ∧ S z.2)
      (fun z ↦ .pair (e z.1) (f z.2)) (i+j+2) (k+l) := by
  intro post out
  apply a
  intro u hu t ht
  apply b
  intro v hv s hs
  apply out (u,v) ⟨hu,hv⟩
  have h := hw u hu v hv
  have hh : (Cost.formPair (e u) (f v)).time ≤ unitCost N :=
    Nat.pow_le_pow_left (by simp only [Value.words]; omega) _
  have hp := positiveCost N
  rcases ht with ⟨t₁,t₂,t₃,t₄⟩
  rcases hs with ⟨s₁,s₂,s₃,s₄⟩
  constructor
  · simp only [Cost.pair,Cost.join,Nat.add_mul]
    omega
  · exact congrArg₂ Nat.add t₂ s₂
  · simp only [Cost.pair,Cost.join,Cost.formPair,Value.width]
    omega
  · simp only [Cost.pair,Cost.join,Value.width]
    omega

private theorem iterate {P : Fin n → α → Prop}
    (body : ∀ u : Fin n, Probe c N B (.pair x (.idx u.val)) q (P u) e j k)
    (post : (Fin n → Cost) → (Fin n → Value) → Prop)
    (out : ∀ v : Fin n → α, (∀ u, P u (v u)) → ∀ a : Fin n → Cost,
      (∀ u, Limit N B j k (a u) (e (v u))) → post a (fun u ↦ e (v u))) :
    tabRuns (WithRequests c q) x n post := by
  induction n with
  | zero =>
    rw [tabRuns]
    simpa only [show (fun u : Fin 0 ↦ e (Fin.elim0 u)) = Fin.elim0 from funext fun i ↦ i.elim0]
      using out Fin.elim0 (fun u ↦ u.elim0) Fin.elim0 (fun u ↦ u.elim0)
  | succ n ih =>
    rw [tabRuns]
    apply ih (P := fun u ↦ P u.castSucc) (fun i ↦ body i.castSucc)
    intro v hv a ha
    apply body (Fin.last n)
    intro w hw b hb
    have he : Fin.snoc (α := fun _ ↦ Value) (fun u ↦ e (v u)) (e w) =
        fun u ↦ e (Fin.snoc (α := fun _ ↦ α) v w u) := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [he]
    apply out
    · intro u
      cases u using Fin.lastCases with
      | last => simpa using hw
      | cast i => simpa using hv i
    · intro u
      cases u using Fin.lastCases with
      | last => simpa using hb
      | cast i => simpa using ha i

theorem tab {P : Fin n → α → Prop} (hn : n ≤ N) (h : Short silent N B x p (.idx n) i)
    (body : ∀ u : Fin n, Probe c N B (.pair x (.idx u.val)) q (P u) e j k) :
    Probe c N B x (.tab p q) (fun v : Fin n → α ↦ ∀ u, P u (v u))
      (fun v ↦ .vec n fun u ↦ e (v u)) (i+n*j+2) (n*k) := by
  intro post out
  obtain ⟨t,ht,tw,tb,ts⟩ := h
  rw [WithRequests,RunSpec.tab]
  apply quiet ht
  apply iterate body
  intro v hv a ha
  apply out v hv
  have hp := positiveCost N
  have hc := (noQueries ht).1
  constructor
  · have hs : ∑ u, (a u).time ≤ n * (j * unitCost N) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ (ha u).work)
    have hg : (n+1)^2 ≤ unitCost N := Nat.pow_le_pow_left (by omega) _
    simp only [Cost.join,Cost.many,Nat.add_mul,Nat.mul_assoc]
    omega
  · simp [Cost.join,Cost.many,hc,fun u ↦ (ha u).calls]
  · simp only [Cost.join,Cost.many,ts,Nat.zero_max]
    refine max_le (tb.trans (le_max_left ..)) (Finset.sup_le fun u _ ↦ (ha u).bits.trans ?_)
    exact max_le_max le_rfl (Finset.le_sup (f := fun i ↦ (a i).seen) (Finset.mem_univ u))
  · simp only [Cost.join,Cost.many,Value.width,ts,Nat.zero_max]
    refine Finset.sup_le fun u _ ↦ (ha u).out.trans ?_
    exact max_le_max le_rfl (Finset.le_sup (f := fun i ↦ (a i).seen) (Finset.mem_univ u))

end Probe
end GroupOptimization.GroupSFM.Machine.Seed
