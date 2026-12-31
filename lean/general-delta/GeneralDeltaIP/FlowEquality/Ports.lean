import GeneralDeltaChallenges.FlowEqualityPorts
import GeneralDeltaIP.FlowEquality.Reduction

/-! # Every balanced binary selection decomposes into closed walks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset GainGraphs PackingTransversals
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R : Finset V} {E : Finset I} {x y : State V}

private theorem positive (x y : State V) (ne : x ≠ y) :
    0 < sgn x.2 * (atom x - atom y) x.1 := by
  obtain ⟨u,b⟩ := x
  obtain ⟨v,c⟩ := y
  cases b <;> cases c <;> by_cases h : u = v <;> simp_all [atom,sgn]

omit [AddCommGroup G] in
private theorem arrive (bal : ∑ i ∈ E, Values f i = atom x - atom y) (ne : x ≠ y) :
    ∃ e : I × Bool, e.1 ∈ E ∧ (gainLift f γ).head e = y := by
  have pos := positive y x ne.symm
  rw [show atom y - atom x = -∑ i ∈ E, Values f i by rw [bal,neg_sub],
    Pi.neg_apply,Finset.sum_apply,← sum_neg_distrib,mul_sum] at pos
  obtain ⟨i,hi,h⟩ : ∃ i ∈ E, 0 < sgn y.2 * -(Values f i y.1) := by
    by_contra! bad
    exact pos.not_ge (sum_nonpos bad)
  have eq : y = (f i).head ∨ y = mate (f i).tail := by
    obtain ⟨u,b⟩ := y
    have diff := (f i).diff
    cases b <;> cases ht : (f i).tail.2 <;> cases hh : (f i).head.2 <;>
      by_cases a : u = (f i).tail.1 <;> by_cases c : u = (f i).head.1 <;>
      simp [Values,Dart.val,atom,mate,sgn,a,c,ht,hh,Prod.ext_iff] at h ⊢ <;> grind
  rcases eq with rfl | rfl
  · exact ⟨(i,true),hi,rfl⟩
  exact ⟨(i,false),hi,rfl⟩

private theorem complete [Fintype I] (E : Finset I)
    (inside : ∀ i ∈ E, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R)
    (x y : State V) (L : List (I × Bool)) (path : Follows (gainLift f γ) y L x)
    (start : y.1 ∈ R) (ends : ∀ e ∈ L, ((gainLift f γ).head e).1 ∈ R)
    (bal : ∑ i ∈ E, Values f i = atom x - atom y) :
    (∑ i ∈ E, γ i) + (L.map (gainLift f γ).gain).sum ∈ gains f γ R := by
  induction E using Finset.strongInductionOn generalizing x y L with
  | _ E ih =>
    have step (e : I × Bool) (he : e.1 ∈ E) (P : List (I × Bool)) (v : State V)
        (p : Follows (gainLift f γ) ((gainLift f γ).head e) P v)
        (z : ∀ i ∈ P, ((gainLift f γ).head i).1 ∈ R)
        (h : ∑ i ∈ E, Values f i = atom v - atom ((gainLift f γ).head e)) :
        (∑ i ∈ E, γ i) + (P.map (gainLift f γ).gain).sum ∈ gains f γ R := by
      have atEnds : ((gainLift f γ).tail e).1 ∈ R ∧ ((gainLift f γ).head e).1 ∈ R := by
        rcases e with ⟨i,_|_⟩
        · exact (inside _ he).symm
        exact inside _ he
      have less : ∑ i ∈ E.erase e.1, Values f i = atom v - atom ((gainLift f γ).tail e) := by
        rw [← add_sum_erase _ _ he,Values,(reading f γ e).value] at h
        rw [eq_sub_of_add_eq' h]
        abel
      have closed := ih _ (erase_ssubset he) (fun i hi ↦ inside i (mem_of_mem_erase hi))
        v _ (e :: P) ⟨rfl,p⟩ atEnds.1 (fun i hi ↦ (List.mem_cons.mp hi).elim
          (fun eq ↦ eq ▸ atEnds.2) (z i)) less
      rw [← add_sum_erase _ γ he,add_comm (γ e.1),add_assoc]
      exact closed
    by_cases same : x = y
    · subst y
      have cyc := trappedWalk (D := gainLift f γ) (gains_le.mp (le_refl (gains f γ R)))
        ⟨x,x,L,path⟩ rfl (by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact in_both.mpr start
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
          exact in_both.mpr (ends i hi))
      apply (gains f γ R).add_mem _ cyc
      rcases E.eq_empty_or_nonempty with h | ⟨i,hi⟩
      · simp [h]
      simpa using step (i,true) hi [] (f i).head rfl (by simp)
        (by simpa [gainLift] using bal)
    obtain ⟨e,he,head⟩ := arrive (γ := γ) bal same
    exact step e he L x (by rwa [head]) ends (by rwa [head])

theorem Realized.gain_mem [Fintype I] {g : G} (h : Realized f γ R g) : g ∈ gains f γ R := by
  obtain ⟨E,bal,rfl,inside⟩ := h
  rcases E.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  simpa using complete (f := f) (γ := γ) E inside (f i).tail (f i).tail [] rfl
    (inside _ hi).1 (by simp) (by rw [bal,sub_self])

theorem portReduction : PortReduction := by
  intro cut geo p h
  obtain ⟨b,test⟩ := cut p h
  obtain ⟨t,find⟩ := geo p h b
  refine ⟨t,?_⟩
  intro V I G _ _ _ _ f γ R H size pack le persist
  obtain ⟨V',I',_,_,_,f',γ',τ,limit,sep,leaf,detect,extend⟩ :=
    find f γ R H size pack le persist
  exact fun g hg ↦ extend _ (test f' γ' τ H size limit sep leaf detect
    (fun a ha ↦ le (extend a ha).gain_mem) g hg)

theorem flowFromPorts (cut : PortCut) (geo : PortGeometry) : FlowEquality :=
  hubReduction (portReduction cut geo)

end GroupOptimization.GeneralDeltaIP.Flow.Equality
