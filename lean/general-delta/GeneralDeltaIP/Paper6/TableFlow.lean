import GeneralDeltaIP.Paper6.TableTraffic
import GeneralDeltaIP.Paper6.TablePenalty
import GeneralDeltaIP.Paper6.TableNative
import GeneralDeltaIP.Paper6.TablePotential

/-! # Signed and ordinary displacement bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

variable {f : ↥(used D S) → Dart (Fin J.n)}

omit [AddCommGroup G] in
theorem same_sheet (d : Directed J) (h : RealSteps D S f) (e : ↥(used D S) × Bool) :
    ((gainLift f (fun i ↦ D.gain i)).tail e).2 =
      ((gainLift f (fun i ↦ D.gain i)).head e).2 := by
  obtain ⟨a,b,_,_,x,y⟩ := h e.1
  have u := d _ _ _ _ x
  have v := d _ _ _ _ y
  simp only [gainLift]
  split <;> simp [u,v,mate]

def charge (D : J.Series I) (i : Fin J.s) (k : Fin 3) (l : I) : ℤ :=
  if D.slot l = i then |D.step l k| else 0

omit [AddCommGroup G] in
theorem covers_charge {l : ↥(used D S)} (o : Bool) {site : State (Fin J.n)}
    {i : Fin J.s} {k : Fin 3}
    (bound : charge D i k l ≤ 1)
    (seen : 0 < charge D i k l → (f l).tail = site ∨ (f l).head = mate site) :
    charge D i k l ≤ countAt site ((gainLift f (fun u ↦ D.gain u)).tail (l,o)) +
      countAt (mate site) ((gainLift f (fun u ↦ D.gain u)).head (l,o)) := by
  by_cases pos : 0 < charge D i k l
  · rcases seen pos with e | e <;> cases o <;>
      simp [gainLift,e,countAt,mate] <;> split_ifs <;> omega
  unfold countAt
  split_ifs <;> omega

theorem charged_site (h : D.Tight S z) (p : RealSteps D S f)
    {i : Fin J.s} {k : Fin 3} {v} (site : J.A i k = some v) :
    ∃ a, ∀ e : ↥(used D S) × Bool, charge D i k e.1 ≤
      countAt a ((gainLift f (fun u ↦ D.gain u)).tail e) +
      countAt (mate a) ((gainLift f (fun u ↦ D.gain u)).head e) := by
  obtain ⟨y,hc⟩ := h.directions
  let d := J.move i (y i) k
  refine ⟨if 0 ≤ d then v else mate v,?_⟩
  rintro ⟨l,o⟩
  refine covers_charge o ?_ ?_
  · unfold charge
    split
    · exact (hc l).1.2 k
    exact zero_le_one
  intro pos
  by_cases eq : D.slot l = i
  swap
  · simp [charge,eq] at pos
  obtain ⟨a,b,ne,key,x,w⟩ := p l
  have sg := (hc l).2 k
  rw [eq] at x w sg
  change (d = 0 → D.step l k = 0) ∧ 0 ≤ D.step l k * d at sg
  simp only [charge,ite_eq_left eq] at pos
  by_cases ka : k = a
  · subst a
    rw [key] at sg
    simp [rootKey,ne] at sg
    rw [ite_eq_left sg.2]
    exact .inl (Option.some.inj (x.symm.trans site))
  by_cases kb : k = b
  · subst b
    rw [key] at sg
    simp [rootKey,ne.symm] at sg
    have neg : ¬ 0 ≤ d := by omega
    rw [ite_eq_right neg]
    right
    rw [Option.some.inj (w.symm.trans site)]
    simp [mate]
  simp [key,rootKey,ka,kb] at pos

theorem small_changes [Fintype G] (placed : Placed J) (h : D.Tight S z)
    (few : FewCycles D S) (i : Fin J.s) (k : Fin 3) :
    |J.move i (z i) k| ≤ 2 * ((Fintype.card G : ℤ) - 1) ∧
    (Directed J → |J.move i (z i) k| ≤ (Fintype.card G : ℤ) - 1) := by
  cases site : J.A i k with
  | none =>
    rw [placed.missing _ _ site,abs_zero]
    have pos : 0 < Fintype.card G := Fintype.card_pos
    constructor
    · omega
    intro; omega
  | some v =>
    obtain ⟨f,L,p,le,w⟩ := few
    obtain ⟨a,dom⟩ := charged_site h p site
    have eq : |J.move i (z i) k| =
        ∑ l ∈ (used D S).attach, charge D i k l := by
      rw [sum_attach]
      change _ = ∑ l ∈ D.active S, charge D i k l
      rw [Series.active_eq (D := D) (charge D i k) (fun l g ↦ by simp [charge,g])]
      exact h.coordinates i k
    obtain ⟨u,b⟩ := total_visits (gainLift f (fun t ↦ D.gain t)) a
      (fun e ↦ charge D i k e.1) dom L
    rw [eq,← w (fun l ↦ charge D i k l)]
    constructor
    · exact u.trans (by omega)
    intro d
    exact (b (same_sheet d p)).trans (by omega)

theorem flowProximity : FlowProximity := by
  intro G _ _ J placed opt target
  obtain ⟨I,D,S,z,h⟩ := thin_moves placed opt target
  have few := few_cycles placed h
  exact ⟨z,I,D,S,h.best,h,few,quiet h,
    fun i k ↦ (small_changes placed h few i k).1,
    fun d i k ↦ (small_changes placed h few i k).2 d⟩

theorem exchangeLemma : ExchangeLemma :=
  ⟨tuRealization,scalarStructure,closure,potentialProximity,nativeExchange,flowProximity⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
