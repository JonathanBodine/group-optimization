import GeneralDeltaIP.AstraPlanar.Spare

/-! # Counting same-sign visits on a lifted cycle with loops -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

/- Adapt Paper6.TableFlow to the cover with repeated sites using its
charge and the generic visit bound from Paper6.TableTraffic. -/
variable {f : ↥(used D S) → Pair (Fin J.n)}

omit [AddCommGroup G] in
theorem same_sign_sheet (d : Directed J) (h : Endpoints D S f) (e : ↥(used D S) × Bool) :
    ((cover f (fun i ↦ D.gain i)).tail e).2 =
      ((cover f (fun i ↦ D.gain i)).head e).2 := by
  obtain ⟨a,b,_,_,x,y⟩ := h e.1
  have u := d _ _ _ _ x
  have v := d _ _ _ _ y
  simp only [cover]
  split <;> simp [u,v,mate]

omit [AddCommGroup G] in
theorem pay_cover {l : ↥(used D S)} (o : Bool) {site : State (Fin J.n)}
    {i : Fin J.s} {k : Fin 3}
    (bound : charge D i k l ≤ 1)
    (seen : 0 < charge D i k l → (f l).tail = site ∨ (f l).head = mate site) :
    charge D i k l ≤ countAt site ((cover f (fun u ↦ D.gain u)).tail (l,o)) +
      countAt (mate site) ((cover f (fun u ↦ D.gain u)).head (l,o)) := by
  by_cases pos : 0 < charge D i k l
  · rcases seen pos with e | e <;> cases o <;>
      simp [cover,e,countAt,mate] <;> split_ifs <;> omega
  unfold countAt
  split_ifs <;> omega

theorem pay_site (h : D.Tight S z) (p : Endpoints D S f)
    {i : Fin J.s} {k : Fin 3} {v} (site : J.A i k = some v) :
    ∃ a, ∀ e : ↥(used D S) × Bool, charge D i k e.1 ≤
      countAt a ((cover f (fun u ↦ D.gain u)).tail e) +
      countAt (mate a) ((cover f (fun u ↦ D.gain u)).head e) := by
  obtain ⟨y,hc⟩ := h.directions
  let d := J.move i (y i) k
  refine ⟨if 0 ≤ d then v else mate v,?_⟩
  rintro ⟨l,o⟩
  refine pay_cover o ?_ ?_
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

theorem change_bound [Fintype G] (placed : ∀ j k, J.A j k = none → ∀ a, J.move j a k = 0) (h : D.Tight S z)
    (few : Decomposed D S) (i : Fin J.s) (k : Fin 3) :
    |J.move i (z i) k| ≤ 2 * ((Fintype.card G : ℤ) - 1) ∧
    (Directed J → |J.move i (z i) k| ≤ (Fintype.card G : ℤ) - 1) := by
  cases site : J.A i k with
  | none =>
    rw [placed _ _ site,abs_zero]
    have pos : 0 < Fintype.card G := Fintype.card_pos
    constructor
    · omega
    intro; omega
  | some v =>
    obtain ⟨f,L,p,le,w⟩ := few
    obtain ⟨a,dom⟩ := pay_site h p site
    have eq : |J.move i (z i) k| =
        ∑ l ∈ (used D S).attach, charge D i k l := by
      rw [sum_attach]
      change _ = ∑ l ∈ D.active S, charge D i k l
      rw [Series.active_eq (D := D) (charge D i k) (fun l g ↦ by simp [charge,g])]
      exact h.coordinates i k
    obtain ⟨u,b⟩ := total_visits (cover f (fun t ↦ D.gain t)) a
      (fun e ↦ charge D i k e.1) dom L
    rw [eq,← w (fun l ↦ charge D i k l)]
    constructor
    · exact u.trans (by omega)
    intro d
    exact (b (same_sign_sheet d p)).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Astra.Planar
