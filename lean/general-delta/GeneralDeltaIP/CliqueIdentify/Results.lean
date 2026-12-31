import GeneralDeltaChallenges.CliquePinClasses
import GeneralDeltaIP.TerminalStar.Results

/-! # Recovering a vertex labelling from the space of cuts -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Module Function Relations
open scoped Classical

namespace Identify

variable {M : Type} [Fintype M] {n : ℕ} {a b : Edge n → M}

omit [Fintype M] in
/-- Lift each singleton potential and normalize the lifts at one vertex.
The sum of the two endpoint vectors then records the given pair. -/
theorem labels (eq : LinearMap.range (cuts a b) = gradient n) (o : Fin n) :
    ∃ v : Fin n → Bits M, v o = 0 ∧
      ∀ e, v e.val.1 + v e.val.2 = pair (a e) (b e) := by
  have lift (m : M) : ∃ x, difference n x = cuts a b (Pi.single m 1) :=
    eq.le (show cuts a b (Pi.single m 1) ∈ LinearMap.range (cuts a b) from ⟨_,rfl⟩)
  choose x read using lift
  refine ⟨fun i m ↦ x m i + x m o,funext fun _ ↦ double_zero _,?_⟩
  intro e
  funext m
  have h := congrFun (read m) e
  change x m e.val.1 - x m e.val.2 =
    (Pi.single m 1 : Bits M) (a e) + (Pi.single m 1 : Bits M) (b e) at h
  have bit (u : M) : (Pi.single m 1 : Bits M) u = (Pi.single u 1 : Bits M) m := by
    by_cases same : u = m
    · simp [same]
    simp [same,Ne.symm same]
  have cancel : ∀ i j k : ZMod 2, (i+k)+(j+k) = i-j := by decide
  rw [bit,bit] at h
  exact (cancel _ _ _).trans h

theorem nonzero (eq : LinearMap.range (cuts a b) = gradient n) (e : Edge n) :
    pair (a e) (b e) ≠ 0 := by
  obtain ⟨x,read⟩ := eq.ge
    (show difference n (Pi.single e.val.1 1) ∈ gradient n from ⟨_,rfl⟩)
  have h := congrFun read e
  change x (a e) + x (b e) = (Pi.single e.val.1 1 : Bits (Fin n)) e.val.1 -
    (Pi.single e.val.1 1 : Bits (Fin n)) e.val.2 at h
  rw [Pi.single_eq_same,Pi.single_eq_of_ne e.property.ne.symm,sub_zero] at h
  intro zero
  have bad : pair (a e) (b e) ⬝ᵥ x = 0 := by rw [zero,zero_dotProduct]
  rw [pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,h] at bad
  exact one_ne_zero bad

theorem rank {v : Fin n → Bits M} (inj : Injective v) (big : 5 ≤ n) :
    3 ≤ finrank (ZMod 2) (Terminal.lin (Set.range v)) := by
  let f (i : Fin n) : Terminal.lin (Set.range v) :=
    ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  have le := Fintype.card_le_of_injective f
    (fun _ _ h ↦ inj (congrArg Subtype.val h))
  rw [Fintype.card_fin,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at le
  by_contra! small
  have upper := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt_succ small)
  omega

end Identify

theorem identifyClique : IdentifyClique := by
  intro M _ n a b big eq
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨v,zero,edge⟩ := Identify.labels eq o
  have both (i j : Fin n) (lt : i < j) :
      v i + v j ≠ 0 ∧ Terminal.Simple (v i + v j) := by
    let e : Edge n := ⟨(i,j),lt⟩
    have read : v i + v j = pair (a e) (b e) := edge e
    rw [read]
    exact ⟨Identify.nonzero eq e,.inr ⟨_,_,rfl⟩⟩
  have twice (i : Fin n) : v i + v i = 0 := funext fun _ ↦ double_zero _
  have inj : Injective v := by
    intro i j same
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ((both i j lt).1 (by rw [same,twice])).elim
    · rfl
    exact ((both j i gt).1 (by rw [same,twice])).elim
  have sums (i j : Fin n) : Terminal.Simple (v i + v j) := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (both i j lt).2
    · exact .inl (twice _)
    rw [add_comm]
    exact (both j i gt).2
  have one : ∀ x ∈ Set.range v, Terminal.Simple x := by
    rintro _ ⟨i,rfl⟩
    simpa only [zero,add_zero] using sums i o
  have two : ∀ x ∈ Set.range v, ∀ y ∈ Set.range v, Terminal.Simple (x+y) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact sums i j
  obtain ⟨c,star⟩ := Terminal.star _ one two (Identify.rank inj big)
  choose r label using fun i ↦ star _ (Set.mem_range_self i)
  refine ⟨r,fun i j same ↦ inj (by rw [label,label,same]),?_⟩
  intro e
  rw [← edge,label,label,pair,pair,add_add_add_comm]
  exact (congrArg (fun x ↦ pair (r e.val.1) (r e.val.2) + x) (self_pair c)).trans (add_zero _)

end GroupOptimization.GeneralDeltaIP.Clique
