import GeneralDeltaIP.FlowEquality.Hubs

/-! # Reduction to a self-mate component with persistent lift gains -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset GainGraphs Packing
open scoped Classical

private def Bound (p h n d : ℕ) :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (R : Finset V) (k : ℕ), Fintype.card G ≤ h →
    (lift (Set.range f)).Pack univ p → LocalLimit f R k →
    k + (gains f γ R : Set G).ncard ≤ n → Solved f γ R d

private theorem induction_bound (key : HubEquality) (p h n : ℕ) : ∃ d, Bound p h n d := by
  obtain ⟨t,escape⟩ := key p h
  obtain ⟨b,ordinary⟩ := cleanCut h
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro V I G _ _ _ _ f γ R k _ _ _ le
    have pos := (Set.ncard_pos (gains f γ R : Set G).toFinite).mpr ⟨_,(gains f γ R).zero_mem⟩
    omega
  | succ n ih =>
    obtain ⟨d,previous⟩ := ih
    refine ⟨t + 2*d + b,?_⟩
    intro V I G _ _ _ _ f γ R k size pack lim le
    have smaller (A : Finset V) (incl : A ⊆ R) (j : ℕ) (hj : LocalLimit f A j)
        (drop : j < k) : Solved f γ A d := by
      apply previous f γ A j size pack hj
      have low := Set.ncard_le_ncard (show (gains f γ A : Set G) ⊆ gains f γ R from gains_mono incl)
      omega
    by_cases ok : ∀ g ∈ gains f γ R, Realized f γ R g
    · exact ⟨∅,by simp,by simpa using ok⟩
    have fail : ¬ ∀ X : Finset V, X.card ≤ t →
        ∃ S, Hub f (R \ X) S ∧ gains f γ R ≤ gains f γ (sites S) :=
      fun all ↦ ok (escape f γ R _ size pack le_rfl all)
    push Not at fail
    obtain ⟨X,small,fail⟩ := fail
    by_cases regular : Clean f (R \ X)
    · exact (ordinary f γ _ size regular).prepend (by omega)
    obtain ⟨S,block,conflict⟩ := dirty regular
    have left := block.sub.trans sdiff_subset
    have right : (R \ X) \ sites S ⊆ R := sdiff_subset.trans sdiff_subset
    by_cases one : Clean f ((R \ X) \ sites S)
    · have strict : (gains f γ (sites S) : Set G) ⊂ gains f γ R :=
        ⟨gains_mono left,fail S (hub block conflict one)⟩
      have dec := Set.ncard_lt_ncard strict
      have a := previous f γ _ k size pack (lim.mono left) (by omega)
      exact (a.split block (ordinary f γ _ size one)).prepend (by omega)
    obtain ⟨U,other,opposite⟩ := dirty one
    have sep := (subset_sdiff.mp other.sub).2
    obtain ⟨j,lt,lower⟩ := lim.beside left (other.sub.trans right)
      (negative_of_conflict other.strong subset_rfl opposite) sep
    obtain ⟨j',lt',lower'⟩ := lim.beside right left
      (negative_of_conflict block.strong subset_rfl conflict) disjoint_sdiff_self_right
    exact ((smaller _ left j lower lt).split block
      (smaller _ right j' lower' lt')).prepend (by omega)

theorem hubReduction : HubReduction := by
  intro key p h
  obtain ⟨d,solve⟩ := induction_bound key p h (p+h)
  refine ⟨d,?_⟩
  intro V I G _ _ _ _ f γ size pack missing
  have lim : LocalLimit f univ p :=
    fun n g hg ↦ negative_limit pack n g fun i ↦ (hg i).2
  have card : (gains f γ univ : Set G).ncard ≤ h :=
    (Set.ncard_le_card _).trans (by rwa [Nat.card_eq_fintype_card])
  obtain ⟨X,small,all⟩ := solve f γ univ p size pack lim (Nat.add_le_add_left card _)
  refine ⟨X,gains f γ (univ \ X),small,?_,fun C avoid ↦ ?_⟩
  · intro top
    obtain ⟨a,miss⟩ := missing
    obtain ⟨S,bal,gain,_⟩ := all a (by rw [top]; trivial)
    exact miss S bal gain
  apply cycle_mem
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun he ↦ disjoint_left.mp avoid hx (in_both.mpr he)⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
