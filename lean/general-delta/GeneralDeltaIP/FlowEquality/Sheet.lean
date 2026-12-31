import GeneralDeltaIP.FlowEquality.Region
import GroupOptimization.GroupConstrainedIP.ConfiningPackingGains

/-! # Simultaneous deletion on all paired strong components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset GainGraphs PackingTransversals WallAccess Critical BrambleWall Packing
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R : Finset V} {S : Finset (State V)} {H : AddSubgroup G}

def Clean (f : I → Dart V) (R : Finset V) : Prop :=
  ∀ S, sites S ⊆ R → SimpleIsStronglyConnectedSet (directed f) S → Live (directed f) S →
    (∀ x ∈ S, mate x ∈ S) → False

omit [AddCommGroup G] in
theorem orient [Fintype V] {R : Finset V} (clean : Clean f R) :
    ∃ S, Sheet S ∧ sites S ⊆ R ∧ ∀ T, sites T ⊆ R →
      SimpleIsStronglyConnectedSet (directed f) T → Live (directed f) T →
      T ⊆ S ∨ T.image mate ⊆ S := by
  by_cases has : ∃ T, sites T ⊆ R ∧ Live (directed f) T
  · obtain ⟨T,sub,live⟩ := has
    obtain ⟨S,b⟩ := maximal sub live
    have sheet : Sheet S := by
      by_contra bad
      exact clean S b.sub b.strong b.live (b.stable bad)
    have lt : (R \ sites S).card < R.card := by
      obtain ⟨x,hx⟩ := b.live.1
      have mem := mem_image_of_mem Prod.fst hx
      exact card_lt_card ⟨sdiff_subset,fun h ↦ (mem_sdiff.mp (h (b.sub mem))).2 mem⟩
    obtain ⟨U,su,iu,all⟩ := orient (R := R \ sites S)
      (fun A ha ↦ clean A (ha.trans sdiff_subset))
    have dis : ∀ x ∈ S, mate x ∉ U := fun x hx hm ↦
      (mem_sdiff.mp (iu (mem_image_of_mem Prod.fst hm))).2
        (show x.1 ∈ sites S from mem_image_of_mem Prod.fst hx)
    refine ⟨S ∪ U,?_,?_,?_⟩
    · intro x hx hy
      rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with c | c
      · exact sheet x a c
      · exact dis x a c
      · exact dis _ c (by rwa [mate_twice])
      exact su x a c
    · exact sites_sub.mpr (union_subset (sites_sub.mp b.sub) (sites_sub.mp (iu.trans sdiff_subset)))
    intro Z hz sz lz
    by_cases sep : Disjoint (sites S) (sites Z)
    · have h : sites Z ⊆ R \ sites S := fun x hx ↦ mem_sdiff.mpr ⟨hz hx,disjoint_right.mp sep hx⟩
      exact (all Z h sz lz).imp (fun e ↦ e.trans subset_union_right) (fun e ↦ e.trans subset_union_right)
    exact (b.orient hz sz lz sep).imp (fun e ↦ e.trans subset_union_left) (fun e ↦ e.trans subset_union_left)
  exact ⟨∅,by simp [Sheet],by simp [sites],fun T h _ l ↦ (has ⟨T,h,l⟩).elim⟩
termination_by R.card

private def flip (e : I × Bool) : I × Bool := (e.1,!e.2)

omit [AddCommGroup G] in
private theorem reverse_follows {x y : State V} {L : List (I × Bool)}
    (h : Follows (gainLift f γ) x L y) :
    Follows (gainLift f γ) (mate y) (L.reverse.map flip) (mate x) := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    rfl
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    rw [List.reverse_cons,List.map_append]
    refine (follows_append _ _).mpr ⟨_,ih h,?_⟩
    rcases e with ⟨i,_|_⟩ <;> simp [Follows,gainLift,flip,mate]

private theorem reverse_gain [Fintype I] (h : Trapped (gainLift f γ) S H)
    (C : SimpleCycle (gainLift f γ)) (sub : C.verts.image mate ⊆ S) : C.gain ∈ H := by
  let W : Walk (gainLift f γ) :=
    ⟨_,_,_,reverse_follows C.follows⟩
  have gain : W.gain = C.gain := by
    simp only [W,Walk.gain,SimpleCycle.gain,List.map_map,List.map_reverse,List.sum_reverse]
    rfl
  rw [← gain]
  refine trappedWalk h W (congrArg mate C.closed.symm) ?_
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact sub (mem_image_of_mem _ ((cycle_visit C).mp (finish_mem_verts _)))
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  change e ∈ C.arcs.reverse.map flip at he
  obtain ⟨e,hre,rfl⟩ := List.mem_map.mp he
  have eq : (gainLift f γ).head (flip e) = mate ((gainLift f γ).tail e) := by
    rcases e with ⟨i,_|_⟩ <;> simp [gainLift,flip,mate]
  rw [eq]
  exact sub (mem_image_of_mem _ ((cycle_visit C).mp (tail_mem_verts _ (List.mem_reverse.mp hre))))

private theorem directedCut (h : ℕ) :
    ∃ d : ℕ, ∀ {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]
      (D : GainMultidigraph V E G) (U : Finset V), Fintype.card G ≤ h →
      ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ Trapped D (U \ X) H ∧
        (H : Set G) ⊆ spectrumOn D U := by
  obtain ⟨κ,_,_,bound⟩ := GroupConstrainedIP.confiningPackingGains.{0,0,0}
  refine ⟨κ (h+2),?_⟩
  intro V E G _ _ _ _ D U size
  let D' := onArcs D (inside D U)
  have eq : packingGains D' = spectrumOn D U := by
    change gainSpectrum D' = _
    rw [← spectrumOn_univ,restrict_spectrum,inter_univ]
  by_cases full : packingGains D' = Set.univ
  · exact ⟨∅,⊤,by simp,fun _ _ ↦ AddSubgroup.mem_top _,
      fun _ _ ↦ by rw [← eq,full]; trivial⟩
  have big : 2 ≤ Fintype.card G := by
    by_contra! small
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    apply full
    rw [eq,Set.eq_univ_iff_forall]
    exact fun g ↦ (Subsingleton.elim (0:G) g) ▸ zero_mem_on _
  obtain ⟨X,H,small,_,res⟩ := bound (h+2) (by omega) G big (by omega) _ _ D' full
  refine ⟨X,H,small,?_,?_⟩
  · intro C sub
    have inU := sub.trans sdiff_subset
    obtain ⟨Z,verts,gain⟩ := restrict_cycle (inside D U) C
      (fun e he ↦ mem_filter.mpr ⟨mem_univ _,inU ((cycle_visit C).mp (tail_mem_verts _ he)),
        inU ((cycle_visit C).mp (head_mem_verts _ he))⟩)
    change C.gain ∈ (H : Set G)
    rw [← res,← gain]
    exact avoiding_cycle_gain X Z (by rw [verts]; exact disjoint_left.mpr fun _ hv ↦
      (mem_sdiff.mp (sub hv)).2)
  rw [← res,← eq]
  exact (deletion_spectrum X).trans ((spectrumOn_mono (subset_univ _)).trans (spectrumOn_univ.le))

theorem cleanCut (h : ℕ) :
    ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      (f : I → Dart V) (γ : I → G) (R : Finset V), Fintype.card G ≤ h →
      Clean f R → Solved f γ R d := by
  obtain ⟨d,bound⟩ := directedCut h
  refine ⟨d,?_⟩
  intro V I G _ _ _ _ f γ R size clean
  obtain ⟨S,sheet,inside,all⟩ := orient clean
  obtain ⟨X,H,small,cut,hit⟩ := bound (gainLift f γ) S size
  have cut' : Trapped (gainLift f γ) (S \ X) H := by
    convert cut using 3
  have le : gains f γ (R \ sites X) ≤ H := by
    apply gains_le.mpr
    intro C sub
    have inc := sites_sub.mpr sub
    have dis {T} (h : sites T ⊆ R \ sites X) (k : T ⊆ S) : T ⊆ S \ X :=
      fun x hx ↦ mem_sdiff.mpr ⟨k hx,fun hx' ↦ (mem_sdiff.mp
        (h (mem_image_of_mem Prod.fst hx))).2 (mem_image_of_mem Prod.fst hx')⟩
    rcases all _ (inc.trans sdiff_subset) (cycle_strong C) (cycle_live C) with k | k
    · exact cut' C (dis inc k)
    exact reverse_gain cut' C (dis (by rwa [sites_reverse]) k)
  exact ⟨sites X, card_image_le.trans small,
    fun g hg ↦ (sheet_realized sheet g (hit (le hg))).mono inside⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
