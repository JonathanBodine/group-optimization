import GeneralDeltaChallenges.SurfaceLanding
import GeneralDeltaIP.SurfaceBand.Results
import GeneralDeltaIP.SurfaceForest.Results

/-! # Transporting an annulus along trimmed separator arms -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open WallGraph Function
open scoped Classical

theorem landOf (pull : Pull) (minor : Surface.Minor) : Land := by
  intro E V m l a b H p D K L u inj side dis trim tied e mono
  obtain ⟨g,idn,fixed,move,away⟩ := pull trim tied
  let j : Fin (l+1) ↪o Fin (m+1) := OrderEmbedding.ofStrictMono (u ∘ e) mono
  have chosen (i) : g (p (j i)) = (e i).val := move (e i) _ (trim.contact _)
  have unused (i) (hi : i ∉ Set.range j) : g (p i) = p i ∧ p i ∈ D := by
    have miss (k) : p i ∉ L k := by
      intro hit
      obtain ⟨a,rfl⟩ := e.surjective k
      exact hi ⟨a,trim.only _ _ hit⟩
    refine ⟨away _ miss,(side (Set.mem_range_self i)).resolve_right ?_⟩
    exact fun hk ↦ miss ⟨p i,hk⟩ (trim.ends _)
  refine ⟨?_,Subtype.val_injective.comp e.injective,?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hx
    obtain ⟨i,eq⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val eq⟩
  intro _ n y X Z C hx hz out far band seams
  have stay (v) (hv : v ∈ Set.range y) : g v = v :=
    fixed _ fun h ↦ Set.disjoint_left.mp far hv (.inl h)
  let recover (v : V) := if h : v ∈ K then p (u ⟨v,h⟩) else v
  have inv (v) (hv : v ∈ Set.range p ∪ Set.range y) : recover (g v) = v := by
    rcases hv with ⟨i,rfl⟩ | h
    · by_cases kept : i ∈ Set.range j
      · obtain ⟨a,rfl⟩ := kept
        rw [chosen]
        exact dite_eq_left (e a).property
      obtain ⟨eq,hd⟩ := unused i kept
      rw [eq]
      exact dite_eq_right (Set.disjoint_left.mp dis hd)
    rw [stay v h]
    exact dite_eq_right (fun k ↦ Set.disjoint_left.mp far h (.inr k))
  have sep : separate g p y := by
    intro v hv w hw eq
    exact (inv v hv).symm.trans ((congrArg recover eq).trans (inv w hw))
  have outside (z) (h : z ∈ Z) : a z ∉ D ∧ b z ∉ D :=
    ⟨Set.disjoint_left.mp out (.inl ⟨z,h,rfl⟩),Set.disjoint_left.mp out (.inr ⟨z,h,rfl⟩)⟩
  have free : Disjoint Z (roots L a b H) := by
    apply Set.disjoint_left.mpr
    rintro z h ⟨_,ne,k,ha,hb⟩
    exact ne (((trim.small k ha).resolve_right (outside z h).1).trans
      ((trim.small k hb).resolve_right (outside z h).2).symm)
  have sub : roots L a b H ⊆ X := fun _ h ↦ hx h.1
  have moved := minor band hz sub free idn sep (Set.empty_subset _)
    (fun _ ↦ ⟨0,fun _ h ↦ h.elim⟩)
    (fun A h ↦ (seams A h).trans Set.subset_union_left)
  rw [show g ∘ y = y from funext fun i ↦ stay _ (Set.mem_range_self i)] at moved
  have reduced : Band a b Z (g ∘ p) y C := change moved fun z h ↦
    ⟨fixed _ (outside z h).1,fixed _ (outside z h).2⟩
  rw [← show (g ∘ p) ∘ j = Subtype.val ∘ e from funext chosen]
  apply discard reduced j
  constructor
  · intro i k eq
    exact inj (sep (.inl (Set.mem_range_self i)) (.inl (Set.mem_range_self k)) eq)
  intro i hi
  have hd : g (p i) ∈ D := (unused i hi).1.symm ▸ (unused i hi).2
  rintro (hit | hit)
  · exact Set.disjoint_left.mp out hit hd
  exact Set.disjoint_left.mp far hit (.inl hd)

end GroupOptimization.GeneralDeltaIP.Surface
