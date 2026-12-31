import GeneralDeltaChallenges.RouteCut
import GeneralDeltaIP.TerminalMatching.Results
import GeneralDeltaIP.SignedEars.Results

/-! # A matching across a tight separation -/

namespace GroupOptimization.GeneralDeltaIP.Routing.Crossing

open Terminal Terminal.Following Function
open scoped Classical

variable {V I : Type} {G : Signed.Net V} {A B Z U T : Set V} {p : V → V}
    {N : V → Set V} {C : I → Set V} {x t : V}

def neighbors (G : Signed.Net V) (A Z : Set V) (x : V) :=
  {y ∈ A \ Z | x = y ∨ ∃ b, G.adj x y b}

/-- A Hall deficit would enclose all starts with too few boundary vertices.
The closed neighborhood together with the starts is still contained in A. -/
theorem matching [Fintype V] (free : Free G C Z) (enc : Encloses G C Z A B) :
    ∃ p, Choices (A \ B) (neighbors G A Z) p := by
  apply matchAll
  intro X sub
  let Y := hood (neighbors G A Z) X ∪ Z
  have incl : X ⊆ Y := by
    intro x hx
    by_cases mem : x ∈ Z
    · exact .inr mem
    exact .inl ⟨x,hx,⟨(sub hx).1,mem⟩,.inl rfl⟩
  have inside : Y ⊆ A := by
    rintro y (⟨_,_,hy,_⟩|hy)
    · exact hy.1
    exact enc.2.1 hy
  have cut : Cut G Y Xᶜ := by
    constructor
    · intro x
      by_cases hx : x ∈ X
      · exact .inl (incl hx)
      exact .inr hx
    intro x y b edge _ hx
    have hit := not_not.mp (show ¬ x ∉ X from hx)
    by_cases mem : y ∈ Z
    · exact .inr mem
    exact .inl ⟨x,hit,⟨enc.1.edge edge (sub hit).1 (sub hit).2,mem⟩,.inr ⟨b,edge⟩⟩
  obtain ⟨i,miss⟩ := enc.2.2
  have bound := free Y Xᶜ ⟨cut,Set.subset_union_right,i,miss.mono_right inside⟩
  have sum := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y X
  rw [Set.inter_eq_right.mpr incl] at sum
  change Z.ncard ≤ (Y \ X).ncard at bound
  have cost : Y.ncard ≤ (hood (neighbors G A Z) X).ncard + Z.ncard := Set.ncard_union_le _ _
  omega

theorem start (path : Reaches U T p x t) : x ∈ U ∪ T := by
  cases path with
  | stop ht => exact .inr ht
  | step hx => exact .inl hx

def part (U T : Set V) (p : V → V) (t : V) := {x | Reaches U T p x t}

theorem one_start [Fintype V] (apart : Disjoint U T) (choice : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ Z) (t : V) :
    (part U T p t ∩ Z).Subsingleton := by
  have closed : ∀ u ∈ part U T p t, u ∈ U → p u ∈ part U T p t := by
    intro u hu mem
    cases (show Reaches U T p u t from hu) with
    | stop ht => exact (Set.disjoint_left.mp apart mem ht).elim
    | step _ path => exact path
  have only : part U T p t ∩ T ⊆ {t} := by
    intro u hu
    exact Reaches.unique apart (.stop hu.2) hu.1
  have le := (Following.count choice next _ (fun _ h ↦ start h) closed).trans
    (Set.ncard_le_ncard only)
  rw [Set.ncard_singleton] at le
  exact Set.ncard_le_one_iff_subsingleton.mp le

theorem bijection [Fintype V] (apart : Disjoint U T) (choice : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ Z) (sub : Z ⊆ U ∪ T)
    (size : T.ncard = Z.ncard) :
    ∃ e : Z ≃ T, ∀ z : Z, Reaches U T p z.val (e z).val := by
  choose f path using fun z : Z ↦ arrive choice next sub z.val z.property
  let g : Z → T := fun z ↦ ⟨f z,(path z).target⟩
  have inject : Injective g := by
    intro z w same
    have eq : f z = f w := congrArg Subtype.val same
    exact Subtype.ext (one_start apart choice next (f z) ⟨path z,z.property⟩
      ⟨eq.symm ▸ path w,w.property⟩)
  have card : Fintype.card Z = Fintype.card T := by
    simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using size.symm
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inject,card⟩),path⟩

theorem joined (choice : Choices U (neighbors G A Z) p)
    (path : Reaches U T p x t) : Signed.Joined G (part U T p t) x t := by
  induction path with
  | stop ht => exact Signed.Joined.refl (show Reaches _ _ _ _ _ from .stop ht)
  | @step u v hu route ih =>
    rcases (choice.2 u hu).2 with eq | ⟨b,adj⟩
    · exact eq.symm ▸ ih
    exact (Signed.Joined.single adj (show u ∈ part U T p v from Reaches.step hu route)
      ih.left).trans ih

end GroupOptimization.GeneralDeltaIP.Routing.Crossing
