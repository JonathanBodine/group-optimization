module

public import GroupOptimization.Statements.RootedWall
import all GroupOptimization.EP.QuotientWallBridge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Localization with respect to arbitrary strong components

Instantiate RootedWall's final partition argument with the component
specified by the bramble. Only strong connectivity and maximality
are used here. The majority-of-terminals condition of RootedWall is
unnecessary for this step.
-/

namespace GroupOptimization.RootedWall

open DirectedPaths LinkageWall BrambleWall Finset
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V}
    {s : ℕ} {Q : Finset V → Finset V}

public theorem final_for_components (components : ∀ X : Finset V, X.card < s → IsSCCAfter D X (Q X)) :
    ∃ P, FinalQuotient D Q s P := by
  classical
  let I := Finset.univ.image fun v : V ↦ ({v} : Finset V)
  let F := Finset.univ.filter fun P ↦
    Relation.ReflTransGen (MergeStep D Q s) I P ∧ Witnessed D Q s P
  have hF (P) : P ∈ F ↔ Relation.ReflTransGen (MergeStep D Q s) I P ∧ Witnessed D Q s P := by
    simp [F]
  obtain ⟨P,hP,minimal⟩ := F.exists_min_image Finset.card
    ⟨I,(hF _).mpr ⟨.refl,singleton_witnessed ..⟩⟩
  obtain ⟨hist,part,strong⟩ := (hF _).mp hP
  refine ⟨P,hist,part,strong,?_⟩
  intro X C small comp two
  let U := partUnion C
  have free : Disjoint U X := by
    apply Finset.disjoint_left.mpr
    intro x hx hit
    obtain ⟨B,hB,hx⟩ := mem_union_parts.mp hx
    exact (scc_mem comp hB).1 (by simpa only [hitParts,Finset.mem_filter,Finset.mem_univ,true_and] using (show ∃ w ∈ B.val, w ∈ X from ⟨x,hx,hit⟩))
  have conn := expand_strong (fun B ↦ (strong B).1) (scc_strong comp)
  by_contra no
  have outside : Disjoint U (Q X) := by
    apply Finset.disjoint_left.mpr
    intro x hx hq
    apply no
    intro y hy
    exact ((scc_mem (components X small) hq).2 y).mpr
      ⟨strong_walk conn hx hy free,strong_walk conn hy hx free⟩
  let K := P \ C.image Subtype.val
  let P' := insert U K
  have step : MergeStep D Q s P P' := ⟨X,C,small,comp,two,outside,rfl⟩
  have inv : Witnessed D Q s P' := by
    refine ⟨rebuild_parts part C,?_⟩
    rintro ⟨B,hB⟩
    rcases Finset.mem_insert.mp hB with rfl | old
    · exact ⟨conn,fun _ ↦ ⟨X,small,free,outside⟩⟩
    · exact strong ⟨B,(Finset.mem_sdiff.mp old).1⟩
  have bound := minimal P' ((hF _).mpr ⟨hist.tail step,inv⟩)
  have sub : C.image Subtype.val ⊆ P := by
    intro B hb
    obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp hb
    exact E.property
  have cardK : K.card = P.card - C.card := by
    dsimp only [K]
    rw [Finset.card_sdiff_of_subset sub,Finset.card_image_of_injective _ Subtype.val_injective]
  have lower := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at lower
  have upper := Finset.card_insert_le U K
  change P.card ≤ (insert U K).card at bound
  omega

variable {ℬ : Finset (Finset V)} {k : ℕ}

/-- The relevant strong component is determined by all surviving
bramble members simultaneously. -/
@[expose] public def Centers (D : Digraph V) (ℬ : Finset (Finset V)) (s : ℕ)
    (Q : Finset V → Finset V) : Prop :=
  ∀ X : Finset V, X.card < s → IsSCCAfter D X (Q X) ∧
    ∀ B ∈ ℬ, Disjoint B X → B ⊆ Q X

public theorem centers (h : SimpleIsIntersectingBramble D ℬ) (hk : SimpleHittingNumberGe ℬ k)
    (hs : s ≤ k) : ∃ Q, Centers D ℬ s Q := by
  have step (X : Finset V) (hx : X.card < s) :
      ∃ C, IsSCCAfter D X C ∧ ∀ B ∈ ℬ, Disjoint B X → B ⊆ C := by
    have free : ∃ B ∈ ℬ, Disjoint B X := by
      by_contra! no
      exact (hx.trans_le hs).not_ge (hk X fun B hb ↦ not_disjoint_iff_nonempty_inter.mp (no B hb))
    obtain ⟨B,hb,hd⟩ := free
    obtain ⟨x,hx⟩ := (h.1 _ hb).1
    refine ⟨component D X x,component_spec (disjoint_left.mp hd hx),fun C hc hcd y hy ↦ ?_⟩
    obtain ⟨z,hz⟩ := h.2 _ hb _ hc
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,
      avoid_trans (strong_walk (h.1 _ hb) hx hz hd) (strong_walk (h.1 _ hc) hz' hy hcd),
      avoid_trans (strong_walk (h.1 _ hc) hy hz' hcd) (strong_walk (h.1 _ hb) hz hx hd)⟩
  choose! Q hQ using step
  exact ⟨Q,hQ⟩

private theorem strong_image {P : Finset (Finset V)}
    (part : Parts P) {C : Finset V} (hc : SimpleIsStronglyConnectedSet D C) :
    SimpleIsStronglyConnectedSet (quotientDigraph D P).val (C.image (owner part)) := by
  refine ⟨hc.1.image _,fun x hx y hy ↦ ?_⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  have free (w : V) (hw : w ∈ C) : owner part w ∉ (C.image (owner part))ᶜ :=
    notMem_compl.mpr (mem_image_of_mem _ hw)
  obtain ⟨p,hs,ht,hp⟩ := walkAvoiding_simple (project_walk part hc free hz hw)
  exact ⟨p,hs,ht,fun w hw ↦ notMem_compl.mp (hp w hw)⟩

private theorem projected {P : Finset (Finset V)}
    (h : SimpleIsIntersectingBramble D ℬ) (hk : SimpleHittingNumberGe ℬ (s*k)) (hs : 1 ≤ s)
    (hq : Centers D ℬ s Q) (hf : FinalQuotient D Q s P) :
    ∃ ℱ, SimpleIsIntersectingBramble (quotientDigraph D P).val ℱ ∧ SimpleHittingNumberGe ℱ k := by
  let part : Parts P := hf.2.1
  let f (B : Finset V) := B.image (owner part)
  refine ⟨ℬ.image f,⟨?_,?_⟩,?_⟩
  · intro U hu
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    exact strong_image part (h.1 _ hb)
  · intro U hu W hw
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx⟩ := h.2 _ hb _ hc
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩⟩
  · intro Y hit
    have charge (A : P) : ∃ X : Finset V, X.card ≤ s ∧
        ∀ B ∈ ℬ, (B ∩ A.val).Nonempty → (B ∩ X).Nonempty := by
      by_cases ha : 1 < A.val.card
      · obtain ⟨X,hx,_,hd⟩ := (hf.2.2.1 A).2 ha
        refine ⟨X,hx.le,fun B hb hh ↦ not_disjoint_iff_nonempty_inter.mp fun hn ↦ ?_⟩
        obtain ⟨x,hx'⟩ := hh
        obtain ⟨hb',ha'⟩ := mem_inter.mp hx'
        exact disjoint_left.mp hd ha' ((hq X hx).2 _ hb hn hb')
      exact ⟨A.val,by omega,fun _ _ hh ↦ hh⟩
    choose X size use using charge
    have small : (Y.biUnion X).card ≤ Y.card * s :=
      card_biUnion_le_card_mul _ _ _ fun B _ ↦ size B
    have large : s*k ≤ (Y.biUnion X).card := by
      apply hk
      intro B hb
      obtain ⟨A,ha⟩ := hit _ (mem_image_of_mem f hb)
      obtain ⟨hm,hy⟩ := mem_inter.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨z,hz⟩ := use _ _ hb ⟨x,mem_inter.mpr ⟨hx,owner_mem part x⟩⟩
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨hz,mem_biUnion.mpr ⟨_,hy,hz'⟩⟩⟩
    rw [mul_comm] at small
    exact Nat.le_of_mul_le_mul_left (large.trans small) hs

/-- A threshold at one fixed order. This interface permits any
improvement of Theorem 7.2 without changing the localization proof. -/
@[expose] public def Unrooted (q b : ℕ) : Prop :=
  ∀ (U : Type u) [Fintype U] [DecidableEq U] (J : Digraph U) (ℱ : Finset (Finset U)),
    SimpleIsIntersectingBramble J ℱ → SimpleHittingNumberGe ℱ b → Nonempty (WallSubdivision J q)

/-- Paper II, Lemma 7.3. The prescribed component may be supplied
by the caller, e.g. from the wall reduction. -/
public theorem localize {q : ℕ} (wall : Unrooted.{u} q k) (hs : 1 ≤ s) (hsq : s < q)
    (h : SimpleIsIntersectingBramble D ℬ) (hk : SimpleHittingNumberGe ℬ (s*k))
    (hq : Centers D ℬ s Q) :
    ∃ W : WallSubdivision D q, SurvivingRing W Q s := by
  obtain ⟨P,hf⟩ := final_for_components (fun X hx ↦ (hq X hx).1)
  obtain ⟨ℱ,hℱ,hhit⟩ := projected h hk hs hq hf
  obtain ⟨U⟩ := wall _ _ _ hℱ hhit
  obtain ⟨W,hw⟩ := lift_wall U hf.2.1 (fun B ↦ (hf.2.2.1 B).1)
  exact ⟨W,survives_lift (by omega) hf hw⟩

end GroupOptimization.RootedWall
