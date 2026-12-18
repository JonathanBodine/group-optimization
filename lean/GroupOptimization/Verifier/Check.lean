import GroupOptimization.Verifier.Overlap
import GroupOptimization.Verifier.RankTest
import GroupOptimization.Verifier.LinkProgram
import GroupOptimization.Verifier.Projection

/-!
# Checking a candidate tree

All sparse systems, signings and minors may be tested eagerly. The
charge applies to malformed or arbitrary candidate trees as well.
-/

namespace GroupOptimization

open Polyhedra StarRefinement LaminarTrees
open scoped Classical

namespace Verifier

variable {p n : ℕ} {T : SumTree} {A : Mat ℤ p n}

def Eligible (T : SumTree) (n : ℕ) : Prop :=
  (T.bags.map Bag.id).Nodup ∧
  (T.links.map Link.id).Nodup ∧
  (∀ b ∈ T.bags, Function.Injective b.label) ∧
  (∀ b ∈ T.bags, Small b.rep) ∧
  (∀ b ∈ T.bags, ∀ c ∈ T.bags, Shared T b c) ∧
  (∀ l ∈ T.links, Cut T l) ∧
  (∀ l ∈ T.links, l.keys.length ≤ 3) ∧
  (∀ l ∈ T.links, ∀ a ∈ l.keys, n ≤ a) ∧
  (∀ l ∈ T.links, 2 ≤ l.keys.length → lineTest T l)

theorem eligible_iff : Eligible T n ↔ Conditions T n := by
  constructor
  · rintro ⟨hb,hl,hi,hs,ho,hc,he,hf,ht⟩
    exact ⟨hb,hl,hi,hs,ho,hc,he,hf,fun l h g ↦ (line_iff hb (he l h)).mp (ht l h g)⟩
  intro h
  exact ⟨h.bags,h.links,h.inj,h.small,h.overlap,h.cut,h.length,h.fresh,
    fun l hl he ↦ (line_iff h.bags (h.length l hl)).mpr (h.line l hl he)⟩

def Accept (T : SumTree) (A : Mat ℤ p n) := Eligible T (p+n) ∧ projectionTests T A

theorem accept_correct {o : Output} (h : o.Correct (BinaryMatroids.tableau A)) : Accept o.tree A :=
  let hc := conditions_ok h
  ⟨eligible_iff.mpr hc, (projection_tests hc.bags).mpr (projection_ok h)⟩

theorem accept_sound (h : Accept T A) : TotallyUnimodular A :=
  let hc := eligible_iff.mp h.1
  certified hc.shape ((projection_tests hc.bags).mp h.2)

end Verifier

namespace GroupSFM.Machine.Run

open Verifier

variable {Ω : Type*} {E : Env Ω} {T : Ω → SumTree} {n p : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)}

theorem eligible (ht : SP E (fun u ↦ .signedTree (T u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .bit (decide (Eligible (T u) (n u)))) := by
  have hi := ht.fst.forallList (R := fun _ b ↦ Function.Injective b.label)
    fun _ _ h ↦ h.snd.fst.fst.injectiveIDs
  have hs := ht.fst.forallList (R := fun _ b ↦ Verifier.Small b.rep)
    fun _ _ h ↦ h.snd.snd.smallDisplay h.fst.snd
  have hc := ht.snd.forallList (R := fun u l ↦ Verifier.Cut (T u) l)
    fun _ r h ↦ (ht.pull r).linkCut h
  have he := ht.snd.forallList (R := fun _ l ↦ l.keys.length ≤ 3)
    fun D _ h ↦ h.snd.len.le (const D 3)
  have hf := ht.snd.forallList (R := fun u l ↦ ∀ a ∈ l.keys, n u ≤ a) (by
    intro D r h
    refine h.snd.forallList fun _ k ha ↦ ?_
    exact ((hn.castQ.pull (k.trans r)).leQ ha).iff fun _ ↦ Nat.cast_le)
  have hl := ht.snd.forallList (R := fun u l ↦ 2 ≤ l.keys.length → lineTest (T u) l)
    fun D r h ↦ ((const D 2).le h.snd.len).imp ((ht.pull r).linkLine h)
  have h := ht.distinctBags.conj (ht.distinctLinks.conj (hi.conj (hs.conj
    (ht.allShared.conj (hc.conj (he.conj (hf.conj hl)))))))
  exact h.iff fun _ ↦ Iff.rfl

theorem acceptTree (ht : SP E (fun u ↦ .signedTree (T u)))
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ .mat ((A u).map Int.cast))) :
    SP E (fun u ↦ .bit (decide (Accept (T u) (A u)))) :=
  ((ht.eligible (ha.len.add hn)).conj (ht.projectionBits hn ha)).iff fun _ ↦ Iff.rfl

end GroupSFM.Machine.Run
end GroupOptimization
