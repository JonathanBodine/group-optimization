import GroupOptimization.Verifier.Tests
import GroupOptimization.Verifier.Shape

/-!
# Checking ownership of shared labels

The verifier compares names in rational registers. On every overlap
of two different bags there must be a linking edge containing that
name. Nothing here assumes a canonical ordering of labels or IDs.
-/

namespace GroupOptimization

open StarRefinement GroupSFM.Machine
open scoped Classical

namespace Verifier

def Shared (T : SumTree) (b c : Bag) : Prop :=
  b.id ≠ c.id → ∀ a ∈ b.labels, a ∈ c.labels →
    ∃ l ∈ T.links, Joins l b.id c.id ∧ a ∈ l.keys

theorem shared_iff (T : SumTree) (b c : Bag) :
    (b.id ≠ c.id → ∀ i j, b.label i = c.label j →
      ∃ l ∈ T.links, Joins l b.id c.id ∧ b.label i ∈ l.keys) ↔ Shared T b c := by
  constructor
  · rintro h hi _ ⟨i,rfl⟩ ⟨j,he⟩
    exact h hi i j he.symm
  exact fun h hi i j he ↦ h hi _ ⟨i,rfl⟩ ⟨j,he.symm⟩

end Verifier

namespace GroupSFM.Machine.Run

open Verifier

variable {Ω : Type*} {E : Env Ω} {T : Ω → SumTree} {l : Ω → Link}
  {b c : Ω → Bag} {x y a : Ω → ℕ}

theorem joinsNames (hl : SP E (fun u ↦ .signedLink (l u)))
    (hx : SP E (fun u ↦ .rat (x u))) (hy : SP E (fun u ↦ .rat (y u))) :
    SP E (fun u ↦ .bit (decide (Joins (l u) (x u) (y u)))) := by
  have h₁ := hl.fst.snd.fst
  have h₂ := hl.fst.snd.snd
  exact (((h₁.sameName hx).conj (h₂.sameName hy)).disj
    ((h₁.sameName hy).conj (h₂.sameName hx))).iff fun _ ↦ Iff.rfl

theorem sharedName (ht : SP E (fun u ↦ .signedTree (T u)))
    (hx : SP E (fun u ↦ .rat (x u))) (hy : SP E (fun u ↦ .rat (y u)))
    (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .bit (decide (∃ l ∈ (T u).links,
      Joins l (x u) (y u) ∧ a u ∈ l.keys))) :=
  ht.snd.existsList fun _ r hl ↦
    (hl.joinsNames (hx.pull r) (hy.pull r)).conj ((ha.pull r).nameMem hl.snd)

theorem sharedBags (ht : SP E (fun u ↦ .signedTree (T u)))
    (hb : SP E (fun u ↦ .signedBag (b u))) (hc : SP E (fun u ↦ .signedBag (c u))) :
    SP E (fun u ↦ .bit (decide (Shared (T u) (b u) (c u)))) := by
  let P (u : Ω) i j := (b u).label i = (c u).label j →
    ∃ l ∈ (T u).links, Joins l (b u).id (c u).id ∧ (b u).label i ∈ l.keys
  have h : SP E (fun u ↦ .bit (decide (∀ i j, P u i j))) := by
    have hx := hb.snd.fst.fst
    have hy := hc.snd.fst.fst
    refine hx.len.all fun D r hi ↦ ?_
    have ha := (hx.pull r).entry hi
    refine (hy.len.pull r).all fun F k hj ↦ ?_
    have h₁ := ha.pull k
    have h₂ := (hy.pull (k.trans r)).entry hj
    exact (h₁.sameName h₂).imp ((ht.pull (k.trans r)).sharedName
      (hb.fst.fst.pull (k.trans r)) (hc.fst.fst.pull (k.trans r)) h₁)
  exact ((hb.fst.fst.sameName hc.fst.fst).neg.imp h).iff fun _ ↦ shared_iff ..

theorem allShared (ht : SP E (fun u ↦ .signedTree (T u))) :
    SP E (fun u ↦ .bit (decide (∀ b ∈ (T u).bags, ∀ c ∈ (T u).bags, Shared (T u) b c))) :=
  ht.fst.forallList fun _ l hb ↦ (ht.fst.pull l).forallList fun _ r hc ↦
    (ht.pull (r.trans l)).sharedBags (hb.pull r) hc

theorem distinctBags (ht : SP E (fun u ↦ .signedTree (T u))) :
    SP E (fun u ↦ .bit (decide (((T u).bags.map Bag.id).Nodup))) := by
  have hn := ht.fst.listMap (B := fun _ ↦ ℕ) (f := fun _ ↦ Bag.id)
    (d := fun _ j ↦ .rat j) fun _ _ hb ↦ hb.fst.fst
  exact hn.nodupNames

theorem distinctLinks (ht : SP E (fun u ↦ .signedTree (T u))) :
    SP E (fun u ↦ .bit (decide (((T u).links.map Link.id).Nodup))) := by
  have hn := ht.snd.listMap (B := fun _ ↦ ℕ) (f := fun _ ↦ Link.id)
    (d := fun _ j ↦ .rat j) fun _ _ hl ↦ hl.fst.fst
  exact hn.nodupNames

end GroupSFM.Machine.Run
end GroupOptimization
