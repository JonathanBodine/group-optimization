module

public import Challenges.DeltaModularIP.Shared.Matroids

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.SignedSumTrees

open GroupSFM.Machine
open scoped Classical

/-- B.19, composition. The exposed labels of a replacement are all its labels except
those matched internally. -/
def exposed (bs : List Bag) (ls : List Link) : Set ℕ :=
  {a | ∃ b ∈ bs, a ∈ b.labels} \ {a | ∃ l ∈ ls, a ∈ l.D}

/-- B.19, composition. Match on the internal separators and retain the exposed values. -/
def traceOn {R : Type} [CommRing R] (bs : List Bag) (D : Set ℕ) (x : ℕ → R) : Prop :=
  ∃ y : ℕ → R, Set.EqOn y x D ∧ ∀ b ∈ bs, b.Allows y

/-- B.19, composition. Reroute the old links to the bags holding their copies,
preserving the boundary relation over both rings. Unaffected bags are identical. -/
def Replacement (n : ℕ) (S U : SignedTree) (old new : List Bag) (lost added : List Link) :
    Prop :=
  let reroute := fun i j ↦ if i ∈ old.map Bag.id then j ∈ new.map Bag.id else i = j
  let boundary := exposed old lost
  U.Labelled n ∧ (∀ b ∈ new, TU b.A) ∧
  (∃ keep, S.bags.Perm (old ++ keep) ∧ U.bags.Perm (new ++ keep)) ∧
  (∃ ls ks, S.links.Perm (lost ++ ls) ∧ U.links.Perm (added ++ ks) ∧
    List.Forall₂ (fun l k ↦ l.id = k.id ∧ l.keys = k.keys ∧
      reroute l.left k.left ∧ reroute l.right k.right) ls ks) ∧
  boundary = exposed new added ∧
  (∀ x : ℕ → ℤ, traceOn old boundary x ↔ traceOn new boundary x) ∧
  ∀ x : ℕ → ZMod 2, traceOn old boundary x ↔ traceOn new boundary x

variable {n : ℕ}

/-- B.19 and B.21. A graph is given by its vertex count and the two arrays of
endpoints in edge order. -/
def graphInput {v : ℕ} (a c : Fin n → Fin v) : Value :=
  .pair (.idx v) (.pair (.vec n fun i ↦ .idx (a i).val) (.vec n fun i ↦ .idx (c i).val))

/-- Lemma B.19. Bag ID, matrix, labels with sign bits, and the three numbered
displays in the order of Theorem 6.4. -/
def Bag.encode (b : Bag) : Value :=
  let display := match b.kind with
    | .graphic _ G => Value.pair (.idx 1) (graphInput G.tail G.head)
    | .cographic _ H => Value.pair (.idx 2) (graphInput H.tail H.head)
    | .sporadic cls => Value.pair (.idx 3) (.vec b.cols fun i ↦ .idx (cls i).val)
  .pair (.pair (.idx b.id) (.integerMatrix b.A))
    (.pair (.vec b.cols fun i ↦ .pair (.idx (b.label i)) (.bit (b.neg i))) display)

/-- Lemma B.19. The tree data include n and the ordered separators. T is a promise. -/
def SignedTree.encode (S : SignedTree) (n : ℕ) : Value :=
  .pair (.idx n) (.pair (.ofList Bag.encode S.bags) (.ofList (fun l ↦
    .pair (.pair (.idx l.id) (.pair (.idx l.left) (.idx l.right)))
      (.ofList .idx l.keys)) S.links))

/-- Lemma B.19. Number bags and links by their positions in the input S. Real labels
stay below n and virtual labels start at n in separator order. For the output U, retain
these numbers and append fresh names in output order. Validity makes the three input
lists duplicate-free and accounts for every endpoint and every virtual occurrence. -/
def SignedTree.compactEncoding (S : SignedTree) (n : ℕ) (U : SignedTree) : Value :=
  let index := fun (old new : List ℕ) ↦ (old ++ new.filter (fun i ↦ i ∉ old)).idxOf
  let bag := index (S.bags.map Bag.id) (U.bags.map Bag.id)
  let link := index (S.links.map Link.id) (U.links.map Link.id)
  let key := index (S.links.flatMap Link.keys) (U.links.flatMap Link.keys)
  let label := fun a ↦ if a < n then a else n + key a
  let bags := U.bags.map fun b ↦ { b with id := bag b.id, label := label ∘ b.label }
  let links := U.links.map fun l ↦
    { id := link l.id, left := bag l.left, right := bag l.right, keys := l.keys.map label : Link }
  SignedTree.encode ⟨bags, links⟩ n

/-- B.19. Each endpoint is below its graph's vertex count. Renaming leaves this size unchanged. -/
def SignedTree.inputSize (S : SignedTree) (n : ℕ) : ℕ :=
  n + S.bags.length + S.links.length + (S.links.flatMap Link.keys).length +
    (S.bags.map fun b ↦ b.rows + b.cols + match b.kind with
      | .graphic v _ | .cographic v _ => v
      | .sporadic _ => 0).sum

end GroupOptimization.DeltaModularIP.SignedSumTrees
