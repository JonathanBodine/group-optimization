import GroupOptimization.Recognition.Streams
import GroupOptimization.Recognition.Columns

/-!
# Reading the tree and locating the supplements

The header counts bags and links. The two record streams need not
have fixed record widths, and each successful parse consumes exactly
the corresponding prefix of the list of tokens.
-/

namespace GroupOptimization.Recognition

open StarRefinement

def afterBags (x : List ℤ) :=
  rest readBag Bag.encode (count x 1) (x.drop 3)

def tree (x : List ℤ) : SumTree :=
  ⟨batch readBag Bag.encode (count x 1) (x.drop 3),
    batch readLink Link.encode (count x 2) (afterBags x)⟩

def afterTree (x : List ℤ) :=
  rest readLink Link.encode (count x 2) (afterBags x)

theorem tree_round {n : ℕ} (hp : 1 ≤ n) (T : SumTree) (h : T.proper n) (x : List ℤ) :
    let q := pack (T.encode n) ++ x
    tree q = T ∧ afterTree q = x := by
  let bs := pack (T.bags.flatMap Bag.encode)
  let ls := pack (T.links.flatMap Link.encode)
  let q := pack (T.encode n) ++ x
  have he : q = (n : ℤ) :: (T.bags.length : ℤ) :: (T.links.length : ℤ) ::
      (bs ++ (ls ++ x)) := by simp [q, pack, SumTree.encode, bs, ls]
  have hb : T.bags.length ≤ bs.length :=
    stream_length Bag.encode (fun b ↦ by rw [bag_size]; omega)
  have hl : T.links.length ≤ ls.length :=
    stream_length Link.encode (fun l ↦ by rw [link_size]; omega)
  have hc₁ : count q 1 = T.bags.length := by
    rw [count, show name q 1 = T.bags.length by rw [he]; rfl, min_eq_left]
    rw [he]
    simp only [List.length_append, List.length_cons]
    omega
  have hc₂ : count q 2 = T.links.length := by
    rw [count, show name q 2 = T.links.length by rw [he]; rfl, min_eq_left]
    rw [he]
    simp only [List.length_append, List.length_cons]
    omega
  have hd : q.drop 3 = bs ++ (ls ++ x) := by rw [he]; rfl
  obtain ⟨bb, br⟩ := read_stream readBag Bag.encode T.bags (ls ++ x)
    (fun b h' ↦ bag_round b (columns_pos hp h h'))
  obtain ⟨ll, lr⟩ := read_stream readLink Link.encode T.links x (fun l _ ↦ link_round l)
  change tree q = T ∧ afterTree q = x
  unfold tree afterTree afterBags
  rw [hc₁, hc₂, hd, bb, br, ll, lr]
  exact ⟨rfl, rfl⟩

end GroupOptimization.Recognition
