import GroupOptimization.Recognition.Tree

/-!
# The supplementary records of a signed tree

A graph is followed by its signed matrix, and a matrix by its
parallel-class numbers. The cursor in this stream is determined by
the display of the current bag, in list order.
-/

namespace GroupOptimization.Recognition

open StarRefinement LaminarTrees

variable {e : ℕ}

def readBlock (e : ℕ) (x : List ℤ) : Block e :=
  ⟨count x 0, readMatrix (count x 0) e (x.drop 1)⟩

def readExtra : (d : Display e) → List ℤ → Supplement d
  | .graphic .., x => readBlock e x
  | .cographic .., x => readBlock e x
  | .matrix .., x => endpoint 9 e x

def skipExtra (x : List ℤ) (b : Bag) :=
  x.drop (encodeExtra b.rep (readExtra b.rep x)).length

def afterExtras (bs : List Bag) (j : ℕ) (x : List ℤ) :=
  (bs.take j).foldl skipExtra x

def supplements (T : SumTree) (x : List ℤ) : Output :=
  ⟨T, fun i ↦ readExtra (T.bags.get i).rep (afterExtras T.bags i.val x)⟩

def parse (x : List ℤ) := supplements (tree x) (afterTree x)

theorem block_round (B : Block e) (h : 0 < e) (x : List ℤ) :
    readBlock e (pack ((B.rows : ℚ) :: TreePaths.entries B.matrix) ++ x) = B := by
  have hn : pack ((B.rows : ℚ) :: TreePaths.entries B.matrix) ++ x =
      (B.rows : ℤ) :: (pack (TreePaths.entries B.matrix) ++ x) := by simp [pack]
  have hc : count ((B.rows : ℤ) :: (pack (TreePaths.entries B.matrix) ++ x)) 0 = B.rows := by
    rw [count, show name _ 0 = B.rows by rfl, min_eq_left]
    have hb := rows_bound B.matrix h
    rw [List.length_cons, List.length_append]
    omega
  rw [hn, readBlock, hc]
  simp only [List.drop_succ_cons, List.drop_zero, matrix_entries]

theorem extra_round (d : Display e) (s : Supplement d) (h : 0 < e) (x : List ℤ) :
    readExtra d (pack (encodeExtra d s) ++ x) = s := by
  cases d with
  | graphic _ _ => exact block_round s h x
  | cographic _ _ => exact block_round s h x
  | matrix _ _ => exact endpoint_round (v := 9) s x

theorem skip_round (b : Bag) (s : Supplement b.rep) (h : 0 < b.edges) (x : List ℤ) :
    skipExtra (pack (encodeExtra b.rep s) ++ x) b = x := by
  rw [skipExtra, extra_round _ _ h]
  exact List.drop_left' (by simp [pack])

theorem afterExtras_succ {bs : List Bag} {j : ℕ} (hj : j < bs.length) (x : List ℤ) :
    afterExtras bs (j+1) x = skipExtra (afterExtras bs j x) bs[j] := by
  rw [afterExtras, List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

def extraRows (o : Output) :=
  List.ofFn fun i ↦ encodeExtra (o.tree.bags.get i).rep (o.extra i)

theorem extra_split (o : Output) (i : Fin o.tree.bags.length) :
    pack (((extraRows o).drop i.val).flatten) =
      pack (encodeExtra (o.tree.bags.get i).rep (o.extra i)) ++
      pack (((extraRows o).drop (i.val+1)).flatten) := by
  have hi : i.val < (extraRows o).length := by simp [extraRows]
  rw [List.drop_eq_getElem_cons hi]
  simp [pack, extraRows]

theorem afterExtras_correct (o : Output) (h : ∀ b ∈ o.tree.bags, 0 < b.edges)
    (j : ℕ) (hj : j ≤ o.tree.bags.length) :
    afterExtras o.tree.bags j (pack (extraRows o).flatten) =
      pack (((extraRows o).drop j).flatten) := by
  induction j with
  | zero => simp [afterExtras]
  | succ j ih =>
    have hl := Nat.lt_of_succ_le hj
    rw [afterExtras_succ hl, ih hl.le, extra_split o ⟨j, hl⟩]
    exact skip_round _ _ (h _ (List.getElem_mem _)) _

theorem supplements_round (o : Output) (h : ∀ b ∈ o.tree.bags, 0 < b.edges) :
    supplements o.tree (pack (extraRows o).flatten) = o := by
  refine congrArg (Output.mk o.tree) ?_
  funext i
  rw [afterExtras_correct o h _ i.isLt.le, extra_split o i]
  exact extra_round _ _ (h _ (List.get_mem ..)) _

theorem parse_round {k n : ℕ} {A : Polyhedra.Mat ℤ k n} (hp : 1 ≤ n) (o : Output)
    (h : o.Correct A) : parse (pack (o.encode n).2) = o := by
  obtain ⟨_, _, hd⟩ := h.2.2.1
  have he : pack (o.encode n).2 = pack (o.tree.encode n) ++ pack (extraRows o).flatten :=
    List.map_append
  obtain ⟨ht, hs⟩ := tree_round hp o.tree hd.1 (pack (extraRows o).flatten)
  rw [parse, he, ht, hs]
  exact supplements_round o (fun _ hb ↦ columns_pos hp hd.1 hb)

end GroupOptimization.Recognition
