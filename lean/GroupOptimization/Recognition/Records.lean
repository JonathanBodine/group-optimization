import GroupOptimization.Recognition.Display

/-!
# Bag and link records in the StarRefinement serialization

The round-trip results hold with an arbitrary trailing token stream.
No ordering or contiguity of IDs is presumed.
-/

namespace GroupOptimization.Recognition

open StarRefinement

def readBody (id e : ℕ) (x : List ℤ) : Bag :=
  ⟨id, e, readDisplay e ((x.drop e).drop e), names e x, signs e (x.drop e)⟩

def readBag (x : List ℤ) : Bag :=
  readBody (name x 0) (count x 1) (x.drop 2)

def readLink (x : List ℤ) : Link :=
  ⟨name x 0, name x 1, name x 2, ((x.drop 4).take (count x 3)).map Int.natAbs⟩

theorem bag_fields (b : Bag) :
    b.encode = [(b.id : ℚ), (b.edges : ℚ)] ++ List.ofFn (fun i ↦ (b.label i : ℚ)) ++
      List.ofFn (fun i ↦ if b.neg i then (1 : ℚ) else 0) ++ displayRecord b.rep := by
  rcases b with ⟨i,e,d,f,g⟩
  cases d <;> rfl

theorem bag_size (b : Bag) :
    b.encode.length = 2 + b.edges + b.edges + (displayRecord b.rep).length := by
  rw [bag_fields]
  simp only [List.length_append, List.length_ofFn]
  rfl

theorem link_size (l : Link) : l.encode.length = 4 + l.keys.length := by
  rw [Link.encode, List.length_append, List.length_map]
  rfl

theorem packed_bag (b : Bag) :
    pack b.encode = (b.id : ℤ) :: (b.edges : ℤ) ::
      (pack (List.ofFn fun i ↦ (b.label i : ℚ)) ++
       pack (List.ofFn fun i ↦ if b.neg i then (1 : ℚ) else 0) ++
       pack (displayRecord b.rep)) := by
  simp only [bag_fields, pack, List.map_append, List.map_cons,
    List.cons_append, List.nil_append, Rat.num_natCast]

theorem readBody_round (b : Bag) (h : 0 < b.edges) (x : List ℤ) :
    readBody b.id b.edges
      (pack (List.ofFn fun i ↦ (b.label i : ℚ)) ++
       pack (List.ofFn fun i ↦ if b.neg i then (1 : ℚ) else 0) ++
       pack (displayRecord b.rep) ++ x) = b := by
  simp only [List.append_assoc, readBody, drop_ofFn, display_round b.rep h,
    names_ofFn, signs_ofFn]

theorem bag_round (b : Bag) (h : 0 < b.edges) (x : List ℤ) :
    readBag (pack b.encode ++ x) = b := by
  have hc : count (pack b.encode ++ x) 1 = b.edges := by
    have hn : name (pack b.encode ++ x) 1 = b.edges := by rw [packed_bag]; rfl
    rw [count, hn, min_eq_left]
    simp only [List.length_append, pack, List.length_map, bag_size]
    omega
  rw [readBag, hc, packed_bag]
  exact readBody_round b h x

theorem packed_link (l : Link) :
    pack l.encode = (l.id : ℤ) :: (l.left : ℤ) :: (l.right : ℤ) ::
      (l.keys.length : ℤ) :: l.keys.map Nat.cast := by
  simp [pack, Link.encode, Function.comp_def]

theorem link_round (l : Link) (x : List ℤ) :
    readLink (pack l.encode ++ x) = l := by
  have hc : count (pack l.encode ++ x) 3 = l.keys.length := by
    have hn : name (pack l.encode ++ x) 3 = l.keys.length := by rw [packed_link]; rfl
    rw [count, hn, min_eq_left]
    simp only [List.length_append, pack, List.length_map, link_size]
    omega
  rw [readLink, hc, packed_link]
  change Link.mk l.id l.left l.right
    (((l.keys.map Nat.cast ++ x).take l.keys.length).map Int.natAbs) = l
  rw [List.take_left' (by simp)]
  simp [Function.comp_def]

end GroupOptimization.Recognition
