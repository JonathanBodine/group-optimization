import GroupOptimization.Recognition.Extras
import GroupOptimization.Recognition.TreeProgram

/-!
# Reading supplementary records in the arithmetic machine

The already parsed display determines the layout and the number
of columns. A parallel-class number is at most nine. The algorithm
converts this number to an index using a constant bound.
-/

namespace GroupOptimization

open StarRefinement LaminarTrees GroupSFM.Machine

namespace Recognition

variable {e : ℕ}

def tag : Display e → ℕ
  | .graphic .. => 0
  | .cographic .. => 1
  | .matrix .. => 2

def payload : Display e → Value
  | .graphic _ G => .signedGraph G
  | .cographic _ G => .signedGraph G
  | .matrix _ A => .mat (A.map Int.cast)

theorem tagged (d : Display e) :
    Value.signedDisplay d = .pair (.idx (tag d)) (payload d) := by cases d <;> rfl

theorem afterExtras_le (bs : List Bag) (j : ℕ) (x : List ℤ) :
    (afterExtras bs j x).Sublist x := by
  suffices ∀ ys : List Bag, ∀ q, (ys.foldl skipExtra q).Sublist q by exact this _ _
  intro ys
  induction ys with
  | nil => exact fun _ ↦ .refl _
  | cons b ys ih => exact fun _ ↦ (ih (skipExtra _ b)).trans (List.drop_sublist ..)

end Recognition

namespace GroupSFM.Machine.Run

open Recognition

variable {Ω : Type*} {E : Env Ω} {x : Ω → List ℤ} {e j : Ω → ℕ}
  {d : ∀ u, Display (e u)} {b : Ω → Bag} {bs : Ω → List Bag}

theorem displayPair (hd : SP E (fun u ↦ .signedDisplay (d u))) :
    SP E (fun u ↦ .pair (.idx (tag (d u))) (payload (d u))) :=
  hd.congr fun _ ↦ tagged _

theorem readExtraData (hx : SP E (fun u ↦ .tokens (x u)))
    (he : SP E (fun u ↦ .idx (e u))) (hd : SP E (fun u ↦ .signedDisplay (d u))) :
    SP E (fun u ↦ .signedExtra (d u) (readExtra (d u) (x u))) := by
  have hg := (hx.listDrop (one E)).readMatrixZ (hx.readCount (zero E)) he
  have hm : SP E (fun u ↦ .vec (e u) fun i ↦ .idx (endpoint 9 (e u) (x u) i).val) := by
    have h := hx.readEndpoints he (v := fun _ ↦ 9) (const E 9).castQ
    refine he.vec fun D l hi ↦ ?_
    exact ((h.pull l).get (i := fun i ↦ i.2) hi).boundedIndex (const D 9)
      fun _ ↦ min_le_right ..
  refine ((hd.displayPair.fst.eq (const E 2)).ite hm hg).congr fun u ↦ ?_
  cases d u <;> rfl

theorem readExtraSize (hx : SP E (fun u ↦ .tokens (x u)))
    (he : SP E (fun u ↦ .idx (e u))) (hd : SP E (fun u ↦ .signedDisplay (d u))) :
    SP E (fun u ↦ .idx (encodeExtra (d u) (readExtra (d u) (x u))).length) := by
  have hg := ((hx.readCount (zero E)).mul he).add (one E)
  refine ((hd.displayPair.fst.eq (const E 2)).ite he hg).congr fun u ↦ ?_
  cases d u <;> simp [tag, encodeExtra, readExtra, readBlock, TreePaths.entries, IntegerTape.idArray]

theorem skipSupplement (hx : SP E (fun u ↦ .tokens (x u)))
    (hb : SP E (fun u ↦ .signedBag (b u))) :
    SP E (fun u ↦ .tokens (skipExtra (x u) (b u))) :=
  hx.listDrop (hx.readExtraSize hb.fst.snd hb.snd.snd)

theorem afterSupplements (hx : SP E (fun u ↦ .tokens (x u)))
    (hb : SP E (fun u ↦ .list .signedBag (bs u))) (hj : SP E (fun u ↦ .idx (j u)))
    (hle : ∀ u, j u ≤ (bs u).length) :
    SP E (fun u ↦ .tokens (afterExtras (bs u) (j u) (x u))) := by
  refine cursor (s := fun u i ↦ afterExtras (bs u) i (x u)) hx hj
    (fun _ ↦ by simp [afterExtras]) (fun _ _ ↦ afterExtras_le ..) ?_
  intro _ l hi h
  have ht (i : Steps j) : i.2.val < (bs i.1).length := i.2.isLt.trans_le (hle _)
  have hk := (hb.pull l).listGet (i := fun i ↦ ⟨_, ht i⟩) hi
  exact (h.skipSupplement hk).congr fun i ↦ by rw [afterExtras_succ (ht i)]; rfl

theorem readSupplements {T : Ω → SumTree} (hx : SP E (fun u ↦ .tokens (x u)))
    (ht : SP E (fun u ↦ .signedTree (T u))) :
    SP E (fun u ↦ .decomposition (supplements (T u) (x u))) := by
  have hb := ht.fst
  refine ht.both (Q := fun _ _ ↦ True) (hb.len.vec fun _ l hi ↦ ?_)
  have hk := (hb.pull l).listGet (i := fun i ↦ i.2) hi
  have h := (hx.pull l).afterSupplements (hb.pull l) hi fun i ↦ i.2.isLt.le
  exact h.readExtraData hk.fst.snd hk.snd.snd

theorem parseOutput (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .decomposition (parse (x u))) :=
  hx.afterTreeData.readSupplements hx.readTreeData

end GroupSFM.Machine.Run
end GroupOptimization
