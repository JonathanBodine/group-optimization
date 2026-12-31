import GeneralDeltaChallenges.PathTwig

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset
open scoped Classical

variable {r d : ℕ}

theorem grow_sub (x y : Bits r) (d : ℕ) : grow (x-y) d = grow x d - grow y d := by
  funext i
  cases i using Fin.addCases <;> simp [grow]

theorem cut_grow (x : Bits r) (d : ℕ) : cut (grow x d) = x := by
  funext i
  exact Fin.append_left ..

theorem grow_supported (x : Bits r) (d : ℕ) : supported (old r d) (grow x d) := by
  intro i hi
  cases i using Fin.addCases with
  | left i => exact (hi (mem_image_of_mem _ (mem_univ i))).elim
  | right i => exact Fin.append_right ..

private theorem separate (i : Fin r) (k : Fin d) : i.castAdd d ≠ k.natAdd r := by
  intro h
  have eq : i.val = r + k.val := congrArg Fin.val h
  omega

theorem keep_old (x : Bits (r+d)) : keep (old r d) x = grow (cut x) d := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have mem : i.castAdd d ∈ old r d := mem_image_of_mem _ (mem_univ i)
    simp [keep,mem,grow,cut]
  | right k =>
    have off : k.natAdd r ∉ old r d := by
      intro h
      obtain ⟨i,_,eq⟩ := mem_image.mp h
      exact separate i k eq
    simp [keep,off,grow]

private theorem grow_one (i : Fin r) (d : ℕ) :
    grow (oneBit i) d = oneBit (i.castAdd d) := by
  funext j
  cases j using Fin.addCases with
  | left j => simp [oneBit,grow]
  | right j => simp [oneBit,grow,Ne.symm (separate i j)]

theorem grow_ok : Grow := by
  intro r d X shape v mem
  let f := fun x : Bits r ↦ grow x d
  let g := fun i : Fin d ↦ grow (v i) d + oneBit (i.natAdd r)
  let Z := X.image f ∪ univ.image g
  have left (x) (hx : x ∈ X) : grow x d ∈ Z :=
    mem_union_left _ (mem_image_of_mem f hx)
  have right (i) : g i ∈ Z :=
    mem_union_right _ (mem_image_of_mem g (mem_univ i))
  refine ⟨Z,⟨?_,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,left,right⟩
  · have zero : grow (0 : Bits r) d = 0 := by
      funext i
      cases i using Fin.addCases <;> simp [grow]
    rw [← zero]
    exact left _ shape.root
  · intro i _
    cases i using Fin.addCases with
    | left i =>
      obtain ⟨a,ha,b,hb,eq⟩ := shape.steps i (mem_univ i)
      exact ⟨_,left a ha,_,left b hb,by rw [← grow_sub,eq,grow_one]⟩
    | right i =>
      exact ⟨_,left _ (mem i),_,right i,add_sub_cancel_left ..⟩
  · have bound : Z.card ≤ X.card + (univ : Finset (Fin d)).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have size := shape.size
    simp only [card_univ,Fintype.card_fin] at bound size ⊢
    omega

end GroupOptimization.GeneralDeltaIP.PathCube
