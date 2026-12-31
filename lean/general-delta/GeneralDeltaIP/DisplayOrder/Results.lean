import GeneralDeltaIP.DisplayOrder.Separate
import GeneralDeltaIP.Binary.CutOrder
import GeneralDeltaIP.Triangular.Pairing

/-! # Two independent bits suffice at every branch

Choose a lift of each projected word and record the two differences
between the first two marker coordinates and the third. Equal records
put two words in the same coset of the supported section.
-/

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open GroupConstrainedIP Binary Function
open scoped Classical

variable {n r b k : ℕ} {S : SignedTree n b k} {A : Matrix (Fin r) (Fin n) ℤ}

private theorem count (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (D : Set (Fin n))
    (color : project U D → Fin 2 → ZMod 2)
    (same : ∀ x y, color x = color y → x.val - y.val ∈ sectionSpace U D) :
    cutOrder U D ≤ 2 := by
  let base := invFun color
  have matchColor (x) : color x = color (base (color x)) :=
    (invFun_eq ⟨x,rfl⟩).symm
  let pack : project U D → (Fin 2 → ZMod 2) × ↥(sectionSpace U D) := fun x ↦
    (color x,⟨x.val - (base (color x)).val,same _ _ (matchColor x)⟩)
  have injective : Injective pack := by
    intro x y eq
    have col : color x = color y := congrArg Prod.fst eq
    have val : x.val - (base (color x)).val = y.val - (base (color y)).val :=
      congrArg Subtype.val (congrArg Prod.snd eq)
    rw [col] at val
    exact Subtype.ext (sub_left_inj.mp val)
  have card := Fintype.card_le_of_injective pack injective
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(sectionSpace U D)),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(project U D)),
    ZMod.card,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    ← cutOrder_add_finrank_sectionSpace] at card
  omega

private def bits (v : Fin 3 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun i ↦ v i.castSucc - v 2

private theorem flat {u v : Fin 3 → ZMod 2} (eq : bits u = bits v) (i : Fin 3) :
    (u-v) i = (u-v) 2 := by
  have left : u 0 - u 2 = v 0 - v 2 := congrFun eq 0
  have right : u 1 - u 2 = v 1 - v 2 := congrFun eq 1
  simp only [Pi.sub_apply]
  fin_cases i
  · exact sub_eq_sub_iff_sub_eq_sub.mp left
  · exact sub_eq_sub_iff_sub_eq_sub.mp right
  · rfl

theorem width : Width := by
  intro r n b k A S home model own j
  let U := dual (rowSpace A)
  let D : Set (Fin n) := ↑(branch S home j)
  have represented (x) : x ∈ U ↔ BinaryProjection S x :=
    Triangular.cycle_iff.trans (model.2.2 x).symm
  choose x mem eq using fun w : project U D ↦ mem_project.mp w.property
  choose t traced using fun w ↦ (represented _).mp (mem w)
  rw [← cutOrder_dual]
  apply count U D (fun w ↦ bits (t w j))
  intro a b same
  have tr := Traces.sub (show Traces S (x a) (t a) from traced a) (traced b)
  have inside : D.indicator (x a - x b) ∈ U :=
    (represented _).mpr (tr.restrict model.1 own j (flat same))
  refine mem_sectionSpace.mpr ⟨_,inside,?_,?_⟩
  · exact funext fun i ↦ Set.indicator_of_notMem i.property _
  rw [← eq a,← eq b,← map_sub]
  exact funext fun i ↦ Set.indicator_of_mem i.property _

end GroupOptimization.GeneralDeltaIP.DisplayTree
