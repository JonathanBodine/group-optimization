import GeneralDeltaIP.SignedSnap.Values
import GeneralDeltaIP.SignedIntact.Results
import GeneralDeltaIP.SignedPacking.Results
import GeneralDeltaIP.SignedExpand.Results
import GeneralDeltaIP.SignedMatched.Results

/-! # A second application of odd path packing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem clearToExtra : ClearToExtra := by
  intro V I _ _ G C r k root S F odd apart many avoid
  obtain ⟨π,snap,conn⟩ := root.snap F
  let J := G.image π
  let T := r '' F
  rcases packing J T k with pack|⟨H,small,hit⟩
  · refine liftExtra G π k conn (matched J T k ?_ pack)
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
    exact root.complete snap hi hj (fun eq ↦ ne (congrArg r eq))
  have quiet (A) (sub : A ⊆ Hᶜ) : ¬ Odd J (T ∩ Hᶜ) A := by
    rintro ⟨x,hx,y,hy,path⟩
    exact hit A ⟨x,hx.1,y,hy.1,path⟩ (Set.disjoint_left.mpr fun _ h ↦ sub h)
  obtain ⟨B,bd,p,col,clos,bal⟩ := balancedPart J Hᶜ (T ∩ Hᶜ) Set.inter_subset_right quiet
  have size : 1 < (T ∩ Hᶜ).ncard := by
    have eq : T.ncard = F.ncard := Set.ncard_image_of_injective F root.inj
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T H
    have cost := Set.ncard_le_ncard (show T ∩ H ⊆ H from Set.inter_subset_right)
    change 1 < (T \ H).ncard
    omega
  obtain ⟨Z,inc,num⟩ := Set.exists_subset_card_eq (show 2 ≤ (T ∩ Hᶜ).ncard from size)
  obtain ⟨a,b,diff,rfl⟩ := Set.ncard_eq_two.mp num
  have atA := inc (Set.mem_insert a {b})
  have atB := inc (Set.mem_insert_of_mem a (Set.mem_singleton b))
  obtain ⟨j,hj,rfl⟩ := atA.1
  obtain ⟨l,hl,rfl⟩ := atB.1
  have ne : j ≠ l := fun eq ↦ diff (congrArg r eq)
  obtain ⟨i,x,y,path,free,dx,dy⟩ := root.intact S odd apart H small
  have off : S i ⊆ beyond C F :=
    fun _ m t ht ↦ Set.disjoint_left.mp (avoid i t ht) m
  have good (t : I) (mt : r t ∈ S i) (dis : Disjoint (C t) H) :=
    root.zero snap clos bal (show t ∉ F from fun f ↦ off mt t f (root.root t)) dis
      hj hl ne (col.1 atA) (col.1 atB) bd (col.2.1 _ atA)
  obtain ⟨xb,x0⟩ := good x path.left dx
  obtain ⟨yb,y0⟩ := good y path.right dy
  have pth := snap.path path off
  have val := bal.value pth (clos _ xb _ yb _ _ pth (fun _ m ↦ Set.disjoint_left.mp free m))
  rw [x0,y0,zero_add] at val
  exact (one_ne_zero val).elim

end GroupOptimization.GeneralDeltaIP.Signed
