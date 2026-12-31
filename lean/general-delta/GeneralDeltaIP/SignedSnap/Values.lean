import GeneralDeltaIP.SignedSnap.Through
import GeneralDeltaIP.SignedTwins.Results

/-! # Where every surviving root must have value zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem Rooted.zero {H : Set V} {p : V → ZMod 2}
    (h : Rooted G C r) (snap : Snap C r F π)
    (clos : Closed (G.image π) Hᶜ B) (bal : Balanced (G.image π) B p)
    (hi : i ∉ F) (dis : Disjoint (C i) H) (hj : j ∈ F) (hl : l ∈ F)
    (ne : j ≠ l) (jb : r j ∈ B) (lb : r l ∈ B)
    (bd : B ⊆ Hᶜ) (nz : p (r j) = 0) : r i ∈ B ∧ p (r i) = 0 := by
  have sub : C i ⊆ Hᶜ := fun _ m ↦ Set.disjoint_left.mp dis m
  obtain ⟨S,sc,hit,⟨x,hx,start⟩,way⟩ := h.through snap hi hj hl ne
  have ss : S ⊆ B := (Set.subset_insert _ _).trans <| (Set.subset_insert _ _).trans <|
    clos _ jb _ lb _ _ way (Set.insert_subset (bd jb) (Set.insert_subset (bd lb) (sc.trans sub)))
  have ib := ss hit
  have xb := ss hx
  have px := bal _ jb _ xb _ start
  rw [nz,zero_add] at px
  obtain ⟨a,R,rc,path⟩ := h.tree i _ (sc hx) _ (h.root i)
  have moved := snap.path (path.sub (H := G) (fun _ _ _ edge ↦ edge.1)) (rc.trans (h.out hi))
  have value := bal.value moved (clos _ xb _ ib _ _ moved (rc.trans sub))
  rw [path.clean_gain,← px,zero_add] at value
  exact ⟨ib,value.symm⟩

end GroupOptimization.GeneralDeltaIP.Signed
