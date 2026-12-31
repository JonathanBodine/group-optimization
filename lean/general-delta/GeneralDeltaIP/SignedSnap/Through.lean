import GeneralDeltaIP.SignedSnap.Basic

/-! # A surviving branch root is on a zero path between contracted terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem Rooted.through (h : Rooted G C r) (snap : Snap C r F π)
    (hi : i ∉ F) (hj : j ∈ F) (hl : l ∈ F) (ne : j ≠ l) :
    ∃ S ⊆ C i, r i ∈ S ∧ (∃ x ∈ S, (G.image π).adj (r j) x 0) ∧
      Path (G.image π) (r j) (r l) 0 (insert (r j) (insert (r l) S)) := by
  have ij : i ≠ j := fun eq ↦ hi (eq.symm ▸ hj)
  have il : i ≠ l := fun eq ↦ hi (eq.symm ▸ hl)
  obtain ⟨x,y,S,path,sub,hit,⟨a,ha,incoming⟩,b,hb,outgoing⟩ := h.cross i j l ij il ne
  have off := sub.trans (h.out hi)
  have out (t) (ht : t ∈ F) : r t ∉ S := fun m ↦ off m t ht (h.root t)
  have start : (G.image π).adj (r j) x 0 :=
    ⟨fun eq ↦ out j hj (eq.symm ▸ path.left),a,x,snap.1 _ hj _ ha,snap.2 x (off path.left),incoming⟩
  have endEdge : (G.image π).adj y (r l) 0 :=
    ⟨fun eq ↦ out l hl (eq ▸ path.right),y,b,snap.2 y (off path.right),snap.1 _ hl _ hb,outgoing⟩
  have middle := snap.path path off
  have last := (Path.step ((G.image π).symm endEdge) (out l hl) middle.reverse).reverse
  have dis : r j ∉ insert (r l) S := fun m ↦ m.elim (h.inj.ne ne) (out _ hj)
  exact ⟨S,sub,hit,⟨x,path.left,start⟩,by simpa using Path.step start dis last⟩

theorem Balanced.value {p : V → ZMod 2} (bal : Balanced G B p)
    (path : Path G x y b S) (sub : S ⊆ B) : b = p x + p y :=
  (show Path (G.fixed p) x y b S from path.transfer
    fun _ a _ c _ edge ↦ ⟨edge,bal _ (sub a) _ (sub c) _ edge⟩).fixed

end GroupOptimization.GeneralDeltaIP.Signed
