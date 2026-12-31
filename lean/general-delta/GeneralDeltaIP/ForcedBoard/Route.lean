import GeneralDeltaIP.ForcedBoard.Exterior
import GeneralDeltaIP.TrimRequest.Results

/-! # Rerouting and trimming symmetric requests to their home segments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

open Tracks

namespace Homes

variable {J : Fin t → List (State V)} {F : Fin t → Finset (State V)}

theorem reroute (light : PhysicalLight f R b 3 z B)
    (parts : Segments f R A b n J F) (linked : Linked f R A) (i : Fin t) :
    ∃ P : Linkage (inside f R) n, P.starts ⊆ F i ∧ P.ends ⊆ (F i).image mate ∧
      (crowded P J z).card ≤ B n := by
  have sh := parts.sheet.shrink ((parts.onPath i).trans (on_segment J i))
  have size : n ≤ ((F i).image mate).card := by
    rw [← sh.opposite.card_sites,same_sites,sh.card_sites]
    exact parts.size i
  have req := linked _ _ sh sh.opposite (parts.marks i)
    (by rw [same_sites]; exact parts.marks i) n (parts.size i) size
  exact light _ le_rfl (inside_display _ _) J parts.paths parts.safe _ _ sh req

theorem selected (parts : Segments f R A b n J F)
    (robust : Robust f R A d) (small : b < d)
    (e : Fin r ↪ Fin t) (i : Fin r) (size : k + r*z ≤ n)
    (P : Linkage (inside f R) n) (hs : P.starts ⊆ F (e i)) (ht : P.ends ⊆ (F (e i)).image mate)
    (few : ∀ j, i ≠ j → e j ∉ crowded P J z) :
    ∃ T ⊆ (J (e i)).toFinset, Entry f R b 8 T ∧
        Joins (exterior (inside f R) (forward (J ∘ e))) T (T.image mate) k := by
  have light (j) (ne : i ≠ j) : j ∉ crowded P (J ∘ e) z := fun h ↦
    few j ne (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  obtain ⟨g,avoid⟩ := spare P (J ∘ e) i light size
  have home := parts.onPath (e i)
  have anc := marked_anchors robust small (parts.marks (e i)) hs ht
  obtain ⟨l,r'⟩ := pick_ends P g
  apply trimRequest f R b k _ _ (parts.sheet.shrink (forward_select _ e))
    (on_segment (J ∘ e) i) (pick P g) (l.trans (hs.trans home))
    (r'.trans (ht.trans (image_mono _ home))) (anc.pick g)
  · exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl
  exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl

end Homes

end GroupOptimization.GeneralDeltaIP.Flow
