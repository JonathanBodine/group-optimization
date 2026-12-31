import GeneralDeltaChallenges.RouteCut
import GeneralDeltaIP.SignedEars.Basic
import GeneralDeltaIP.SignedColor.Results

/-! # First hits of separators and branches that avoid the separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

theorem Cut.right (cut : Cut G A B) {a : ZMod 2} (e : G.adj x y a)
    (hx : x ∉ A) : y ∈ B := by
  by_contra out
  exact hx (cut.edge (G.symm e) ((cut.cover _).resolve_right out) out)

theorem Cut.flip (cut : Cut G A B) : Cut G B A :=
  ⟨fun x ↦ (cut.cover x).symm,fun _ _ _ edge _ na ↦ cut.right edge na⟩

theorem Cut.first (cut : Cut G A B) (link : Joined G S x y) (start : x ∈ B) (stop : y ∈ A) :
    ∃ v ∈ A ∩ B, Joined (mask G B) (S ∩ B) x v := by
  have step : y ∈ B ∧ Joined (mask G B) (S ∩ B) x y ∨
      ∃ v ∈ A ∩ B, Joined (mask G B) (S ∩ B) x v := by
    have hx := link.left
    have trace := link.reaches
    clear link stop
    induction trace with
    | refl => exact .inl ⟨start,Signed.Joined.refl ⟨hx,start⟩⟩
    | @tail u v _ edge ih =>
      rcases ih with ⟨hu,h⟩|done
      · by_cases ha : u ∈ A
        · exact .inr ⟨u,⟨ha,hu⟩,h⟩
        obtain ⟨⟨a,e⟩,mem⟩ := edge
        have hv := cut.right e ha
        exact .inl ⟨hv,h.extend (b := a) ⟨e,hu,hv⟩ ⟨mem,hv⟩⟩
      exact .inr done
  exact step.elim (fun h ↦ ⟨y,⟨stop,h.1⟩,h.2⟩) id

theorem Encloses.cross (enc : Encloses G C Z A B) (ready : Ready G C Z) (i : I) :
    (C i ∩ B).Nonempty := by
  obtain ⟨cut,sub,j,miss⟩ := enc
  have out {x} (hx : x ∈ C j) : x ∉ A := fun ha ↦ Set.disjoint_left.mp miss hx ha
  by_cases eq : j = i
  · subst i
    obtain ⟨x,hx⟩ := ready.active j
    exact ⟨x,hx,(cut.cover x).resolve_left (out hx)⟩
  obtain ⟨_,x,hx,y,hy,e⟩ := ready.link j (miss.mono_right sub) i eq
  exact ⟨y,hy,cut.right e (out hx)⟩

theorem Ready.reach (ready : Ready G C Z) (enc : Encloses G C Z A B)
    (i : I) (hit : (C i ∩ A).Nonempty) (x : V) (hx : x ∈ C i ∩ B) :
    ∃ z ∈ A ∩ B, Joined (mask G B) (C i ∩ B) x z := by
  rcases ready.branch i with connected|meets
  · obtain ⟨y,hy,mem⟩ := hit
    exact enc.1.first (connected x hx.1 y hy) hx.2 mem
  obtain ⟨z,hz,path⟩ := meets x hx.1
  exact enc.1.first path hx.2 (enc.2.1 hz)

theorem Encloses.avoids (enc : Encloses G C Z A B) (ready : Ready G C Z) {i : I}
    (no : Disjoint (C i ∩ B) (A ∩ B)) : Disjoint (C i) A := by
  by_contra bad
  obtain ⟨x,hx⟩ := enc.cross ready i
  obtain ⟨z,hz,path⟩ := ready.reach enc i (Set.not_disjoint_iff.mp bad) x hx
  exact Set.disjoint_left.mp no path.right hz

theorem Cut.extend (cut : Cut G A B) (next : Cut (mask G B) X Y) :
    Cut G (A ∪ X) (B ∩ Y) := by
  refine ⟨?_,?_⟩
  · intro x
    rcases cut.cover x with h|h
    · exact .inl (.inl h)
    exact (next.cover x).imp Or.inr (fun hy ↦ ⟨h,hy⟩)
  intro x y b edge _ notin
  by_cases ha : y ∈ A
  · exact .inl ha
  have by' := (cut.cover _).resolve_left ha
  have ny : x ∉ Y := fun h ↦ notin ⟨cut.right (G.symm edge) ha,h⟩
  exact .inr (next.edge (b := b) ⟨edge,cut.right (G.symm edge) ha,by'⟩
    ((next.cover x).resolve_right ny) ny)

end GroupOptimization.GeneralDeltaIP.Routing
