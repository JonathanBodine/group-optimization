import GeneralDeltaIP.AstraWalks.AnchorTerm

/-! # Bounding early boxes without comparing permutations of visits -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}


variable {P : DirPath D} {U H : Fin N → Set V} {z : Fin N} {k : ℕ}

def visit (P : DirPath D) (A : Set V) (j : ℕ) :=
  ∃ h : j < P.verts.length, P.verts[j].1 ∈ A

def before (U : Fin N → Set V) (P : DirPath D) (k : ℕ) :=
  univ.filter fun z ↦ ∃ j < k, visit P (U z) j

def early (U : Fin N → Set V) (P : DirPath D) (L : ℕ) :=
  univ.filter fun z ↦ ∃ k, visit P (U z) k ∧ (before U P k).card ≤ L

theorem early_count (d : Pairwise fun a b ↦ Disjoint (U a) (U b))
    (P : DirPath D) (L : ℕ) : (early U P L).card ≤ L+1 := by
  let E := early U P L
  by_cases n : E.Nonempty
  · choose! k h s using fun z (p : z ∈ E) ↦ (mem_filter.mp p).2
    obtain ⟨z,u,v⟩ := exists_max_image E k n
    have sub : E ⊆ insert z (before U P (k z)) := by
      intro a i
      by_cases e : a = z
      · exact mem_insert.mpr (.inl e)
      have t : k a < k z := by
        refine lt_of_le_of_ne (v _ i) ?_
        intro eq
        have g := h _ i
        rw [eq] at g
        obtain ⟨_,y⟩ := g
        obtain ⟨_,x⟩ := h _ u
        exact Set.disjoint_left.mp (d e) y x
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,_,t,h _ i⟩))
    exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ (s _ u)))
  exact le_trans (show E.card ≤ 0 by simp [not_nonempty_iff_eq_empty.mp n]) (Nat.zero_le _)

theorem upTo {B' : Set V} (m : visit P B' k) (p : ∀ j ≤ k, ¬visit P A j) (h : ∀ x ∈ P.verts, x.1 ∉ X) :
    ∃ x : State V, x.1 ∈ B' ∧ Crawl D ((X : Set V) ∪ A)ᶜ P.start x := by
  obtain ⟨e,z⟩ := m
  have safe (j) (n : j ≤ k) :
      (P.verts[j]'(by omega)).1 ∈ ((X : Set V) ∪ A)ᶜ := fun t ↦
    t.elim (h _ (List.getElem_mem _)) (fun g ↦ p _ n ⟨_,g⟩)
  refine ⟨_,z,?_⟩
  have reach : ∀ j, ∀ n : j ≤ k, Crawl D ((X : Set V) ∪ A)ᶜ P.start (P.verts[j]'(by omega)) := by
    intro j
    induction j with
    | zero =>
      intro n
      rw [DirPath.start,DirWalk.start,List.head_eq_getElem]
      exact .refl (safe _ n)
    | succ j ih =>
      intro n
      have y := ih (by omega)
      exact ⟨y.1,y.2.tail ⟨List.isChain_iff_getElem.mp P.chain _ (by omega),safe _ n⟩⟩
  exact reach _ le_rfl

theorem late (s : z ∉ early U P L)
    (h : ∀ x ∈ P.verts, x.1 ∉ X) (d : Pairwise fun a b ↦ Disjoint (H a) (H b))
    (small : X.card ≤ L) :
    Crawl D ((X : Set V) ∪ U z)ᶜ P.start P.finish ∨
    ∃ v, v ≠ z ∧ H v ⊆ (X : Set V)ᶜ ∧ ∃ x : State V, x.1 ∈ U v ∧
      Crawl D ((X : Set V) ∪ U z)ᶜ P.start x := by
  by_cases e : ∃ k, visit P (U z) k
  · let k := Nat.find e
    have m : visit P (U z) k := Nat.find_spec e
    have b : L < (before U P k).card :=
      lt_of_not_ge fun q ↦ s (mem_filter.mpr ⟨mem_univ _,k,m,q⟩)
    obtain ⟨v,t,r⟩ := exists_mem_notMem_of_card_lt_card
      ((hits_bound _ univ X d).trans_lt (small.trans_lt b))
    obtain ⟨j,n,g⟩ := (mem_filter.mp t).2
    have avoid (i) (p : i ≤ j) : ¬visit P (U z) i := Nat.find_min e (p.trans_lt n)
    exact Or.inr ⟨v,fun eq ↦ avoid j le_rfl (eq ▸ g),
      by simpa [hits] using r,upTo g avoid h⟩
  apply Or.inl
  apply crawl
  intro x y
  rintro (v|v)
  · exact h x y v
  obtain ⟨i,z,rfl⟩ := List.mem_iff_getElem.mp y
  exact e ⟨i,z,v⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
