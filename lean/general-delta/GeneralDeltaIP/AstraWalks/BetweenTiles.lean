import GeneralDeltaIP.AstraWalks.Spoils

/-! # Both halves of a passage through an undamaged contact -/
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


namespace Mosaic

theorem throughOn (m : F.On a d x) (l : ∀ u ∈ (F.core a).verts, u.1 ∈ A)
    (r : ∀ u ∈ (F.core d).verts, u.1 ∈ A)
    (t : ∀ u ∈ (F.path a d m.step).verts, u.1 ∈ A) :
    Crawl D A (F.recv a) x ∧ Crawl D A x (F.send d) := by
  have g := crawl_from t m.tag
  have k := crawl_to t m.tag
  rw [F.start] at g
  rw [F.stop] at k
  by_cases e : a = d
  · exact ⟨by rwa [ite_eq_left e] at g,by rwa [ite_eq_left e] at k⟩
  rw [ite_eq_right e] at g k
  have v := crawl l
  have h := crawl r
  rw [core_start,core_stop] at v h
  exact ⟨v.trans g,k.trans h⟩

theorem throughCells (m : F.On a d x)
    (l : a ∈ C) (r : d ∈ C) (t : F.Support C ⊆ A) :
    Crawl D A (F.recv a) x ∧ Crawl D A x (F.send d) :=
  throughOn m (fun _ i ↦ t (path_mem i l l)) (fun _ i ↦ t (path_mem i r r))
    (fun _ i ↦ t (path_mem i l r))

theorem firsts_mem {H : Type} {i : Cell r w → H} {j : H} (m : F.On a d x) (e : i a = j) :
    x.1 ∈ F.firsts i j := ⟨a,d,x,m,rfl,e⟩

theorem firsts_clear {C : Set (Cell r w)}
    (p : ∀ u ∈ C, F.firsts Prod.fst u.1 ⊆ A ∨ F.firsts Prod.snd u.2 ⊆ A) :
    F.Support C ⊆ A := by
  rintro _ ⟨u,k,d,_,x,m,rfl⟩
  rcases p u k with l|r <;> first | exact l (firsts_mem m rfl) | exact r (firsts_mem m rfl)

theorem firsts_row (k : Fin r) (h : F.firsts Prod.fst k ⊆ A) : F.row k ⊆ A :=
  firsts_clear fun _ p ↦ .inl ((show _ = k from p).symm ▸ h)

theorem firsts_column (k : Fin w) (h : F.firsts Prod.snd k ⊆ A) : F.column k ⊆ A :=
  firsts_clear fun _ p ↦ .inr ((show _ = k from p).symm ▸ h)

theorem Safe.region {E : Finset (Fin w)} (h : F.Safe X E a) (k : a.Next d) :
    F.Support {u | u = a ∨ u = d} ⊆ (X : Set V)ᶜ := by
  apply firsts_clear
  have := k.dist
  rintro _ (rfl|rfl) <;> rcases h with l|r <;>
    first | exact .inl (l _ (by omega) (by omega)) | exact .inr (r _ (by omega) (by omega)).1

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
