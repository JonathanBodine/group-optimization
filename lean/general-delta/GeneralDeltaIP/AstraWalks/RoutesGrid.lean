import GeneralDeltaIP.AstraWalks.Across

/-! # Routes in undamaged intervals of rows and columns -/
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
variable {i t : Fin r} {j k : Fin w}

theorem useCore (g : F.Support C ⊆ A) (a : Cell r w) (v : a ∈ C) :
    Crawl D A (F.recv a) (F.send a) := by
  rw [← core_start,← core_stop]
  exact crawl fun _ m ↦ g (path_mem m v v)

theorem useGap (g : F.Support C ⊆ A) (a d : Cell r w) (h : a.Next d) (e : a ≠ d)
    (v : a ∈ C) (u : d ∈ C) : Crawl D A (F.send a) (F.recv d) := by
  have l : Crawl D A (F.path a d h).start (F.path a d h).finish :=
    crawl fun _ m ↦ g (path_mem m v u)
  rwa [F.start,F.stop,ite_eq_right e,ite_eq_right e] at l

theorem along (g : F.Support C ⊆ A) (m : RunsRight i j k)
    (v : ∀ l, Between j k l → (i,l) ∈ C) :
    Crawl D A (F.send (i,j)) (F.recv (i,k)) :=
  across_interval m (fun l ↦ F.recv (i,l)) (fun l ↦ F.send (i,l)) (Crawl D A)
    Crawl.trans (fun l h _ _ ↦ useCore g _ (v l h))
    (fun l t h b p ↦ useGap g _ _ (.inr (.inl p)) p.ne (v l h) (v t b))

theorem across (g : F.row i ⊆ A) (m : RunsRight i j k) :
    Crawl D A (F.send (i,j)) (F.recv (i,k)) :=
  along g m (fun _ _ ↦ rfl)

def leads (i : Fin r) (j k : Fin w) := if i.val%2 = 0 then j ≤ k else k ≤ j

theorem horizontalWalk (g : F.row i ⊆ A) (m : leads i j k) :
    Crawl D A (F.recv (i,j)) (F.send (i,k)) := by
  have c (l : Fin w) := useCore g (i,l) rfl
  by_cases z : j = k
  · subst k; exact c _
  have u : RunsRight i j k := by
    unfold leads at m
    unfold RunsRight
    split at m <;> rename_i h <;> simp only [h,↓reduceIte] <;> omega
  exact (c _).trans ((across g u).trans (c _))

theorem descending (g : F.Support C ⊆ A) (m : i < t)
    (v : ∀ l, i ≤ l → l ≤ t → (l,j) ∈ C) :
    Crawl D A (F.send (i,j)) (F.recv (t,j)) := by
  induction h : t.val using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    let y : Fin r := ⟨n-1,by omega⟩
    have u : y.val = n-1 := rfl
    have d : Cell.Down (y,j) (t,j) := ⟨by dsimp only; omega,rfl⟩
    have b := useGap g _ _ (.inr (.inr d)) d.ne (v _ (by omega) (by omega)) (v _ (by omega) le_rfl)
    by_cases p : y = i
    · rw [p] at b; exact b
    have a := ih y.val (by omega) (t := y) (by omega)
      (fun s x z ↦ v s x (by omega)) rfl
    exact a.trans ((useCore g _ (v y (by omega) (by omega))).trans b)

theorem verticalWalk (g : F.column j ⊆ A) (m : i ≤ t) :
    Crawl D A (F.recv (i,j)) (F.send (t,j)) := by
  have c (l : Fin r) := useCore g (l,j) rfl
  rcases m.eq_or_lt with rfl|m
  · exact c _
  exact (c _).trans ((descending g m (fun _ _ _ ↦ rfl)).trans (c _))

end Mosaic

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
