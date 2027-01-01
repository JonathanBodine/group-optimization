import GeneralDeltaIP.AstraWalks.Shorten
import GeneralDeltaIP.AstraWalks.Integrate
import GeneralDeltaIP.AstraWalks.Shifts

/-! # One offset per row suffices to blank a fence -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}



variable [AddCommGroup G]

theorem extend (A : State V → Prop) (h : ∀ x, A x → ¬ A (mate x)) (v : State V → G) :
    ∃ φ, Potential φ ∧ ∀ x, A x → φ x = v x := by
  let φ (x) := if A x then v x else if A (mate x) then -v (mate x) else 0
  refine ⟨φ,?_,fun x a ↦ ite_eq_left a⟩
  intro x
  by_cases a : A x
  · simp [φ,a,h x a,mate_twice]
  simp [φ,a,mate_twice]
  split <;> simp

theorem thinning : Thinning := by
  intro V G _ _ D c r n w hr hw hn F single
  obtain ⟨R,row⟩ := integrate c F.rows
  obtain ⟨C,col⟩ := integrate c F.cols
  let color (j : Fin n) (i : Fin r) :=
    R (F.contact i j).start - C (F.contact i j).start
  obtain ⟨e,b,h⟩ := monochrome (w := w) color (by simpa [Fintype.card_fun] using hn)
  obtain ⟨W,u⟩ := glue F.rows (fun i x ↦ R x - b i)
  let U (x) := if F.rows.UsesVertex x then W x else C x
  obtain ⟨φ,p,s⟩ := extend F.Uses single U
  have a (i) (x) (m : x ∈ (F.rows.paths i).verts) : φ x = R x - b i := by
    have l : F.rows.UsesVertex x := ⟨i,m⟩
    rw [s x (.inl l)]
    exact (ite_eq_left l).trans (u i x m)
  have d (j) (x) (m : x ∈ (F.cols.paths (e j)).verts) : φ x = C x - 0 := by
    rw [sub_zero]
    by_cases l : F.rows.UsesVertex x
    · obtain ⟨i,k⟩ := l
      have eq := constant ((row i).infix (F.onRow i (e j)))
        ((col (e j)).infix (F.onCol i (e j))) x (F.allCommon i _ x k m)
      have g : R x - C x = b i := eq.trans (congrFun (h j) i)
      rw [a i x k,← g,sub_sub_cancel]
    rw [s x (.inr ⟨e j,m⟩)]
    exact ite_eq_right l
  have rows (x y) (m : F.rows.arcGraph.Adj x y) : c x y + φ x - φ y = 0 := by
    obtain ⟨i,k⟩ := m
    exact follow (row i) _ (a i) k
  have cols (j x y) (m : (F.cols.paths (e j)).toDirWalk.HasArc x y) :
      c x y + φ x - φ y = 0 := follow (col (e j)) _ (d j) m
  obtain ⟨Y,t⟩ := F.trim e hr hw
  refine ⟨e,φ,Y,p,t,?_,rows,cols⟩
  rintro x y (⟨i,m⟩|⟨j,m⟩)
  · exact rows x y ⟨i,subarc (t.2.1 i) m⟩
  exact cols j x y (subarc (t.2.2.1 j) m)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns

