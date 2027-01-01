import GeneralDeltaIP.AstraWalks.Switches

/-! # J.5. Zero-label fence from a rooted wall -/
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


open Drum

theorem sectorCore [Fintype V] [AddCommGroup G] [Fintype G]
    (g l p m s M c n r w q : ℕ) (eg : g = Fintype.card G) (hg : 2 ≤ g)
    (ep : p = budget g m) (em : M = pieces g m) (ec : c = 10*rules g*M+10)
    (en : n = w*g^(2*r))
    (large : 2*(m+1) ≤ l) (hl : 3 ≤ l) (hp : p < s) (hm : m ≤ p)
    (hw : max (p+1) (3*l*c) ≤ w) (hr : 3*l*c + 2*l ≤ r)
    (hq : max (2*s+2*l+1) (2*l+(10*M+10)*max (r+1+2*l) (n+2*l)) ≤ q)
    (fam : Family f γ Ω (s-1)) (N : Named f D) (U : LinkageWall.WallSubdivision D q)
    (sheet : ∀ x, wallState U x → ¬wallState U (mate x)) (root : Rooted U Ω s) :
    ∃ (φ : State V → G) (F : Mosaic D r w) (pos : 0 < r) (B : Fin c → Box r w),
      Potential φ ∧ (∀ x y, F.Arc x y → wallArc U x y) ∧ F.Blank (N.cost (shift f γ φ)) ∧
      F.nailProperty Ω l l p ∧ Separated B l l l ∧
      ∀ i, (B i).standard l l i.val ∧ Usable F pos f (B i) m := by
  have hw' : p < w := by omega
  have hr' : 2*l < r := by
    have k : 0 < 3*l*c := Nat.mul_pos (by omega) (by omega)
    omega
  have big : 2 ≤ q := by omega
  have room : 2*l+s ≤ q := by omega
  obtain ⟨Y,tube⟩ := unroll U sheet
  have ok (j : Fin 2) : Tape.Ready Y (inner q l) f γ (condition Y j) (budget g m) :=
    ready N tube big fam root room (ep ▸ hp.le) j
  obtain ⟨B,h,z⟩ := Tape.collect (m := m) g eg hg
    (show 2 ≤ rules g by unfold rules; omega) (condition Y) ok
  obtain ⟨lo,left,sel⟩ := choose_sector (r := r) (n := n) (m := 10*M+10) (M := B)
    (by omega) hl (le_of_max_le_right hq)
  obtain ⟨F,φ,e,rect,k,blank⟩ := rectangle (r := r) (w := w) (lo := lo) (left := left)
    (n := n) Y N γ (by have := sel.last;omega) sel.align (by have := sel.stop;omega)
    (by rw [en,eg])
  obtain ⟨O,sep,stan⟩ := boxes (r := r) (w := w) (τ := l) l c (by omega)
    (by omega) (le_of_max_le_right hw)
  have rpos : 0 < r := by omega
  refine ⟨φ,F,rpos,O,k,fun _ _ v ↦ tube.arc (rect.arc v),blank,
    nail N tube fam root rect big (by omega) hp hw' hr',sep,?_⟩
  exact fun i ↦ ⟨stan i,usable N γ tube sel rect large (by omega) rpos big (sep.1 i) z⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
