import GeneralDeltaIP.AstraWalks.Clan
import GeneralDeltaIP.AstraWalks.Spoils

/-! # A simultaneous choice of marks and useful pieces after damage -/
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

variable [AddCommGroup G] {E : Set I} {g g' : G}

namespace Tape
open Mosaic
variable {U : Set (Cell r w)} {c : Above V G → Prop} {L : DirPath (cover f γ)}
  {t j k : ℕ}


def Touch (F : Mosaic D r w) (U : Set (Cell r w)) (M : Finset (Tag r w))
    (X : Finset V) (extra : Finset (Fin w)) (x : State V) :=
  ∃ a d y, F.On a d y ∧ y.1 = x.1 ∧ a ∈ U ∧ d ∈ U ∧ F.tag a d y ∈ M ∧ F.Safe X extra a

def Extract (F : Mosaic D r w) (U : Set (Cell r w)) (M : Finset (Tag r w))
    (f : I → Dart V) (γ : I → G) (c : Above V G → Prop) (m : ℕ) :=
  ∀ Z ⊆ U, (∀ z ∈ M, z.1 ∉ Z) → ∀ X : Finset V, X.card ≤ m →
    ∀ extra : Finset (Fin w), extra.card ≤ X.card →
      ∃ x y g t, Touch F U M X extra x ∧ Touch F U M X extra y ∧ c (x,t) ∧ ¬c (y,t+g) ∧
        Journey f γ Set.univ ((X : Set V) ∪ F.Support Z)ᶜ x y g

variable [Fintype V] [Fintype G]

theorem collect (g : ℕ) (eq : g = Fintype.card G) (hg : 2 ≤ g) (ht : t ≤ rules g)
    (C : Fin t → Above V G → Prop)
    (h : ∀ i, Ready F U f γ (C i) (budget g m)) :
    ∃ M : Finset (Tag r w), M.card ≤ 2*t*pieces g m ∧ ∀ i, Extract F U M f γ (C i) m := by
  subst g
  choose K Q using fun i ↦ clan (h i)
  obtain ⟨M,η,z⟩ := marking hg ht (data F U f γ) K
  refine ⟨M,z.count,?_⟩
  intro i Z sub away X size extra bound
  obtain ⟨S,s,b⟩ := F.spoils X extra bound
  obtain ⟨k,p,d⟩ := z.escapes i X S (by
    calc
      _ ≤ m*(2*Fintype.card G)+2646*m^2 := by
        apply Nat.add_le_add (Nat.mul_le_mul_right _ size)
        exact s.trans (by gcongr)
      _ < pieces (Fintype.card G) m := by
        unfold pieces
        nlinarith [Nat.zero_le (Fintype.card G * m^2)])
  let v := η i k
  let L := v.walk
  obtain ⟨_,e,r',u,l,o,n⟩ := z.good i k
  obtain ⟨q,y⟩ := Q i _ _ _ u
  have source (a : ℕ) (al : v.l ≤ a) (ar : a ≤ v.r) (j : Tag r w)
      (t : (data F U f γ).atPos v.walk a j) (g : j ∈ v.ends) :
      Touch F U M X extra (read L a).1 := by
    obtain ⟨x,xx,m,w⟩ := atom_iff.mp (show F.atom _ = _ from t.1)
    obtain ⟨i',k'⟩ := t.2
    exact ⟨_,_,x,m,xx,i',k',by rw [← w]; exact n a al ar j t,b _ _ _ m
      (by rw [← w]; exact disjoint_left.mp d g)⟩
  refine ⟨_,_,(read L v.r).2 - (read L v.l).2,(read L v.l).2,
    source v.l le_rfl e.le _ l (by simp [Piece.ends,v]),
    source v.r e.le le_rfl _ o (by simp [Piece.ends,v]),q,?_,?_⟩
  · rw [add_comm,sub_add_cancel]; exact y
  apply segment e.le r'
  intro j a c
  rintro (hit|⟨u,hu,v',hv,x,xx,eq⟩)
  · exact p _ hit ⟨j,a,c,rfl⟩
  have m : (data F U f γ).atPos v.walk j (F.tag u v' x) :=
    ⟨by change F.atom (read L j).1.1 = _; rw [← eq]; exact xx.atom,sub hu,sub hv⟩
  exact away _ (n j a c _ m) hu

end Tape
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
