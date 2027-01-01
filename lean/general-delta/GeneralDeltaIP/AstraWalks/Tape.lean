import GeneralDeltaIP.AstraWalks.Tag
import GeneralDeltaIP.AstraWalks.Journey
import GeneralDeltaIP.AstraWalks.Grid

/-! # Recording a lifted path and its gain on every interval -/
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

def zone (U : Set (Cell r w)) (z : Tag r w) := z.1 ∈ U ∧ z.2.1 ∈ U

def len (L : DirPath (cover f γ)) := L.verts.length - 1

def read (L : DirPath (cover f γ)) (k : ℕ) := L.verts[k]?.getD L.start

def data (F : Mosaic D r w) (U : Set (Cell r w)) (f : I → Dart V) (γ : I → G) :
    Data V (Tag r w) (DirPath (cover f γ)) :=
  ⟨F.atom,zone U,len,fun L k ↦ (read L k).1.1⟩

theorem size (L : DirPath (cover f γ)) : L.verts.length = len L + 1 := by
  have h := List.length_pos_of_ne_nil L.nonempty
  unfold len
  omega

theorem get (m : k ≤ len L) : read L k = L.verts[k]'(by rw [size];omega) := by
  simp [read,List.getElem?_eq_getElem (show k < L.verts.length by rw [size];omega)]

theorem member (m : k ≤ len L) : read L k ∈ L.verts := by
  rw [get m]
  exact List.getElem_mem _

@[simp] theorem beginRead (L : DirPath (cover f γ)) : read L 0 = L.start := by
  rw [get (Nat.zero_le _)]
  exact (List.head_eq_getElem L.nonempty).symm

@[simp] theorem endRead (L : DirPath (cover f γ)) : read L (len L) = L.finish := by
  rw [get le_rfl]
  exact (List.getLast_eq_getElem L.nonempty).symm

theorem segment (n : j ≤ k) (m : k ≤ len L)
    (safe : ∀ i, j ≤ i → i ≤ k → (read L i).1.1 ∈ A) :
    Journey f γ Set.univ A (read L j).1 (read L k).1 ((read L k).2 - (read L j).2) := by
  apply projectAbove
  refine ⟨safe _ le_rfl n,?_⟩
  induction k, n using Nat.le_induction with
  | base => exact .refl
  | succ k t ih =>
    refine (ih (by omega) (fun i a b ↦ safe i a (by omega))).tail ⟨?_,safe _ (by omega) le_rfl⟩
    rw [get (show k ≤ len L by omega),get m]
    exact List.isChain_iff_getElem.mp L.chain k (by rw [size]; omega)

def Stud (F : Mosaic D r w) (U : Set (Cell r w)) (x : State V) :=
  ∃ a ∈ U, ∃ y, F.Nails a y ∧ y.1 = x.1

theorem stud (k : Stud F U x) (f : I → Dart V) (γ : I → G) : (data F U f γ).nail x.1 := by
  obtain ⟨a,u,y,m,e⟩ := k
  rw [← e]
  exact ⟨_,m.on.atom,⟨u,u⟩,fun _ n ↦ m.singleton n⟩

theorem changeSide {l : ℕ} (C : ℕ → Prop) (h : C 0) (k : ¬ C l) (S : Finset ℕ)
    (s : 0 ∈ S) (e : l ∈ S) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ (∀ k ∈ S, i < k → j ≤ k) ∧ C i ∧ ¬C j := by
  let Y := S.filter (fun i ↦ ¬ C i)
  have y : Y.Nonempty := ⟨_,mem_filter.mpr ⟨e,k⟩⟩
  let j := Y.min' y
  obtain ⟨m,p⟩ := mem_filter.mp (min'_mem Y y)
  have zj : 0 < j := Nat.pos_of_ne_zero (fun eq ↦ p (show C j from eq.symm ▸ h))
  let X := S.filter (· < j)
  have x : X.Nonempty := ⟨_,mem_filter.mpr ⟨s,zj⟩⟩
  let i := X.max' x
  obtain ⟨n,q⟩ := mem_filter.mp (max'_mem X x)
  exact ⟨i,n,j,m,q,fun k a b ↦ le_of_not_gt fun d ↦
    b.not_ge (le_max' X _ (mem_filter.mpr ⟨a,d⟩)),by
      by_contra z
      exact q.not_ge (min'_le Y _ (mem_filter.mpr ⟨n,z⟩)),p⟩

end Tape
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
