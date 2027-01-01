import GeneralDeltaIP.AstraWalks.Collect

/-! # Surviving rings and the two Menger families of the rooted wall -/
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

open LinkageWall RootedWall
namespace Drum

variable {U : WallSubdivision D q} {u v e j : Cell (2*q) q} {i k : Fin q}

open Tape
variable [Fintype V] {Y : Mosaic D (2*q) q} {L : Named f D}
  {M : Finset (Mosaic.Tag (2*q) q)}

variable [AddCommGroup G]

theorem ringLive (L : Named f D) (tube : Rolled U Y) (hq : 2 ≤ q)
    (fam : Family f γ Ω (s-1)) (root : Rooted U Ω s) (sz : X.card < s) (hs : s ≤ q)
    (m : x ∈ ringVertices U i) (free : loop U i ⊆ (X : Set V)ᶜ) :
    x ∈ Ω X := by
  obtain ⟨j,b⟩ := root X sz
  have c := fam.component X (by omega)
  have d : loop U j ⊆ (X : Set V)ᶜ := by
    rintro _ ⟨y,v,rfl⟩
    exact free_of_mem c (b y v)
  have h (i j : Fin q) : ∃ a, Mosaic.leads a i j ∧ Y.row a ⊆ (X : Set V)ᶜ := by
    obtain ⟨a,_,_,e,z⟩ := freeRow (X := X) Y i j (l := 0) (u := 2*q) (by omega) le_rfl
    exact ⟨a,e,z⟩
  have t := tube.recv ⟨0,by omega⟩ j
  exact c.maximal _ (b _ t) _
    ⟨(tube.transfer hq t m d free (h _ _)).mono L.le le_rfl,
      (tube.transfer hq m t free d (h _ _)).mono L.le le_rfl⟩

def inner (q l : ℕ) := {u : Cell (2*q) q | l ≤ u.2.val ∧ u.2.val+l < q}

def condition (Y : Mosaic D (2*q) q) (k : Fin 2) (z : Above V G) :=
  if k = 0 then Y.Uses z.1 else ¬Y.Uses z.1

theorem ready (L : Named f D) (tube : Rolled U Y) (hq : 2 ≤ q)
    (fam : Family f γ Ω (s-1)) (root : Rooted U Ω s) (hs : 2*l+s ≤ q) (hz : n ≤ s)
    (j : Fin 2) : Ready Y (inner q l) f γ (condition Y j) n := by
  intro X h
  let t : Fin (X.card+1) → Fin q := fun k ↦ ⟨l+k.val,by omega⟩
  obtain ⟨u,b⟩ := freeIn tube.loops t (by intro a b eq; simpa [t,Fin.ext_iff] using eq)
    (Nat.lt_succ_self X.card)
  let a : Cell (2*q) q := (⟨0,by omega⟩,t u)
  have k : a ∈ inner q l := by simp only [inner,Set.mem_ofPred_eq,a,t]; omega
  have r : Y.recv a ∈ Ω X := ringLive L tube hq fam root (by omega) (by omega) (tube.recv _ _) b
  have y := fam.stable X (by omega) _ r
  have p : Stud Y (inner q l) (Y.recv a) := ⟨a,k,_,.inl rfl,rfl⟩
  have q : Stud Y (inner _ l) (mate (Y.recv a)) := ⟨a,k,_,.inl rfl,rfl⟩
  have e := (Y.receive a).used
  have g := (fam.component X (by omega)).comm r y
  by_cases d : j = 0
  · obtain ⟨z,m⟩ := Crawl.gain (A := (X : Set V)ᶜ) g.1 γ
    exact ⟨_,_,z,0,p,q,by simp [condition,d,e],by simp [condition,d,e.ne],m⟩
  obtain ⟨z,m⟩ := Crawl.gain (A := (X : Set V)ᶜ) g.2 γ
  exact ⟨_,_,z,0,q,p,by simp [condition,d,e.ne],by simp [condition,d,e],m⟩

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
