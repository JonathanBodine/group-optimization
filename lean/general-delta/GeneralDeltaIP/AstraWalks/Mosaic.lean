import GeneralDeltaChallenges.AstraWalksMosaic
import GeneralDeltaIP.RobustMarks.Remove

/-! # Elementary paths partition the occupied physical vertices -/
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


theorem Cell.refl (a : Cell r w) : a.Next a := .inl rfl
theorem Cell.Across.ne (u : a.Across d) : a ≠ d := by
  rintro rfl
  have t := u.2
  split at t <;> omega
theorem Cell.Down.ne (u : a.Down d) : a ≠ d := by
  rintro rfl
  have t := u.1
  omega
theorem Cell.Next.dist (u : a.Next d) :
    a.1.val ≤ d.1.val ∧ d.1.val ≤ a.1.val + 1 ∧ a.2.val ≤ d.2.val + 1 ∧ d.2.val ≤ a.2.val + 1 := by
  rcases u with rfl|⟨a,b⟩|⟨a,b⟩
  · omega
  · split at b <;> omega
  omega

namespace Mosaic

abbrev core (F : Mosaic D r w) (a : Cell r w) := F.path a a a.refl

@[simp] theorem core_start : (F.core a).start = F.recv a := by simp [core,F.start]
@[simp] theorem core_stop : (F.core a).finish = F.send a := by simp [core,F.stop]

theorem On.step (m : F.On a d x) : a.Next d := m.choose

theorem core_mem : F.On a a x ↔ x ∈ (F.core a).verts :=
  ⟨fun ⟨_,m,_⟩ ↦ m,fun m ↦ ⟨_,m,Or.inl rfl⟩⟩

theorem receive (F : Mosaic D r w) (a : Cell r w) : F.On a a (F.recv a) :=
  core_mem.mpr (by rw [← core_start]; exact List.head_mem _)
theorem sent (F : Mosaic D r w) (a : Cell r w) : F.On a a (F.send a) :=
  core_mem.mpr (by rw [← core_stop]; exact List.getLast_mem _)

theorem On.used (m : F.On a d x) : F.Uses x := by
  obtain ⟨t,p,_⟩ := m
  exact ⟨a,d,t,p⟩

theorem Uses.ne (m : F.Uses x) : ¬ F.Uses (mate x) := by
  obtain ⟨a,d,h,u⟩ := m
  rintro ⟨e,j,k,v⟩
  exact F.single _ _ h _ _ k x u v

theorem Uses.unique (m : F.Uses x) (n : F.Uses y) (same : x.1 = y.1) : x = y :=
  (mate_cases same).resolve_right (fun h ↦ n.ne (h ▸ m))

theorem On.unique (m : F.On a d x) (n : F.On e j y) (same : x.1 = y.1) :
    a = e ∧ d = j ∧ x = y := by
  obtain rfl := m.used.unique n.used same
  obtain ⟨h,p⟩ := m
  obtain ⟨k,q⟩ := n
  exact ⟨(F.unique _ _ h _ _ k _ p q).1,(F.unique _ _ h _ _ k _ p q).2,rfl⟩

theorem On.inside (m : F.On a d x) (u : a ∈ C) (v : d ∈ C) :
    x.1 ∈ F.Support C := ⟨a,u,d,v,x,m,rfl⟩

theorem On.iff_support (m : F.On a d x) : x.1 ∈ F.Support C ↔ a ∈ C ∧ d ∈ C := by
  refine ⟨?_,fun h ↦ m.inside h.1 h.2⟩
  rintro ⟨i,u,j,v,y,n,r⟩
  obtain ⟨rfl,rfl,_⟩ := m.unique n r.symm
  exact ⟨u,v⟩

theorem On.tag (m : F.On a d x) : x ∈ (F.path a d m.step).verts := by
  obtain ⟨_,u,_⟩ := m
  exact u

theorem classify (u : x ∈ (F.path a d h).verts) : F.On a a x ∨ F.On d d x ∨ F.On a d x := by
  by_cases eq : a = d
  · exact .inr (.inr ⟨h,u,.inl eq⟩)
  by_cases start : x = (F.path a d h).start
  · rw [F.start,ite_eq_right eq] at start
    exact .inl (start.symm ▸ F.sent _)
  by_cases stop : x = (F.path a d h).finish
  · rw [F.stop,ite_eq_right eq] at stop
    exact .inr (.inl (stop.symm ▸ F.receive _))
  exact .inr (.inr ⟨h,u,.inr ⟨start,stop⟩⟩)

theorem path_mem (u : x ∈ (F.path a d h).verts) (l : a ∈ C) (r : d ∈ C) :
    x.1 ∈ F.Support C := by
  rcases classify u with m|m|m
  · exact m.inside l l
  · exact m.inside r r
  exact m.inside l r

theorem apart {C B : Set (Cell r w)} (d : Disjoint C B) :
    Disjoint (F.Support C) (F.Support B) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨_,a,_,_,_,m,rfl⟩ ⟨_,b,_,_,_,n,h⟩
  exact Set.disjoint_left.mp d a ((m.unique n h.symm).1.symm ▸ b)

theorem cols_disjoint (F : Mosaic D r w) : Pairwise fun i j ↦ Disjoint (F.column i) (F.column j) :=
  fun _ _ n ↦ apart (Set.disjoint_left.mpr fun _ a b ↦ n (a.symm.trans b))

theorem rows_disjoint (F : Mosaic D r w) : Pairwise fun i j ↦ Disjoint (F.row i) (F.row j) :=
  fun _ _ n ↦ apart (Set.disjoint_left.mpr fun _ a b ↦ n (a.symm.trans b))

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
