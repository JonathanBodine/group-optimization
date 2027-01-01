import GeneralDeltaIP.Paper3.WallProgramJoins

/-! # Minimal directed support has exactly one vertex per column -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


open TrackNet Wiring

variable {w : Bits (Tile n)} {u : Bits (Place n)} {D : Set (Fin (count n))}

def route (w : Bits (Tile n)) (u : Bits (Place n)) (D : Set (Fin (count n))) :=
  prune (fun Z ↦ joins (arcs w u) Z (west n) (east n)) D (count n)

def atCol (n : ℕ) (h : ℕ → ℕ) (i : ℕ) := num n (place n i (h i))

def traceSet (n : ℕ) (h : ℕ → ℕ) := {x | ∃ i ≤ 2*n, atCol n h i = x}

theorem witness (h : ℕ → ℕ) (t : Diamond.Track w u h) :
    joins (arcs w u) (traceSet n h) (west n) (east n) := by
  have hit (i) (hi : i ≤ 2*n) : atCol n h i ∈ traceSet n h := ⟨i,hi,rfl⟩
  refine ⟨atCol n h 0,?_,atCol n h (2*n),?_,hit _ (by omega),hit _ le_rfl,?_⟩
  · simp [west,atCol,front,place]
  · simp [east,atCol,back,place]
  suffices ∀ j ≤ 2*n, Relation.ReflTransGen (TrackNet.link (arcs w u) (traceSet n h))
      (atCol n h 0) (atCol n h j) from this _ le_rfl
  intro j hj
  induction j with
  | zero => exact .refl
  | succ j ih =>
    refine (ih (by omega)).tail ⟨hit j (by omega),hit _ hj,?_⟩
    simpa [arcs,atCol] using t.arc j hj

theorem exactRoute (wide : 0 < n) (ok : joins (arcs w u) D (west n) (east n)) :
    route w u D ⊆ D ∧ ∃ h, Diamond.Track w u h ∧ route w u D = traceSet n h := by
  let S := route w u D
  obtain ⟨sub,yes,small⟩ := spec (fun Z ↦ joins (arcs w u) Z (west n) (east n))
    (fun _ _ le h ↦ joinMono h le) D ok (count n)
  have link : joins (arrows w u) (num n ⁻¹' S) (front n) (back n) := by
    obtain ⟨x,hx,y,hy,p,q,path⟩ := yes
    have back (i) (h : i ∈ S) : (num n).symm i ∈ num n ⁻¹' S := by simp [h]
    exact ⟨_,hx,_,hy,back _ p,back _ q,liftPath (num n).symm path
      fun _ _ e ↦ ⟨back _ e.1,back _ e.2.1,e.2.2⟩⟩
  obtain ⟨h,t,live⟩ := asTrack wide link
  have le : traceSet n h ⊆ S := by
    rintro _ ⟨i,hi,rfl⟩
    exact live i hi
  exact ⟨sub,h,t,Set.Subset.antisymm (fun e he ↦ small _ le (witness _ t) e he e.isLt) le⟩


theorem visits {h : ℕ → ℕ} (t : Diamond.Track w u h) (x y : Fin (2*n+1)) :
    num n (x,y) ∈ traceSet n h ↔ h x.val = y.val := by
  constructor
  · rintro ⟨i,hi,eq⟩
    have same : place n i (h i) = (x,y) := (num n).injective eq
    have a : i = x.val := (place_fst (y := h i) hi).symm.trans (congrArg (fun z ↦ z.1.val) same)
    rw [← a]
    exact (place_snd (x := i) (t.valid i hi)).symm.trans (congrArg (fun z ↦ z.2.val) same)
  intro eq
  exact ⟨x.val,by omega,by rw [atCol,eq,place_eta (x,y)]⟩

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
