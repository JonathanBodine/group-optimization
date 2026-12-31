import GeneralDeltaIP.TrackSpace.Results
import GeneralDeltaIP.TrackSlots.Results
import GeneralDeltaIP.TrackHeights.Results
import GeneralDeltaIP.TrackPull.Results
import GeneralDeltaIP.TrackLift.Results
import GeneralDeltaIP.TrackRaise.Results
import GeneralDeltaIP.TrackChoices.Results
import GeneralDeltaIP.TrackJoin.Results
import GeneralDeltaIP.TrackGuard.Results

/-! # Routing through the subdivided elementary wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

theorem Clear.mono {s t : ℕ} (sep : Clear D x t) (le : s ≤ t) : Clear D x s := by
  refine ⟨?_,?_⟩
  · intro i
    have pos := sep.1 i
    unfold inside at *
    omega
  intro i j near
  apply sep.2 i j
  unfold within close at *
  omega

private theorem interior_level {g : ℕ → ℕ → ℕ} (slow : slope (peak h (4*h+2)) g)
    (hd : d ≤ h) (pos : inside P (margin h)) (j : ℕ) :
    d < band (count r h) (peak h (4*h+2)) g (height P) j ∧
    band (count r h) (peak h (4*h+2)) g (height P) j + d < count r h := by
  have bound := slow.1 (height P) j
  dsimp only [inside,margin,band,count,height] at *
  omega

private theorem margin_place (y : Mark D) (out : y ∈ fringe D d)
    (c : (e : Link r) → Fin (D e + 1)) {f g : ℕ → ℕ → ℕ}
    (slowX : slope 16 f) (slowY : slope (peak h (4*h+2)) g) :
    let Q := pull (lo r) (hi r) D c y
    let X := band (width r) 16 f (col Q) (row Q)
    Periphery (width r) (count r h) d
      (X,band (count r h) (peak h (4*h+2)) g (height Q) X) := by
  let Q := pull (lo r) (hi r) D c y
  let X := band (width r) 16 f (col Q) (row Q)
  have near : far 1 Q (owner D y) := by
    unfold Q
    rcases y with P|⟨e,j⟩
    · change far 1 P P
      unfold far within close
      omega
    have edge := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
    simp only [pull,owner,Sum.elim_inr]
    split <;> unfold far within close <;> omega
  by_contra bad
  have fx := slowX.1 (col Q) (row Q)
  have gy := slowY.1 (height Q) X
  apply out
  dsimp only [Q,X,inside,Periphery,far,within,close,band,width,count,height] at *
  omega

theorem safeArrange : SafeArrange := by
  intro R _ r h d D x hd size room sep
  obtain ⟨iso,large,wide,_,_,tall,spread,pos⟩ := enough r h D x room sep
  obtain ⟨X,parts,small,gaps⟩ := measuredSlots r D x large wide
    (sep.mono (by unfold margin; omega)) (fun i ↦ by
      have h := (pos i).2.1
      omega)
  let u := leftSlot ∘ owner D ∘ x
  let v := height ∘ owner D ∘ x
  obtain ⟨f,w,good,⟨g,slow,form⟩,far,yes⟩ :=
    measuredHeights h (width r) (r-1) (count r h) (4*h+2) u v size tall (fun i ↦ (pos i).2.2) spread
  let q (b) (P : Site r) := (X b P, f (height P) (X b P))
  obtain ⟨c,hold,hits⟩ := pathChoices (lo r) (hi r) D x q
    (fun i b ↦ (u i + if b then 0 else 1,w i)) iso
    (raise r D x X f w gaps (fun i ↦ (yes i).2.2))
  refine ⟨w,far,?_,fun b ↦ q b ∘ pull (lo r) (hi r) D (c b),?_,hold,hits,?_⟩
  · intro i
    rw [← (yes i).2.2 (u i) (v i) (by unfold within close; omega),form]
    exact interior_level slow hd (sep.1 i) _
  case refine_3 =>
    intro b y out
    obtain ⟨t,sl,eq⟩ := small b
    dsimp only [Function.comp_apply,q]
    rw [form,eq]
    exact margin_place y out (c b) sl slow
  intro b
  have swap := reverse _ _ _ _ _ _ (parts b)
  have mesh := reverse _ _ _ _ _ _ (coarsen _ _ _ _ _ _ _ _ swap good)
  exact liftMesh _ _ _ _ _ _ _ (X b) (fun P ↦ f (height P) (X b P))
    (pullCollapse (lo r) (hi r) D (c b)) mesh

theorem wallGuard : WallGuard := wallGuard_of_arrangement safeArrange

theorem arrange : Arrange := by
  intro R _ r h D x size room sep
  obtain ⟨w,far,yes,F,mesh,hold,hits,_⟩ := safeArrange r h 0 D x (Nat.zero_le _) size room sep
  refine ⟨w,far,fun i ↦ ⟨(yes i).1,?_⟩,F,mesh,hold,hits⟩
  have := (yes i).2
  omega

theorem wallMobile : WallMobile := by
  intro r h D T room deep apart R J _ _ small x g inj sub
  have sep : Clear D x (margin h) :=
    ⟨fun i ↦ deep _ (sub ⟨i,rfl⟩),fun i j e ↦
      inj (apart _ (sub ⟨i,rfl⟩) _ (sub ⟨j,rfl⟩) e)⟩
  obtain ⟨_,_,_,wide,pos,_,_,fit⟩ := enough r h D x room sep
  obtain ⟨w,sp,good,placed⟩ := arrange r h D x (by omega) room sep
  apply joinLanes _ _ _ _ x g _ w pos (by omega) _ _ placed
  · intro i
    have hx := (fit i).1
    have hx' := (fit i).2.1
    dsimp only [Function.comp_apply]
    exact ⟨by omega,by omega,good i⟩
  intro i j ne
  have gap := sp i j ne
  unfold Gap at *
  omega

end GroupOptimization.GeneralDeltaIP.Tracks
