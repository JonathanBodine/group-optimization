import GeneralDeltaChallenges.RationalWallLocal
import GeneralDeltaIP.RationalWallInput.Results
import GeneralDeltaIP.PortCutLocal.Results
import GeneralDeltaIP.PatchworkLocal.Results

/-! # From the single-path bound to the three simultaneous conclusions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

theorem localize : Localize := by
  intro F _ r k d b h D L tall big cap near test
  let m := 2 * (2*d + 2*(b+(joint k h+1))) + 1
  let Z := 2 * Patchwork.units k m
  let c := PortCut.scale k (joint k h)
  have hc : 0 < c := by unfold c PortCut.scale; positivity
  have hz : 0 < Z := by unfold Z Patchwork.units; positivity
  change c * Z ≤ r at big
  obtain ⟨H,inst,T,q,B,faith,ev,few,cost,loc⟩ := near
  obtain ⟨T',t,o,x,y,n,long,price,small,good⟩ :=
    PortCut.second r k b h D _ T q B tall
      ((Nat.le_mul_of_pos_right c hz).trans big) faith few cost loc (test T faith ev cost)
  have room' : Z ≤ n := Nat.le_of_mul_le_mul_left (big.trans long) hc
  have estimate := flags L _ d _ cap price
  have limit : 2 * Flag.nonregularity (wallSpace D T') < m := by unfold m; omega
  obtain ⟨x',y',n',size,good',both⟩ :=
    third r k x y n m D T' t (insert o B) o tall room' limit good
  refine ⟨_,inferInstance,T',t,_,o,k,x',y',n',Nat.le_succ k,small,price,?_,good',both⟩
  exact long.trans ((Nat.mul_le_mul_left c size).trans_eq (Nat.mul_assoc c Z n').symm)

theorem byLength : ByLength := by
  intro F r h D T lengths x y n _ _ _ e _ _ A C H m ok _ size _
  let f : Fin (D e) → F ⊕ Mark D := fun j ↦ .inr (.inr ⟨e,j⟩)
  have inc : C ⊆ Set.range f := by
    intro c mem
    obtain ⟨_,⟨j,rfl⟩,rfl⟩ := ok.2 mem
    exact ⟨j,rfl⟩
  have le := Set.ncard_le_ncard inc (Set.finite_range f)
  rw [size] at le
  rw [← Set.image_univ] at le
  exact (le.trans Set.ncard_image_le).trans (by simpa using lengths e)

theorem uniform : Uniform := by
  intro ok d p path
  obtain ⟨k,b,r₀,hk,hb,tall,base⟩ := initial d p
  obtain ⟨h,small⟩ := path b
  let c := sizeBound k d b h
  have pos : 1 ≤ c := by
    change 0 < c
    unfold c sizeBound PortCut.scale Patchwork.units
    positivity
  refine ⟨k+1,b+(joint k h+1),c,max c r₀,by omega,by omega,pos,by omega,?_⟩
  intro r big D accept F _ L hyp
  exact localize r k d b h D L (by omega) ((le_max_left _ _).trans big) hyp.1
    (base r (by omega) D L hyp) (fun T ↦ small r (by omega) D accept L T hyp)

theorem boundedLengths : BoundedLengths := by
  intro d p h
  refine uniform _ d p (fun _ ↦ ⟨h,?_⟩)
  intro r _ D ok F _ L T _ _ _ _
  exact byLength r h D T ok

theorem fromShort : FromShort := by
  intro step d p hd hp
  refine uniform _ d p (fun b ↦ ?_)
  obtain ⟨h,test⟩ := step d p b hd hp
  exact ⟨h,fun r tall D _ ↦ test r tall D⟩

end GroupOptimization.GeneralDeltaIP.RationalWall
