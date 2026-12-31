import GeneralDeltaIP.PortCutPreserve.Results
import GeneralDeltaIP.PortCutRemove.Results
import GeneralDeltaIP.PortCutJoin.Results
import GeneralDeltaIP.PortCutSquares.Results
import GeneralDeltaIP.TableMetric.Results

/-! # A large square with only a single remote vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

theorem second : Second := by
  intro F H _ r k b h D U T q B tall big faith few cost loc test
  obtain ⟨o,c,r₁,away⟩ := corner r tall
  obtain ⟨x,y,n,pos,space,inside,clear,again⟩ := twoSquares r k (joint k h) big B few
  have group := groupTest r k h x y n D T B (spans faith) few pos space inside clear test
  let X := square r (x+n) (y+n) (2*n)
  have inner : X ⊆ square r x y (4*n) := by
    intro P hp
    simp only [X,square,Set.mem_ofPred_eq] at hp ⊢
    omega
  have apart : Disjoint X B := by
    refine Set.disjoint_left.mpr fun P hp bp ↦ clear P bp P (inner hp) ?_
    unfold far within close
    omega
  obtain ⟨T',t,C,faith',ev,change,_,small,keep,sep⟩ :=
    PortCut.remove T q (owner D) X (owner D ⁻¹' B) (joint k h) (.inl o) faith loc.1
      (Set.disjoint_left.mpr fun _ ha hb ↦ Set.disjoint_left.mp apart ha hb) group
  obtain ⟨a,d,s,hs,size,fits,subset,disj⟩ := again C small
  have sub : square r a d s ⊆ X \ C :=
    fun _ hu ↦ ⟨subset hu,Set.disjoint_left.mp disj hu⟩
  have win := subset.trans (inner.trans inside)
  have exc := apart.mono_left subset
  have pair := preserve r k D T T' q t B (square r a d s) o loc ⟨c,r₁,away⟩ win exc keep
    (fun j v ne act ↦ ⟨fun hv ↦ (sep j v ne act).1 (sub hv),(sep j v ne act).2⟩)
  refine ⟨T',t,o,a,d,s,size,?_,?_,faith',ev,pair.1,⟨c,r₁,away⟩,hs,fits,win,?_,pair.2⟩
  · have bound : distance (wallSpace D T) (wallSpace D T') ≤ joint k h + 1 :=
      (stability _ _ T T').trans change
    exact (distance_triangle _ _ _).trans (Nat.add_le_add cost bound)
  · exact (Set.ncard_insert_le o B).trans (Nat.add_le_add_right few 1)
  refine Set.disjoint_left.mpr fun P hp hb ↦ ?_
  rcases Set.mem_insert_iff.mp hb with rfl | bp
  · exact away (win hp)
  exact Set.disjoint_left.mp exc hp bp

end GroupOptimization.GeneralDeltaIP.PortCut
