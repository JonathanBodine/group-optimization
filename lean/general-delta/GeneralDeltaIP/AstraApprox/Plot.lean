import GeneralDeltaChallenges.AstraApproximation
import GeneralDeltaIP.FabricCover.Results
import GeneralDeltaIP.ShoreSupply.Results
import GeneralDeltaIP.ShoreRefine.Results
import GeneralDeltaIP.ShoreCompatible.Results

/-! # Theorem B. A graphic or zero comparison read directly from the chosen bag. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open Fabric Assembly Packing


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

def silentAt (L : Rational n) (W : Space n) (S : Shore.Family n) :=
  ∀ i (f : (Domain S i → Bin) →ₗ[Bin] Bin),
    (∀ z ∈ modTwo (segment L (S i) true), f z = 0) →
    ∀ w ∈ W, f (w ∘ label S i) = 0

/-- W is used only for estimation. V is the space actually passed to
the algorithm. For a low-rank bag it is the zero space. -/
def Plot (L : Rational n) (V : Space n) (S : Shore.Family n) (g : ℕ) :=
  ∃ W : Space n, beta L W ≤ g ∧
    ((V = W ∧ Shore.graphic L W S) ∨ (V = ⊥ ∧ silentAt L W S))

variable {B : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b}
  {A : Matrix (Fin r) (Fin n) ℤ}

theorem lowPlot (val : B.Valid) (own : Owns B home)
    (rep : shows B false V) (ok : DisplayTree.ready L V B home u) (small : low B u) :
    Plot L ⊥ (district B home u) (beta L V + 5) := by
  let U := joined B false ⊓ LinearMap.ker (atNode B u)
  let h := val.toPlacement
  let W := copies U (location h)
  have near : distance V W ≤ 5 := by
    rw [← rep h,distance_comm]
    apply (distance_map_le U (joined B false) (read Bin (location h))).trans
    rw [distance_of_le (show U ≤ joined B false from inf_le_left)]
    have sub : (joined B false).map (atNode B u) ≤ bag B false u := by
      rintro _ ⟨y,hy,rfl⟩
      exact (mem_joined.mp hy).1 u
    have bound := (Submodule.finrank_mono sub).trans small
    have eq := finrank_map_add_finrank_inf_ker (joined B false) (atNode B u)
    unfold U
    omega
  refine ⟨W,?_,.inr ⟨rfl,?_⟩⟩
  · unfold beta
    have t := distance_triangle (modTwo L) V W
    omega
  rintro i f zero _ ⟨w,hw,rfl⟩
  have hu : w ∈ U := hw
  have kill := LinearMap.mem_ker.mp hu.2
  rcases capture val own rep ok i f zero with a|⟨j,a⟩|⟨j,l,a⟩
  · exact a w hu.1
  · exact (a w hu.1).trans (congrFun kill j)
  exact (a w hu.1).trans (by simp [port,kill])

open private from_graph from GeneralDeltaIP.FabricCases.Results

def flipped (B : SignedTree n b k) (u : Fin b) : Bool :=
  match B.display u with
  | .cographic .. => true
  | _ => false

def discarded (B : SignedTree n b k) (u : Fin b) : Bool :=
  match B.display u with
  | .matrix .. => true
  | _ => false

def oriented (p w : Bool) (V : Space n) : Space n :=
  if w then ⊥ else if p then dual V else V

theorem choosePlot (model : Model A B) (own : Owns B home)
    (ok : DisplayTree.ready L (Binary.rowSpace A) B home u) (positive : 0 < defect L (Binary.rowSpace A)) :
    Partition (district B home u) ∧
      Promising (polar (flipped B u) L) (district B home u) ∧
      Plot (polar (flipped B u) L) (oriented (flipped B u) (discarded B u) (Binary.rowSpace A))
        (district B home u) (6 * defect L (Binary.rowSpace A)) := by
  have valid := model.1
  have shape := valid.shape u
  obtain ⟨part,pro⟩ := supply valid ok (Fabric.marked model own u)
  obtain ⟨ker,row⟩ := modelWords model
  have gap : beta L (Binary.rowSpace A) + 5 ≤ 6 * defect L (Binary.rowSpace A) := by
    have d := distance_le_codimSum (modTwo L) (Binary.rowSpace A)
    unfold defect at *
    unfold beta
    omega
  refine ⟨part,?_⟩
  cases d : B.display u with
  | graphic v G =>
    have h : network B false u := by
      refine from_graph G ?_ (by simp)
      simp [bag,d,cycles,PathTest.incidence_tension]
    simp only [flipped,discarded,d,polar,oriented,Bool.false_eq_true,ite_false]
    exact ⟨pro,_,(Nat.le_add_right ..).trans gap,.inl
      ⟨rfl,Fabric.graphic row (capture valid own row ok) (visibleAt valid model.2.1 h)⟩⟩
  | cographic v G =>
    rw [d] at shape
    have h : network B true u := by
      refine from_graph G ?_ (fun _ ↦ shape.2.2)
      simp [bag,d,cycles]
    simp only [flipped,discarded,d,polar,oriented,Bool.false_eq_true,ite_false,ite_true]
    refine ⟨promisingDual _ pro,_,?_,.inl ⟨rfl, Fabric.graphic ker
      (capture valid own ker (ready_dual ok)) (visibleAt valid model.2.1 h)⟩⟩
    simpa [beta,modTwo_dual] using (Nat.le_add_right _ 5).trans gap
  | matrix r A' =>
    rw [d] at shape
    have small : low B u := by
      have space : bag B false u = Binary.rowSpace A' := by simp [bag,d,cycles]
      rw [low,space,← (tu_lift shape.1).2,finrank_modTwo]
      exact (rank_eq_finrank_span_row (overQ A')).symm.le.trans shape.2.1
    obtain ⟨W,dist,h⟩ := lowPlot valid own row ok small
    simp only [flipped,discarded,d,polar,oriented,Bool.false_eq_true,ite_false,ite_true]
    exact ⟨pro,W,dist.trans gap,h⟩

theorem refinePlot (part : Partition S) (good : Promising L S)
    (fine : Refinement L S T) (plot : Plot L V S g) :
    Partition T ∧ Fitted L T ∧ Plot L V T g := by
  obtain ⟨pa,fi,gr⟩ := refines L part good fine
  obtain ⟨W,d,p⟩ := plot
  refine ⟨pa,fi,W,d,?_⟩
  rcases p with ⟨eq,v⟩ | ⟨eq,v⟩
  · exact .inl ⟨eq,gr W v⟩
  refine .inr ⟨eq,?_⟩
  obtain ⟨t,desc⟩ := partitionRefined part fine
  have facts (k) : PortChart.ready (segment L (T k) true) (segment L (T k) false) ∧
      ∃ (i : Fin n) (d : Domain T k → Domain S i), label S i ∘ d = label T k ∧
        modTwo (segment L (T k) true) = copies (modTwo (segment L (S i) true)) d := by
    obtain ⟨i,A,eq,piece⟩ := desc k
    suffices h : ∀ (Y : Finset (Fin n)), Y = A.image (label S i) →
        PortChart.ready (segment L Y true) (segment L Y false) ∧
        ∃ (a : Fin n) (d : Fin Y.card → Domain S a), label S a ∘ d = Y.orderEmbOfFin rfl ∧
          modTwo (segment L Y true) = copies (modTwo (segment L (S a) true)) d from h _ eq
    rintro Y rfl
    obtain ⟨ready,d,h,eq⟩ := subblock L (S i) A (good i) piece
    exact ⟨ready,i,d,h,eq⟩
  intro k f zero w hw
  obtain ⟨i,d,h,eq⟩ := (facts k).2
  rw [← h]
  exact v i (f.comp (read Bin d)) (fun u hu ↦ zero _ (by rw [eq]; exact ⟨u,hu,rfl⟩)) _ hw

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
