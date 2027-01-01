import GeneralDeltaIP.Paper4.Geometry
import GeneralDeltaIP.FabricCover.Proofs
import GeneralDeltaIP.FabricCapture.Results
import GeneralDeltaIP.PartialDeviceAlign.Results
import GeneralDeltaIP.ShoreDual.Results

/-! # Compatibility of the canonical quotient readings with the signed tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open GroupConstrainedIP Packing Fabric Replication

variable {n m k r : ℕ} {S : SignedTree n m k} {home : Fin n → Fin m} {u : Fin m}
    {j : Fin k} {T : Matrix (Fin r) (Fin n) ℤ} {W : DisplayTree.Space n} {p : Bool}

def layout (S : SignedTree n m k) (home : Fin n → Fin m) : Tree n m k := ⟨S.tree,home⟩

theorem wing_eq (home : Fin n → Fin m) (inc : S.incident u j) :
    (layout S home).away u j = DisplayTree.shore S home u j := by
  rcases inc with rfl|rfl
  · rw [DisplayTree.shore_parent]
    exact Tree.from_parent _ _
  rw [DisplayTree.shore_child]
  exact Tree.from_child _ _

private theorem reverse {X : Finset (Fin n)} (h : Shore.marked W X) :
    Shore.marked (dual W) X := by
  have sub := Shore.taggedDual _ _ h
  change PortChart.tagged (dual (Replication.copies (Binary.project W (↑X))
      (X.orderIsoOfFin rfl).toEquiv))
    (dual (Replication.copies (sectionSpace W (↑X)) (X.orderIsoOfFin rfl).toEquiv)) at sub
  rw [PartialDevice.dual_copies_equiv,PartialDevice.dual_copies_equiv,
    dual_project,dual_sectionSpace] at sub
  exact sub

theorem markers (model : Model T S) (own : Owns S home) (p : Bool)
    (inc : (layout S home).meets u j) :
    Shore.marked (mode (Binary.rowSpace T) p) ((layout S home).away u j) := by
  rw [wing_eq home (show S.incident u j from inc)]
  have ok := Fabric.marked model own u j inc
  cases p
  · exact ok
  exact reverse ok

private theorem by_port {X : Finset (Fin n)}
    (v : S.Valid) (own : Owns S home) (inc : S.incident u j) (shown : shows S p W)
    (eq : X = DisplayTree.shore S home u j) (f : (Fin X.card → Bin) →ₗ[Bin] Bin)
    (zero : ∀ z ∈ DisplayTree.segment W X true, f z = 0) :
    observed S p u (fun x ↦ f (x ∘ location v.toPlacement ∘ X.orderEmbOfFin rfl)) := by
  subst X
  let X := DisplayTree.shore S home u j
  let g := (port S p u j).comp (joined S p).subtype
  let t := (f.comp (read Bin (location v.toPlacement ∘ X.orderEmbOfFin rfl))).comp
    (joined S p).subtype
  have par (x) : PortChart.even (g x) :=
    Fabric.even v p u j _ ((mem_joined.mp x.property).1 u)
  have kill (x : joined S p) (hz : g x = 0) : t x = 0 := by
    apply zero
    apply (Shore.segment_word ..).mpr
    refine ⟨_,separate v own inc shown _ x.property hz,?_,?_⟩
    · exact fun _ i hi ↦ Set.indicator_of_notMem hi _
    exact funext fun i ↦ Set.indicator_of_mem (X.orderEmbOfFin_mem rfl i) _
  rcases reading g t par kill with z|⟨i,he⟩
  · exact .inl fun x hx ↦ z ⟨x,hx⟩
  exact .inr (.inr ⟨j,i,fun x hx ↦ he ⟨x,hx⟩⟩)

variable {F : Family (layout S home) u}

theorem seen_by_node (v : S.Valid) (own : Owns S home)
    (shown : shows S p W) (ok : sound (layout S home) u F W) (i : Sites n k) :
    observed S p u (fun x ↦ observe (layout S home) u F (x ∘ location v.toPlacement) i) := by
  rcases sites i with ⟨a,rfl⟩ | ⟨l,t,rfl⟩
  · by_cases ha : a ∈ native (layout S home) u
    · have hn : home a = u := (Finset.mem_filter.mp ha).2
      subst u
      right
      left
      simp only [observe_native,ite_eq_left ha]
      rw [home_location v.toPlacement own]
      exact ⟨(location v.toPlacement a).2,fun _ _ ↦ rfl⟩
    exact .inl fun x _ ↦ by simp only [observe_native,ite_eq_right ha]
  have ev (x : Words S) :
      observe (layout S home) u F (x ∘ location v.toPlacement) (slot n l t) =
        localRead (layout S home) u F l (x ∘ location v.toPlacement) t :=
    congrFun (observe_port _ _ _ _ _) t
  simp only [ev]
  by_cases inc : (layout S home).meets u l
  · simp only [localRead,ite_eq_left inc]
    refine by_port v own inc shown (wing_eq home inc)
      ((LinearMap.proj t).comp (F l).reading) ?_
    intro z hz
    rw [← (ok l inc).section_eq] at hz
    exact congrFun ((F l).zero hz) t
  exact .inl fun _ _ ↦ by simp [localRead,inc]

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
