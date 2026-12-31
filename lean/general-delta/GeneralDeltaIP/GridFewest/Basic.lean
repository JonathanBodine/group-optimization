import GeneralDeltaChallenges.GridExchange
import GeneralDeltaIP.GridTransfer.Minor
import GeneralDeltaIP.TraceLocal.Relabel

/-! # Minimizing across all spaces omitting one represented minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

variable {K I E F : Type} [Field K] [Fintype E] [Fintype F]
    {U : Submodule K (E → K)} {V : Submodule K (I → K)} {T S : Set E}

omit [Fintype E] [Fintype F] in
theorem FullyLinked.relabel (h : FullyLinked U T) (e : F ≃ E) :
    FullyLinked (copies U e) (e ⁻¹' T) := by
  intro S
  have eq : S = e ⁻¹' (e '' S) := (Set.preimage_image_eq _ e.injective).symm
  have card (D : Set E) : Nat.card ↥(e ⁻¹' D) = Nat.card D :=
    Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ D)))
  rw [eq,cutOrder_equiv,← Set.preimage_inter,← Set.preimage_sdiff,card,card]
  exact h _

theorem Fewest.relabel (h : Fewest V U T) (e : F ≃ E) :
    Fewest V (copies U e) (e ⁻¹' T) := by
  refine ⟨fun m ↦ h.omitted (((Minor.refl (U := U)).has.relabel e).trans m), h.linked.relabel e,?_⟩
  intro G _ W R excluded eq link
  have card : Nat.card ↥(e ⁻¹' T) = Nat.card T :=
    Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ T)))
  exact (Nat.card_congr e).trans_le (h.least W R excluded (eq.trans card) link)

theorem Fewest.critical (h : Fewest V U T) : Critical U T :=
  ⟨h.linked,fun W R m eq links ↦ h.least W R (fun f ↦ h.omitted (m.has.trans f)) eq links⟩

theorem fewest (excluded : ¬ HasMinor U V) (link : FullyLinked U T) :
    ∃ (G : Type) (_ : Fintype G) (W : Submodule K (G → K)) (R : Set G),
      Nat.card R = Nat.card T ∧ Fewest V W R := by
  let P (n : ℕ) := ∃ (G : Type) (_ : Fintype G) (W : Submodule K (G → K)) (R : Set G),
    ¬ HasMinor W V ∧ Nat.card R = Nat.card T ∧ FullyLinked W R ∧ Nat.card G = n
  have ex : ∃ n, P n := ⟨_,E,inferInstance,U,T,excluded,rfl,link,rfl⟩
  obtain ⟨G,iG,W,R,no,eq,links,sz⟩ := Nat.find_spec ex
  refine ⟨G,iG,W,R,eq,no,links,?_⟩
  intro J iJ Z B hn hc hl
  exact sz.trans_le (Nat.find_min' ex ⟨J,iJ,Z,B,hn,hc.trans eq,hl,rfl⟩)

end GroupOptimization.GeneralDeltaIP.Grid
