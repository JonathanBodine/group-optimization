import GeneralDeltaChallenges.FabricView
import GeneralDeltaIP.FabricPort.Results
import GeneralDeltaIP.FabricSeparate.Results
import GeneralDeltaIP.ShoreSupply.Results

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Binary Replication DisplayTree Saturation
open GroupConstrainedIP Assembly Packing
open PortChart (Bin Triple)
open scoped Classical

open private exchange from GeneralDeltaIP.ShoreSupply.Results

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {u : Fin b} {j : Fin k} {p : Bool} {W : Space n} {L : Rational n}

private theorem by_port (v : S.Valid) (own : Owns S home) (inc : S.incident u j)
    (shown : shows S p W) (fit : clean L W ↑(shore S home u j))
    (f : (Fin (shore S home u j).card → Bin) →ₗ[Bin] Bin)
    (zero : ∀ z ∈ modTwo (segment L (shore S home u j) true), f z = 0) :
    observed S p u (fun x ↦ f (x ∘ location v.toPlacement ∘
      (shore S home u j).orderEmbOfFin rfl)) := by
  let X := shore S home u j
  let g := (port S p u j).comp (joined S p).subtype
  let t := (f.comp (read Bin (location v.toPlacement ∘ X.orderEmbOfFin rfl))).comp
    (joined S p).subtype
  have par (x) : PortChart.even (g x) :=
    even v p u j _ ((mem_joined.mp x.property).1 u)
  have kill (x : joined S p) (hz : g x = 0) : t x = 0 := by
    apply zero
    rw [((segmentScore L W X true).2.mpr (exchange fit.2)).2]
    apply (Shore.segment_word ..).mpr
    refine ⟨_,separate v own inc shown _ x.property hz,?_,?_⟩
    · exact fun _ i hi ↦ Set.indicator_of_notMem hi _
    exact funext fun i ↦ Set.indicator_of_mem (X.orderEmbOfFin_mem rfl i) _
  rcases reading g t par kill with z|⟨i,eq⟩
  · exact .inl fun x hx ↦ z ⟨x,hx⟩
  exact .inr (.inr ⟨j,i,fun x hx ↦ eq ⟨x,hx⟩⟩)

private theorem native (h : S.Placement) (own : Owns S home) {i : Fin n} (hi : home i = u)
    (f : (Fin ({i} : Finset (Fin n)).card → Bin) →ₗ[Bin] Bin) :
    observed S p u (fun x ↦ f (x ∘ location h ∘ ({i} : Finset (Fin n)).orderEmbOfFin rfl)) := by
  have formula (x : Words S) :
      f (x ∘ location h ∘ ({i} : Finset (Fin n)).orderEmbOfFin rfl) = x (location h i) * f 1 := by
    have eq : x ∘ location h ∘ ({i} : Finset (Fin n)).orderEmbOfFin rfl =
        x (location h i) • (1 : Fin ({i} : Finset (Fin n)).card → Bin) := by
      funext j
      have e := mem_singleton.mp (({i} : Finset (Fin n)).orderEmbOfFin_mem rfl j)
      simp [e]
    rw [eq,map_smul,smul_eq_mul]
  rcases (by decide : ∀ a : Bin, a = 0 ∨ a = 1) (f 1) with zero|one
  · exact .inl fun x _ ↦ (formula x).trans (by rw [zero,mul_zero])
  subst u
  rw [home_location h own]
  exact .inr (.inl ⟨(location h i).2,fun x _ ↦
    (formula x).trans (by rw [one,mul_one]; rfl)⟩)

theorem capture : Capture := by
  intro n b k S home u L p W v own shown ready i
  let handles (X : Finset (Fin n)) := ∀ f : (Fin X.card → Bin) →ₗ[Bin] Bin,
    (∀ z ∈ modTwo (segment L X true), f z = 0) →
    observed S p u (fun x ↦ f (x ∘ location v.toPlacement ∘ X.orderEmbOfFin rfl))
  change handles (Shore.district S home u i)
  rcases (Shore.districts home u v).2 i with empty|⟨hi,single⟩|⟨j,inc,eq⟩
  · rw [empty]
    intro f _
    left
    intro x _
    refine (congrArg f ?_).trans (map_zero f)
    funext j
    have := j.isLt
    simp at this
  · rw [single]
    exact fun f _ ↦ native v.toPlacement own hi f
  rw [eq]
  exact by_port v own inc shown (ready j inc)

end GroupOptimization.GeneralDeltaIP.Fabric
