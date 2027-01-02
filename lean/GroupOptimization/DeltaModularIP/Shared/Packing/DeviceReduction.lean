import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Augment

/-! # A single-node estimate suffices for all gain ranks -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Gain

/-- A bound for one trace, using the two private packing bounds. -/
theorem crossingBound :
    open Finset Matrix in
    ∀ {N n e d C k b : ℕ} (D : Arena N n e) (R B : Finset (Fin n)),
      0 < d → D.Center d C → D.Seal R B → D.Cap R k →
      ∀ (g : D.Gate) (t : Transfer), Root t →
        Packed (D.Item (R ∩ g.L)) b → Packed (D.Item (R ∩ g.R)) b →
        Packed (D.Through R g.σ t) (d * ((B.card + 2) * (C + 1) + k + 4*b)) := crossingBound_of_opposite oppositeSupply

/-- An estimate for regions with a quiet side at every cut suffices.
Each descent may add three boundary coordinates. -/
theorem localization :
    open Finset Matrix in
    ∀ d C k s b : ℕ, 0 < d → ∃ a : ℕ,
      ∀ {N n e : ℕ} (D : Arena N n e) (cuts : Set D.Gate), D.Center d C →
      (∀ R B, D.Seal R B → B.card ≤ s + 3*k → D.Cap R k → D.Single cuts R →
        Packed (D.Item R) b) →
      ∀ R B, D.Seal R B → B.card ≤ s → D.Cap R k → Packed (D.Item R) a := localization_of_crossing crossingBound

theorem quietReduction :
    open Matrix Finset GroupConstrainedIP in
    open scoped Classical in
    QuietPacking → LayoutPacking := quiet_of_localization localization

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # A bound on devices implies the estimate on a quiet region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

namespace Node

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l)
variable {d C k s m a p : ℕ} {B : Finset (Fin n)}

theorem estimate (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (size : B.card ≤ s) (cap : D.Cap P.R k) (prime : D.p = p)
    {A : P.Local} (model : P.Models A)
    (bound : A.Estimate (P.L.S.display P.u) p m (d * ((s+2)*(C+1) + k + m) + 1) a) :
    Packed (D.Item P.R) a := by
  intro H _ f w good nn load
  choose x work atom mark proj using good
  choose z hz read using fun i ↦ P.tags model (work i) (atom i)
  refine bound z (fun i r ↦ P.pay r (x i)) w hz ?_ ?_ nn ?_
  · intro i r
    rw [read]
    exact P.small (atom i) _
  · intro i
    rw [P.pay_total, ← prime]
    exact mark i
  · intro r t root low
    simp_rw [fun i ↦ read i r]
    apply P.low_load hd center sealed size cap r _ (model.2 r) t root low x w work atom nn
    intro i
    have eq (h) : x h (D.π i) = f h i := congrFun (proj h) i
    simpa only [eq] using load i

end Node

theorem deviceReduction :
    open Assembly StarRefinement in
    DevicePacking → QuietPacking := by
  intro devices d C k s q p hd hp
  obtain ⟨m, _, estimate⟩ := devices q p hp
  obtain ⟨a, bound⟩ := estimate (d * ((s+2)*(C+1) + k + m) + 1)
  refine ⟨a, ?_⟩
  intro G _ _ size cop N n e b l D L label prime rule center R B sealed hB cap u sink
  let P : Node G D b l := ⟨L, R, u, sink, label⟩
  obtain ⟨A, model⟩ := P.model
  change Packed (D.Item P.R) a
  exact P.estimate (m := m) (a := a) hd center sealed hB cap prime model
    (bound size cop A _ (P.shape model) (P.rule model rule))

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # The transfer-table reduction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open QuotientTable Localize

theorem tableReduction :
    open Assembly StarRefinement in
    TablePacking → DevicePacking := by
  intro inputs q p hp
  obtain ⟨J, bound⟩ := inputs q p hp
  obtain ⟨m, hm, choose_motion⟩ := motions (q+1) J (by omega)
  refine ⟨m, hm, fun L ↦ ?_⟩
  obtain ⟨b, estimate⟩ := bound (roots.card * L)
  refine ⟨b + q * 2^q * (roots.card * L), ?_⟩
  intro G _ _ card cop I _ a P d shape test
  obtain ⟨F⟩ := build (P := P) fun i ↦ Classical.choice
    (choose_motion (card.trans (Nat.le_succ q)) (P.arm i) (P.quiet i))
  have dvd : Fintype.card (G ⧸ F.H) ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using F.H.card_quotient_dvd_card
  intro H _
  exact QuotientTable.estimate (d := d) (L := L) (b := b) (p := p) F card
    (fun {H} [Fintype H] ↦ estimate ((Nat.le_of_dvd Fintype.card_pos dvd).trans card)
      (cop.of_dvd_right dvd) (reduced F) d shape (rule F test))

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Finishing the marked packing estimate for the signed tree -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

theorem tablePacking : TablePacking := threeCases graphicTables cographicTables matrixTables

theorem devicePacking : DevicePacking := tableReduction tablePacking

theorem quietPacking : QuietPacking := deviceReduction devicePacking

theorem layoutPacking : LayoutPacking := quietReduction quietPacking

end GroupOptimization.DeltaModularIP.Shared.Packing

end
