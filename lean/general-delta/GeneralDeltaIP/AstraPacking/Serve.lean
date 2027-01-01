import GeneralDeltaIP.AstraPacking.Signal

/-! # The request book of the sink and its gluing property -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing GroupConstrainedIP
variable {D : Arena N n e} {I : Type} [Fintype I] {w : I → ℝ}
  {γ : (Fin N → ℤ) →+ G} {H : AddSubgroup G} {x : I → Fin n → ℤ} {k J : ℕ}
variable (P : Node G D b l) {A : P.Local} {t : Transfer} {a : G}
open Localize
open private Node.original_load from GeneralDeltaIP.DeviceLoads.Results

variable [Fintype G]

structure Serves (B : Book (Fin N ⊕ Fin l) (P.L.S.cols P.u) G) (J : ℕ) : Prop where
  slots : B.toSlots = P.slots
  allow : ∀ r t a, (B.entry r).allow t a ↔ Tiny t ∧
    ∃ u, P.Legal r u ∧ P.signal r u = t ∧ P.label (P.clip r u) = a
  high : ∀ r t, t ∈ (B.entry r).high ↔ t = 0 ∨ Word.high P J r t
  serve : ∀ r t a, (B.entry r).Request J t a →
    ∃ u, P.Legal r u ∧ P.signal r u = t ∧ P.label (P.clip r u) = a

theorem book (cen : Center P J) : ∃ B, Serves P B J := by
  obtain ⟨A,model⟩ := P.model
  choose c hc ht using prices P model cen
  let F r := page (A.quiet r) (hc r) (ht r)
  have room : 2*(J+1) < threshold (Fintype.card G) J := by unfold threshold rate; omega
  have ok (r t a) : (F r).allow t a ↔ Tiny t ∧
      ∃ u, P.Legal r u ∧ P.signal r u = t ∧ P.label (P.clip r u) = a :=
    and_congr_right (fun _ ↦ realization P model r)
  have fits (r t a) (h : (F r).allow t a) : P.slots.Fits r t := by
    obtain ⟨_,u,legal,read,_⟩ := (ok _ _ _).mp h
    obtain ⟨z,_,sig⟩ := P.view legal.ker
    exact ⟨z,(sig r).trans read⟩
  refine ⟨⟨P.slots,F,fits⟩,rfl,ok,fun _ _ ↦ Iff.rfl,?_⟩
  intro r t a req
  exact (realization P model r).mp (realize (A.quiet r) (hc r) (ht r)
    (fun _ _ h ↦ capacity P model cen r h) room req)

variable {B : Book (Fin N ⊕ Fin l) (P.L.S.cols P.u) G}

theorem rule (couple : Coupled T D.E D.π) (good : Serves P B J) :
    B.Rule (P.L.S.display P.u) J (spectrum T P.label) := by
  intro z τ ker req
  choose u leg eq pay using fun r ↦ good.serve r _ _ (req r)
  have hx := P.together leg ker (fun r ↦ (eq r).trans (by rw [good.slots]))
  refine ⟨_,⟨Reorientation.project couple hx,P.binary leg⟩,?_⟩
  rw [P.projection,map_sum]
  exact sum_congr rfl (fun i _ ↦ pay i)

theorem low_load (cen : Center P J) (f : Family D P.label H x w) (r : Fin N ⊕ Fin l)
    (rt : Root t) (off : ¬ high P J r t) :
    rare (fun i ↦ P.signal r (x i)) w t (threshold (Fintype.card G) J) := by
  rcases r with a|j
  · have work : ∀ i, D.Work P.R (x i) := by rw [cen.1]; exact f.work
    refine (Node.original_load P a rt x w work f.atom f.nn f.load).trans ?_
    exact_mod_cast (show 1 ≤ threshold (Fintype.card G) J by unfold threshold rate; omega)
  by_cases hj : P.L.S.incident P.u j
  · have h := sample P.L univ j f
    have low : ¬ large (bank P.L univ j P.label) (rate (Fintype.card G) J) t :=
      fun h ↦ off ⟨hj,h⟩
    simp only [Node.signal,ite_eq_left hj]
    exact roundTrace (A := bank P.L univ j P.label) x h.ok h.read f.nn h.load
        (L := threshold (Fintype.card G) J) (t := t) low
  simp [rare,Node.signal,hj,rt.2.2.symm]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
