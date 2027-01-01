import GeneralDeltaIP.Paper6.ArityOmit

/-! # An off-list public component is a private row combination -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

theorem selectionCode : SelectionCode := by
  intro Ω src p m n d B f data ids
  have arg := bitData_iff.mp data
  refine bitData_iff.mpr (Binary.map arg.fst.fst (arg.pair (bitData_iff.mp ids)) fun E h ↦ ?_)
  refine h.fst.fst.both (Q := fun _ _ ↦ True) ?_
  refine h.snd.len.vec fun _ l j ↦ ?_
  have i := (h.snd.pull l).get (i := fun i ↦ i.2) j
  exact (h.fst.snd.pull l).get (i := fun i ↦ f i.1 i.2) i

theorem keep_price {p a b n : ℕ} {B : Raw p a n} (f : Fin b ↪ Fin a)
    (h : B.Ready) (hs : Supported B f) (q : Site a → ℚ) (w : Fin n → ℚ) :
    (select B f).permits (q ∘ includeSites f) w ↔ B.permits q w := by
  have agree (x : Fin n → ℚ) (hx : x ∈ dependencies (rat B.M)) :
      x ⬝ᵥ (pin (q ∘ includeSites f) ᵥ* rat (select B f).P) = x ⬝ᵥ (pin q ᵥ* rat B.P) := by
    rw [dotProduct_comm x,dotProduct_comm x,← dotProduct_mulVec,← dotProduct_mulVec,
      select_image]
    unfold dotProduct
    rw [← sum_subset (subset_univ (univ.map f)) (f := fun j ↦ pin q j * (rat B.P *ᵥ x) j) ?_,
      sum_map]
    · simp [pin,includeSites]
    intro i _ hi
    rw [absent f h hs x hx i (by simpa using hi),mul_zero]
  unfold Raw.permits
  change _ ∈ Cap.rowSpace B.M ↔ _ ∈ Cap.rowSpace B.M
  rw [← dual_dual (Cap.rowSpace B.M),mem_dual,mem_dual,Cap.dual_rowSpace]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by
    rw [dotProduct_sub,dotProduct_sub,agree x hx]

theorem sparseInput : SparseInput := by
  refine ⟨selectionCode,?_⟩
  intro I Y _ _ _ t h m n d A f hd hs
  have eq (x : Fin t → ℚ) (w : Physical n Y → ℚ) :
      permits (selectPanel A f) x w ↔ permits A x w :=
    and_congr Iff.rfl (forall_congr' fun i ↦
      keep_price (f i) (hd.coherent i) (hs i) (price x ∘ A.labels i) _)
  have ready : ∀ i, ((selectPanel A f).block i).Ready :=
    fun i ↦ select_ready (f i) (hd.coherent i)
  have rows : Display.space (selectPanel A f).matrix = Display.space A.matrix := by
    ext w
    rw [original,original]
    exact exists_congr fun x ↦ eq x w
  refine ⟨⟨ready,fun i ↦ (hd.distinct i).comp (include_inj _),hd.simple,
    full_of ready (fun x h ↦ zero_price hd ((eq x 0).mp h))⟩,rows,fun x ↦ ?_⟩
  rw [annihilator,annihilator,rows]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
