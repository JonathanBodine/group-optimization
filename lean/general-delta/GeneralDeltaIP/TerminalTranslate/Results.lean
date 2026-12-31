import GeneralDeltaIP.TerminalOrder.Results
import GeneralDeltaIP.TerminalEncode.Results
import GeneralDeltaIP.TerminalColumns.Basic
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Transferring the column drawing back to the given presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem Simple.mem_even [Fintype M] {z : Bits M} (s : Simple z) : z ∈ even M := by
  rcases s with rfl | ⟨a,b,rfl⟩
  · exact (even M).zero_mem
  exact LinearMap.mem_ker.mpr (parity_pair_zero.mpr (by simp))

theorem terminal_inj (M V : Type) : Injective (terminal M V) :=
  fun _ _ eq ↦ funext fun i ↦ congrFun eq (.inl i)

theorem terminal_even [Fintype M] [Fintype V] {z : Bits M} :
    terminal M V z ∈ even (M ⊕ V) ↔ z ∈ even M := by
  simp [even,parity,Fintype.sum_sum_type,terminal]

theorem Public.read_back [Fintype M] [Fintype V] (pub : Public Q t)
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} (inj : Set.InjOn h (whole S Q : Set K))
    (acts : ∀ x ∈ Q, h x = terminal M V (t x)) (simplicity : ∀ x ∈ S, Simple (h x))
    (hx : x ∈ lin S) (z : Bits M) (eq : h x = terminal M V z) :
    x ∈ Q ∧ t x = z := by
  have sub : lin S ≤ (even (M ⊕ V)).comap h :=
    Submodule.span_le.mpr fun u hu ↦ (simplicity u hu).mem_even
  have hz : z ∈ Q.map t := by
    rw [pub.full,← terminal_even (V := V),← eq]
    exact sub hx
  obtain ⟨y,hy,rfl⟩ := hz
  have same : x = y := inj (le_sup_right (a := Q) hx) ((show Q ≤ whole S Q from le_sup_left) hy)
    (eq.trans (acts _ hy).symm)
  exact same.symm ▸ ⟨hy,rfl⟩

theorem mem_lin_columns [Fintype E] (m : Bits E →ₗ[ZMod 2] K) (x : Bits E) :
    m x ∈ lin (columns m) := by
  unfold columns
  rw [← Set.image_univ,lin_columns]
  exact ⟨x,mem_only.mpr (Set.subset_univ _),rfl⟩

theorem translate : Translate := by
  intro ambient E M R _ _ _ A f g size pairs ker rigid
  obtain ⟨K,ia,im,ik,Q,t,m,pub,enc⟩ := encode A f size pairs
  obtain ⟨V,iv,h,inj,acts,simplicity⟩ := ambient (columns m) Q t pub
    (traceTransfer A f Q t m enc pairs) (orderTransfer A f Q t m enc g ker rigid)
  refine ⟨V,iv,h.comp m,?_,fun e ↦ simplicity _ ⟨e,rfl⟩⟩
  intro x z
  change h (m x) = _ ↔ _
  constructor
  · intro eq
    obtain ⟨mem,read⟩ := pub.read_back inj acts simplicity (mem_lin_columns m x) z eq
    have hx := (enc.mem x).mp mem
    exact ⟨hx,(enc.read x hx).symm.trans read⟩
  rintro ⟨hx,rfl⟩
  rw [acts _ ((enc.mem x).mpr hx),enc.read x hx]

end GroupOptimization.GeneralDeltaIP.Terminal
