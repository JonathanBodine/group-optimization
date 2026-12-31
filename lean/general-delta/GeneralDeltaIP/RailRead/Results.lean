import GeneralDeltaChallenges.RailRead
import GeneralDeltaIP.ReadoutMinor.Results

/-! # Reading a family of ladders from the pinned grid -/

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Relations SquareTest RailGrid Readout

variable {J F : Type} {n p : ℕ}

private def pins (A : Set J) (B : Set (Grid.Edge n)) (g : F → Bool → Rim n) :
    Set (DualLabels n J) :=
  {k | Sum.elim (fun j ↦ j ∈ A) (Sum.elim (fun d ↦ d ∈ B) (fun t ↦ ∃ i b, g i b = t)) k}

private def index (unit : Fin p → Fin 3 → J) (d : Joint p → Grid.Edge n)
    (f : Node p → Rim n) (y : Fin p × LadderLabel) : DualLabels n J :=
  Sum.elim (fun a ↦ .inl (unit y.1 a))
    (Sum.elim (fun u ↦ .inr (.inl (d (.inl (y.1,u)))))
      (Sum.elim (fun a ↦ .inr (.inl (d (.inr (y.1,a)))))
        (fun t ↦ .inr (.inr (f (y.1,t)))))) y.2

variable [Fintype J] {P : J → Bits (Rim n)} {f : Node p → Rim n}
    {g : F → Bool → Rim n} {A : Set J} {B : Set (Grid.Edge n)}
    {unit : Fin p → Fin 3 → J} {enc : Marks p → Bits J} {e : Equiv.Perm (Fin 3)}

private theorem zero_iff (z : Bits J) (x : Bits (Grid.Vertex n)) :
    zeroAt (attached P) (pins A B g) (z,x) ↔
      (∀ j ∈ A, z j = 0) ∧ quiet B x ∧
        ∀ i b, x (rimCell (g i b)) = transpose P z (g i b) := by
  have cancel : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h
    refine ⟨fun j hj ↦ h (.inl j) hj, fun d hd ↦ h (.inr (.inl d)) hd, ?_⟩
    exact fun i b ↦ (cancel _ _).mp (h (.inr (.inr (g i b))) ⟨i,b,rfl⟩)
  · rintro ⟨marks,q,eq⟩ (j|d|t) h
    · exact marks j h
    · exact q d h
    · obtain ⟨i,b,rfl⟩ := h
      exact (cancel _ _).mpr (eq i b)

private theorem read_eq (dec : Decoder P f g A unit enc e)
    (d : Joint p → Grid.Edge n) (y : Fin p → LadderInput) (x : Bits (Grid.Vertex n))
    (edge : ∀ u, Grid.difference n x (d u) = x (rimCell (f (terminal u false))) +
      x (rimCell (f (terminal u true))))
    (node : ∀ i t, x (rimCell (f (i,t))) = (y i).2 t) :
    attached P (enc (fun i ↦ (y i).1),x) ∘ index unit d f = display P f enc y := by
  funext label
  rcases label with ⟨i, a | u | a | t⟩
  · exact dec.units (fun i ↦ (y i).1) i a
  · exact (edge (.inl (i,u))).trans
      (congrArg₂ (· + ·) (node i (u.1,u.2.castSucc)) (node i (u.1,u.2.succ)))
  · exact (edge (.inr (i,a))).trans
      (congrArg₂ (· + ·) (node i (false,a)) (node i (true,a)))
  · exact congrArg (· + transpose P (enc (fun i ↦ (y i).1)) (f (i,t))) (node i t)

theorem extract : Extract := by
  intro J F inst n p P f g A unit enc e net dec
  obtain ⟨B,d,read,lift⟩ := net
  refine ⟨pins A B g, index unit d f, ?_, ?_⟩
  · rintro ⟨z,x⟩ hz
    obtain ⟨marks,q,eq⟩ := (zero_iff z x).mp hz
    obtain ⟨same,edge⟩ := read x q
    obtain ⟨m,rfl⟩ := dec.covers z ⟨marks,fun i ↦
      (eq i false).symm.trans ((same i).trans (eq i true))⟩
    let y : Fin p → LadderInput := fun i ↦ (m i,fun t ↦ x (rimCell (f (i,t))))
    exact ⟨y, read_eq dec d y x edge (fun _ _ ↦ rfl)⟩
  · intro y
    let m : Marks p := fun i ↦ (y i).1
    obtain ⟨marks,same⟩ := dec.includes m
    obtain ⟨x,q,node,slots⟩ := lift (fun i ↦ (y i.1).2 i.2)
      (fun i ↦ transpose P (enc m) (g i false))
    refine ⟨(enc m,x), (zero_iff _ _).mpr ⟨marks,q,?_⟩,
      read_eq dec d y x (read x q).2 (fun i t ↦ node (i,t))⟩
    intro i b
    rw [slots]
    cases b
    · rfl
    · exact same i

theorem count : Count := by
  intro J F inst n p k P f g A unit enc e net dec lim
  apply manyLadders (display P f enc) (fun _ ↦ e) _ (inheritFlags _ _ (extract net dec) k lim)
  intro x i hx j
  rcases j with a | u | a | t
  · rfl
  · rfl
  · rfl
  · exact congrArg ((x i).2 t + ·) (dec.labels (fun j ↦ (x j).1) i hx t.1 t.2)

end GroupOptimization.GeneralDeltaIP.RailRead
