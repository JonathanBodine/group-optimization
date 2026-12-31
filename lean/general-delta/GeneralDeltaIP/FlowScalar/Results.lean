import GeneralDeltaIP.FlowScalar.Ends

/-! # Compiling binary scalar pricing networks for explicit three-terminal menus -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open GroupSFM GroupSFM.Machine FlowPrivate TrimodularIP.Margin

namespace Layout

variable {Ω : Type} {E : Env Ω} {g : Ω → ℕ} {G : Ω → Type}
  {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)} {L : Ω → Layout}

private theorem diffCode (h : Read E L) (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i)))
    {r : ∀ i, Fin (L i).p} {a : ∀ i, Fin (L i).m}
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .rat (diff (L i).val (L i).p (r i) (a i))) := by
  have u := x.add (Run.one E)
  have v := y.add (Run.one E)
  have both := rectCode h f data u v (fun i ↦ (r i).isLt) (fun i ↦ (a i).isLt)
  have row := rectCode h f data u y (fun i ↦ (r i).isLt) (fun i ↦ (a i).isLt.le)
  have col := rectCode h f data x v (fun i ↦ (r i).isLt.le) (fun i ↦ (a i).isLt)
  have start := rectCode h f data x y (fun i ↦ (r i).isLt.le) (fun i ↦ (a i).isLt.le)
  exact ((both.subQ row).subQ (col.subQ start)).congr fun _ ↦ by simp [diff]

theorem networkCode (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i))) :
    SP E (fun i ↦ (L i).gadget.input) := by
  have h := readCode f data
  obtain ⟨t,u⟩ := endsCode h
  have price : SP E (fun i ↦ .integerVector (L i).gadget.cost) := by
    refine arcTable (fun i j ↦ .rat (prices (L i).p (L i).m (L i).val j)) h ?_
    intro Ξ D π l r a x y j
    fin_cases j
    · exact (Run.zeroQ D).congr fun _ ↦ by simp [prices]
    · exact (Run.zeroQ D).congr fun _ ↦ by simp [prices]
    exact (diffCode (h.pull l) (fun i ↦ f (π i)) (data.pull l) x y).congr
      fun _ ↦ by simp [prices]
  have zero := Run.const E 0
  have key := h.keyCode zero zero (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
  have first := rectCode h f data zero zero (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
  have size := h.p.mul (h.m.mul (Run.const E 2))
  refine (size.both (t.both (u.both (price.both (key.both first))))).congr fun _ ↦ ?_
  simp [rect,Gadget.input,gadget,n]

end Layout

theorem scalarPricing : ScalarPricing := by
  intro Ω src g G inst e T seed input pos h
  choose L fit using fun i ↦ Layout.exists_fits (T i) (pos i) (h i)
  refine ⟨fun i ↦ (L i).gadget,?_,fun i ↦ (fit i).valid (h i)⟩
  exact bitData_iff.mpr (Binary.map (bitData_iff.mp seed) (bitData_iff.mp input)
    fun _ data ↦ Layout.networkCode fit data)

end GroupOptimization.GeneralDeltaIP.FlowScalar
