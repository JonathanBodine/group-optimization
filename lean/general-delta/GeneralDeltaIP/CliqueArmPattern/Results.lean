import GeneralDeltaIP.CliqueArmPattern.Edges
import GeneralDeltaIP.SignedPaths.Basic

/-! # The signed model induces a pattern on the rooted wires -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Signed

namespace ArmPattern

variable {M C : Type} {n : ℕ} {T : C → Set M} {r : C → M} {w : C → Bits M}
  {H : Net (M ⊕ C)} {p : Bits (M ⊕ C)} {B : Node n → Set (M ⊕ C)}

def internal (B : Node n → Set (M ⊕ C)) (w : C → Bits M) (p : Bits (M ⊕ C)) :
    Set (Wire T r) :=
  {e | (∃ j, Sum.inl e.source ∈ B j ∧ Sum.inl e.target ∈ B j) ∧
    e.bit w = p (.inl e.source) + p (.inl e.target)}

/-- A function constant on internal wires extends by the value at each
root and is constant along the original clean paths. -/
theorem constant (data : ArmData T H p B w r) {y : Bits M}
    (same : ∀ e : Wire T r, e ∈ internal B w p → y e.source = y e.target)
    {j : Node n} {x z : M ⊕ C} {a : ZMod 2} {S : Set (M ⊕ C)}
    {d : ℕ} {c : Cost (M ⊕ C)}
    (path : Trip H.clean c x z a S d) (sub : S ⊆ B j) :
    y (base r x) = y (base r z) := by
  induction path with
  | nil => rfl
  | @step x u z b a S d adj _ tail ih =>
    obtain ⟨hx,rest⟩ := Set.insert_subset_iff.mp sub
    apply Eq.trans _ (ih rest)
    by_cases eq : base r x = base r u
    · rw [eq]
    have hu := rest tail.left
    obtain ⟨e,ends,val⟩ := wire data hx hu adj.1 eq
    rw [adj.2,zero_add] at val
    have ax := inside data hx
    have au := inside data hu
    rcases ends with ⟨left,right⟩ | ⟨left,right⟩
    · have he := same e ⟨⟨j,left.symm ▸ ax,right.symm ▸ au⟩,val⟩
      rwa [left,right] at he
    · have he := same e ⟨⟨j,left.symm ▸ au,right.symm ▸ ax⟩,val⟩
      rw [left,right] at he
      exact he.symm

end ArmPattern

open ArmPattern in
theorem armPattern : ArmPattern := by
  intro M C n T H p B w r model data
  choose q spec using crossing model data
  refine ⟨internal B w p,q,⟨data.ordinary,?_,fun _ h ↦ h.1,?_,fun s ↦ (spec s).1⟩,
    fun _ h ↦ h.2,fun s ↦ (spec s).2⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (model.apart ne) hx hy
  intro y same j x hx z hz
  obtain ⟨_,_,sub,path⟩ := model.tree j (.inl x) hx (.inl z) hz
  exact constant data same path sub

end GroupOptimization.GeneralDeltaIP.Clique
