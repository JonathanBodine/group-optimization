import GeneralDeltaIP.CliquePhysical.Relation
import GeneralDeltaIP.CliqueExternal.Basic

/-! # Pinned internal wires and selected spokes enforce the terminal readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Physical

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

variable [Fintype E] [Fintype M]

/-- Wire pins make all ordinary vertices of a branch agree. Each spoke
pin then identifies one of the branches with its hub reading. -/
theorem realize (vis : Visible X t f g R Y)
    (lay : Layout X t f g R Y D I S F j₀ r₀ L₀)
    (large : 5 ≤ m) (dualEq : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (wires : ModelWires) (choose : SetPrices) (release : ReleasePoles) :
    ∃ (P : Set E) (c : Arc (Poles S F m) → E),
      Potentials (center U P) (rows U X P f g r₀) c ∧
        Retains X (t ⁻¹' I) f g r₀ (rows U X P f g r₀) := by
  have : Nonempty M := ⟨r₀ (.inr (.inr ⟨0,by omega⟩))⟩
  obtain ⟨r₁,root,W,c,internal,crossing⟩ := wires _ _ _ lay.full lay.root
  obtain ⟨J,q,a,dis,ind,columnsEq⟩ := release X t f g R Y D I S F j₀ r₀ L₀ vis lay r₁ root
  let P := J ∪ q '' W ∪ Set.range a
  have left : J ⊆ P := fun _ h ↦ .inl (.inl h)
  have out : Disjoint P (t ⁻¹' I) := dis.mono_left
    (Set.union_subset_union (Set.union_subset_union (Set.Subset.refl _) (Set.image_subset_range _ _))
      (Set.Subset.refl _))
  refine ⟨P,q ∘ c,⟨columns dualEq P r₀,constant U P vis lay,?_⟩,?_⟩
  · rintro w ⟨hw,p,u,tr,eq⟩ e
    have zero := (Wing.mem_center_iff.mp hw).2
    obtain ⟨links,spokes⟩ := columnsEq _ p u tr (fun i hi ↦ zero i (left hi))
    have same : ∀ z ∈ W, p z.source = p z.target := by
      intro z hz
      have val := (links z).symm.trans (zero _ (.inl (.inr ⟨z,hz,rfl⟩)))
      exact add_right_cancel (val.trans (CharTwo.add_self_eq_zero _).symm)
    have read (i) : p (r₀ i) = w (.inr i) := by
      apply Eq.trans _ (congrFun eq i)
      rcases i with _ | (h | _) <;> try rfl
      have val := (spokes h).symm.trans (zero _ (.inr ⟨h,rfl⟩))
      exact add_right_cancel (val.trans (CharTwo.add_self_eq_zero _).symm)
    exact (links (c e)).trans ((crossing p same e).trans (congrArg₂ (· + ·) (read _) (read _)))
  intro x z
  constructor
  · rintro ⟨w,⟨_,p,u,tr,eq⟩,agree,rfl⟩
    exact ⟨p,u,((vis.pieces.1.traced_iff I).mp tr).1.congr agree,eq⟩
  rintro ⟨p,u,tr,rfl⟩
  obtain ⟨p',hy,hd,keep,branch⟩ := choose X t f g R Y D I S F j₀ r₀ L₀ vis lay large p u
  obtain ⟨y,mem,ty⟩ := (tracePins U X J f g dualEq ind).2 p' u
  have zero := (Wing.mem_center_iff.mp mem).2
  obtain ⟨links,spokes⟩ := columnsEq _ _ _ ty zero
  have same := (internal p').mpr fun j v hv ↦
    (branch j v hv).trans (branch j _ (lay.root j)).symm
  have vanish : ∀ i ∈ P, y i = 0 := by
    rintro i ((hi|⟨z,hz,rfl⟩)|⟨h,rfl⟩)
    · exact zero i hi
    · rw [links,same z hz,CharTwo.add_self_eq_zero]
    rw [spokes,branch _ _ (lay.root _),← keep]
    exact CharTwo.add_self_eq_zero (price h.val p' u)
  let w := (t ⁻¹' I).piecewise x y
  have tw : Traced X f g w p' u := vis.pieces.1.splice I (vis.transfer lay.inside hy hd tr)
    ((vis.pieces.1.traced_iff I).mp ty).2
  have hw : w ∈ center U P := by
    refine Wing.mem_center_iff.mpr ⟨(mem_iff_traced dualEq).mpr ⟨p',u,tw⟩,?_⟩
    intro e he
    exact (Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.mp out he)).trans (vanish e he)
  exact ⟨Sum.elim w (scores r₀ p u),⟨hw,p',u,tw,keep⟩,fun _ h ↦
    Set.piecewise_eq_of_mem _ _ _ h,rfl⟩

end GroupOptimization.GeneralDeltaIP.Clique.Physical
