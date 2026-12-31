import GeneralDeltaChallenges.RegularCost
import GeneralDeltaIP.RegularAugment.Results
import GeneralDeltaIP.RegularShore.Results
import GeneralDeltaIP.Restore.Deficit

/-! # Compressing the same shore of a regular comparison -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary Matrix Replication
open scoped Classical

variable {n p : ℕ} {U W : Space n} {S : Finset (Fin n)} {F : Box n p}

private theorem marks_equal (sameUp : upper U S = upper W S) (F : Box n p) :
    U.map (marking S (portsMap S F)) = W.map (marking S (portsMap S F)) := by
  have via (V : Space n) : V.map (marking S (portsMap S F)) =
      (upper V S).map (marking S (portsMap S F)) := by
    have eq (x) : marking S (portsMap S F) (PathCube.keep S x) =
        marking S (portsMap S F) x := by
      have fix : keepOn S (PathCube.keep S x) = keepOn S x := by
        funext i
        by_cases h : i ∈ S <;> simp [keepOn,PathCube.keep,h]
      funext i
      cases i with
      | inl i => exact ite_eq_left i.property
      | inr j => exact congrFun (congrArg F.vecMulLinear fix) j
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,mem_upper.mpr ⟨y,hy,rfl⟩,eq y⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_upper.mp hy
    exact ⟨z,hz,(eq z).symm⟩
  rw [via U,via W,sameUp]

private theorem kept (W : Space n) (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    restrictCoords (ZMod 2) (↑S : Set (Fin n)) x ∈ sectionSpace W (↑S) ↔ keepOn S x ∈ W := by
  have off (i) (hi : i ∉ S) : keepOn S x i = 0 := ite_eq_right hi
  have eq : restrictCoords (ZMod 2) (↑S : Set (Fin n)) (keepOn S x) =
      restrictCoords (ZMod 2) (↑S : Set (Fin n)) x := funext fun i ↦ ite_eq_left i.property
  constructor
  · intro mem
    have low : keepOn S x ∈ lower W S :=
      Block.Replacement.mem_pad.mpr ⟨eq.symm ▸ mem,off⟩
    exact (mem_lower.mp low).1
  intro mem
  exact mem_sectionSpace.mpr ⟨_,mem,funext fun i ↦ off _ i.property,eq⟩

private theorem other (S : Finset (Fin n)) {x : Fin n → ZMod 2} (hx : x ∈ W) :
    keepOn S x ∈ W ↔ keepOn Sᶜ x ∈ W := by
  have eq : keepOn Sᶜ x = x - keepOn S x := by
    funext i
    by_cases hi : i ∈ S <;> simp [keepOn,PathCube.keep,hi]
  rw [eq]
  exact ⟨fun h ↦ W.sub_mem hx h,fun h ↦ by simpa using W.sub_mem hx h⟩

private theorem send_regular (reg : Regular (W.map (marking Sᶜ (portsMap S F)))) :
    Regular (W.map (send S F)) := by
  let label : Fin (Sᶜ.card+p) → (↥(Sᶜ) ⊕ Fin p) :=
    Fin.append (Sum.inl ∘ Sᶜ.orderIsoOfFin rfl) Sum.inr
  have eq : send S F = (read (ZMod 2) label).comp (marking Sᶜ (portsMap S F)) := by
    ext x i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [send,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right,
        LinearMap.comp_apply,read_apply,label] <;> rfl
  rw [eq,Submodule.map_comp]
  exact Replication.regular label reg

theorem forwardRegular : ForwardRegular := by
  intro n p U W S F reg agree minimal ports
  have kernel (x) (hx : x ∈ W) : (∀ i, portsMap S F i x = 0) ↔ keepOn S x ∈ W := by
    have retained : keepOn S x ∈ upper U S := by
      rw [agree.1]
      exact mem_upper.mpr ⟨x,hx,rfl⟩
    have eq := ports.kernel _ retained
    rw [agree.2,mem_lower,and_iff_left (show ∀ i ∉ S, keepOn S x i = 0 from
      fun _ hi ↦ ite_eq_right hi)] at eq
    exact (show (∀ i, portsMap S F i x = 0) ↔ signal S F x = 0 from
      ⟨fun h ↦ funext h,fun h i ↦ congrFun h i⟩).trans eq
  have opposite : order W Sᶜ = order W S := by
    rw [order,order,Finset.coe_compl,cutOrder_compl]
  refine ⟨?_,?_,Nat.add_le_add (deficit_map_le U W _) (deficit_map_le W U _)⟩
  · rw [marks_equal agree.1]
    refine augment W S _ reg minimal.1.1 ?_ (fun x hx ↦ (kernel x hx).trans (kept W S x).symm)
    intro two
    have large := minimal.1.2.2
    rw [two] at large
    exact ⟨least_three minimal two,large⟩
  apply send_regular
  refine augment W Sᶜ _ reg (opposite.trans_le minimal.1.1) ?_ (fun x hx ↦
    (kernel x hx).trans ((other S hx).trans (kept W Sᶜ x).symm))
  rw [opposite,compl_compl]
  intro two
  have large := minimal.1.2.1
  rw [two] at large
  exact ⟨least_three minimal two,large⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
