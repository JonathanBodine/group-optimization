import GeneralDeltaIP.Paper3.KpChargeChoice
import GeneralDeltaIP.DeviceWords.Basic

/-!
# Choosing private pivots that preserve a nonzero residual on a prescribed section
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E : Type} [Fintype E] {X : Space E} {A D P : Set E} {h : Bits E}

theorem dual_closed (closed : ClosedOn X A) : ClosedOn (dual X) A := by
  intro y hy
  apply mem_dual.mpr
  intro x hx
  rw [Device.Words.dot]
  exact mem_dual.mp hy _ (closed _ hx)

theorem dual_component (c : Component X A) : Component (dual X) A := by
  refine ⟨c.1,dual_closed c.2.1,?_⟩
  intro S sub ne closed
  apply c.2.2 S sub ne
  simpa using dual_closed closed

theorem dual_hit (c : Component X A) (sub : support h ⊆ A) (act : h ∉ X) :
    ∃ y ∈ center (dual X) Aᶜ, h ⬝ᵥ y ≠ 0 := by
  by_contra! bad
  apply act
  rw [← dual_dual X]
  apply mem_dual.mpr
  intro y hy
  have mem : A.indicator y ∈ center (dual X) Aᶜ :=
    Section.mem.mpr ⟨dual_closed c.2.1 _ hy,Set.support_indicator_subset ..⟩
  rw [dotProduct_comm]
  exact (Pasting.dot_eq sub (show Set.EqOn y (A.indicator y) A from
    fun _ hi ↦ (Set.indicator_of_mem hi y).symm)).trans (bad _ mem)

omit [Fintype E] in
theorem no_unit (c : Component X A) (sub : support h ⊆ A) (act : h ∉ X) {e : E} (he : e ∈ A) :
    (Pi.single e 1 : Bits E) ∉ X := by
  intro unit
  have closed : ClosedOn X {e} := by
    intro x _
    have eq : ({e} : Set E).indicator x = x e • (Pi.single e 1 : Bits E) := by
      ext i
      by_cases hi : i = e <;> simp [hi]
    rw [eq]
    exact X.smul_mem _ unit
  have eq := c.2.2 _ (Set.singleton_subset_iff.mpr he) (Set.singleton_nonempty _) closed
  have eq' : h = h e • (Pi.single e 1 : Bits E) := by
    ext i
    by_cases hi : i = e
    · simp [hi]
    have off : h i = 0 := not_ne_iff.mp (fun nz ↦ hi (eq.symm ▸ sub nz : i ∈ ({e} : Set E)))
    simp [hi,off]
  exact act (eq'.symm ▸ X.smul_mem _ unit)

/-- An elementary dual word reading both the prescribed coordinate and the
active word. In particular its support outside D is independent for X. -/
theorem marked_dual (c : Component X A) (sub : support h ⊆ A)
    (act : h ∉ center X Aᶜ) {e : E} (he : e ∈ A) :
    ∃ y, Pair.Elementary (center (dual X) Aᶜ) y ∧ h ⬝ᵥ y ≠ 0 ∧ e ∈ support y := by
  have bad : h ∉ X := fun hx ↦ act (Section.mem.mpr ⟨hx,sub⟩)
  let b : Bits E := Pi.single e 1
  have bs : support b ⊆ A := by
    intro i hi
    by_cases eq : i = e
    · exact eq.symm ▸ he
    exact (hi (by simp [b,eq])).elim
  obtain ⟨a,ha,nh⟩ := dual_hit c sub bad
  obtain ⟨v,hv,nv⟩ := dual_hit c bs (no_unit c sub bad he)
  let eval : Bits E →ₗ[ZMod 2] ZMod 2 := LinearMap.proj e
  let test : Bits E →ₗ[ZMod 2] ZMod 2 := dotProductBilin (ZMod 2) (ZMod 2) h
  have ve : eval v ≠ 0 := by simpa [b,single_dotProduct,eval] using nv
  exact together _ _ (dual_component c) test eval ⟨a,ha,nh⟩ ⟨v,hv,ve⟩

def CanRead (X : Space E) (P : Set E) :=
  ∀ y ∈ dual X, support y ⊆ P → y = 0

theorem can_project (h : CanRead X P) : project X P = ⊤ := by
  have zero : dual (project X P) = ⊥ := by
    rw [dual_project]
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x,hx,off,rfl⟩ := mem_sectionSpace.mp hy
    have eq := h x hx (fun i hi ↦ by_contra fun out ↦ hi (congrFun off ⟨i,out⟩))
    rw [eq,map_zero]
    exact Submodule.zero_mem _
  rw [← dual_dual (project X P),zero]
  exact top_unique (fun y _ ↦ mem_dual.mpr fun x hx ↦ by rw [show x = 0 from hx,zero_dotProduct])

theorem allowed (c : Component X A) (sub : support h ⊆ A)
    (act : h ∉ center X Aᶜ) (part : D ⊆ A) (ne : D.Nonempty) :
    ∃ y ∈ center (dual X) Aᶜ, h ⬝ᵥ y ≠ 0 ∧ CanRead (center X Aᶜ) (support y \ D) := by
  obtain ⟨e,he⟩ := ne
  obtain ⟨y,elem,ny,hit⟩ := marked_dual c sub act (part he)
  refine ⟨y,elem.1,ny,?_⟩
  intro z hz sz
  have zs := (sz.trans Set.sdiff_subset).trans (Section.mem.mp elem.1).2
  have zg : z ∈ dual X := by
    apply mem_dual.mpr
    intro x hx
    have mem : A.indicator x ∈ center X Aᶜ :=
      Section.mem.mpr ⟨c.2.1 _ hx,Set.support_indicator_subset ..⟩
    rw [dotProduct_comm]
    have eq := Pasting.dot_eq zs (show Set.EqOn x (A.indicator x) A from
      fun _ hi ↦ (Set.indicator_of_mem hi _).symm)
    rw [eq,dotProduct_comm]
    exact mem_dual.mp hz _ mem
  by_contra nz
  have inc := elem.2.2 _ (Section.mem.mpr ⟨zg,zs⟩) nz (sz.trans Set.sdiff_subset)
  exact (sz (inc hit)).2 he

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
