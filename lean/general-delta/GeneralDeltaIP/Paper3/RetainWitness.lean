import GeneralDeltaIP.Paper3.TutteTiny
import GeneralDeltaIP.Paper3.CliqueCenter
import GeneralDeltaIP.PruneGrid.Results

/-!
# Compressing a nonregular branch to seven read labels
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Retain

open Binary Relations Block Function Replication GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E I J L M : Type} {W P S T : Set E} {U : Space E} {V : Space I}
    {g : L → E}

/-- A bounded obstruction, read after pinning a maximal subset of a branch.
Every word that vanishes on its labels and the pins vanishes on the whole
branch. -/
def Obstruction (U : Space E) (W P : Set E) (g : L → E) : Prop :=
  P ⊆ W ∧ (∀ i, g i ∈ W) ∧ ¬ Regular (copies (center U P) g) ∧
    ∀ z ∈ center U P, z ∘ g = 0 → z ∈ center U W

theorem more_pins (pw : P ⊆ W) : center U W ≤ center U P := by
  intro z hz
  obtain ⟨hu,zero⟩ := (mem_center_iff _ _).mp hz
  exact (mem_center_iff _ _).mpr ⟨hu,fun i hi ↦ zero i (pw hi)⟩

theorem pin_one {a : E} {z : Bits E} (hz : z ∈ center U P)
    (zero : z ∘ g = 0) (nz : z a ≠ 0) :
    copies (center U (insert a P)) g = copies (center U P) g := by
  refine le_antisymm (Submodule.map_mono (more_pins (Set.subset_insert _ _))) ?_
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨hu,hp⟩ := (mem_center_iff _ _).mp hy
  obtain ⟨hu',hp'⟩ := (mem_center_iff _ _).mp hz
  refine ⟨y - y a • z,(mem_center_iff _ _).mpr ⟨U.sub_mem hu (U.smul_mem _ hu'),?_⟩,?_⟩
  · rintro i (rfl|hi)
    · simp [Tutte.nz_bit nz]
    simp [hp i hi,hp' i hi]
  change (y - y a • z) ∘ g = y ∘ g
  funext i
  simp [show z (g i) = 0 from congrFun zero i]

variable [Fintype E]

theorem maximal_pin (pw : P ⊆ W) (gw : ∀ i, g i ∈ W)
    (bad : ¬ Regular (copies (center U P) g)) : ∃ Q, Obstruction U W Q g := by
  let R := {Q : Set E | Q ⊆ W ∧ ¬ Regular (copies (center U Q) g)}
  obtain ⟨Q,good,max⟩ := R.toFinset.exists_max_image Set.ncard ⟨P,Set.mem_toFinset.mpr ⟨pw,bad⟩⟩
  obtain ⟨qw,no⟩ := Set.mem_toFinset.mp good
  refine ⟨Q,qw,gw,no,?_⟩
  intro z hz zero
  refine (mem_center_iff _ _).mpr ⟨hz.1,?_⟩
  intro a aw
  by_contra nz
  have fresh : a ∉ Q := fun m ↦ nz (((mem_center_iff _ _).mp hz).2 _ m)
  have next := max (insert a Q) (Set.mem_toFinset.mpr ⟨Set.insert_subset aw qw,by rwa [pin_one hz zero nz]⟩)
  rw [Set.ncard_insert_of_notMem fresh] at next
  omega

theorem obstruction (bad : ¬ Regular (project U W)) :
    ∃ (L : Type) (_ : Fintype L) (g : L → E) (P : Set E), Fintype.card L ≤ 7 ∧
      Obstruction U W P g := by
  obtain ⟨L,fl,X,card,minor,fail⟩ := Tutte.tiny_obstruction bad
  obtain ⟨P,f,_,_,rfl⟩ := (Grid.readMinor _ _).mp minor
  let g : L → E := Subtype.val ∘ f
  have eq : Grid.pinRead (project U W) P f = copies (center U (Subtype.val '' P)) g := by
    ext x
    rw [Grid.mem_pinRead]
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,zero,rfl⟩
      refine ⟨z,(mem_center_iff _ _).mpr ⟨hz,?_⟩,rfl⟩
      rintro _ ⟨i,hi,rfl⟩
      exact zero i hi
    rintro ⟨z,hz,rfl⟩
    obtain ⟨mem,pins⟩ := (mem_center_iff _ _).mp hz
    exact ⟨_,mem_project.mpr ⟨z,mem,rfl⟩,fun i hi ↦ pins _ ⟨i,hi,rfl⟩,rfl⟩
  rw [eq] at fail
  have pw : Subtype.val '' P ⊆ W := by rintro _ ⟨i,_,rfl⟩; exact i.property
  obtain ⟨Q,obs⟩ := maximal_pin pw (fun i ↦ (f i).property) fail
  exact ⟨L,fl,g,Q,card,obs⟩

end Retain

end GroupOptimization.GeneralDeltaIP.Paper.S3
