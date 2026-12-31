import GeneralDeltaIP.CliqueRead.Basic
import GeneralDeltaIP.GroupLaws.Basic
import GeneralDeltaIP.CliqueScalarGraph.Basic

/-! # Actual edge readings in the quotient by the pin pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

variable [Fintype E] [Fintype M] {f : Bits E →ₗ[ZMod 2] Bits M}
    {tag : E → C} {p : M → M} {x : Bits E}

omit [Fintype E] in
theorem Classes.evaluate (cls : Classes A P tag f p)
    (y : Bits M) (hy : y ∈ dual (pinTrace A P f)) :
    ∃ σ : Bits M, ∀ z, z ⬝ᵥ y = collapse p z ⬝ᵥ σ := by
  let g := dotProductBilin (ZMod 2) (ZMod 2) y
  have kill (z : Bits M) (_ : z ∈ (⊤ : Space M)) (h : collapse p z = 0) : g z = 0 :=
    (dotProduct_comm y z).trans (mem_dual.mp hy _ (cls.ker.le (LinearMap.mem_ker.mpr h)))
  obtain ⟨σ,ok⟩ := Scalar.potential kill
  exact ⟨σ,fun z ↦ (dotProduct_comm _ _).trans (ok z Submodule.mem_top)⟩

omit [Fintype E] in
theorem Classes.lift (cls : Classes A P tag f p) (σ : Bits M) :
    ∃ y ∈ dual (pinTrace A P f), ∀ z, z ⬝ᵥ y = collapse p z ⬝ᵥ σ := by
  let g := (dotProductBilin (ZMod 2) (ZMod 2) σ).comp (collapse p)
  have kill (z : Bits M) (_ : z ∈ (⊤ : Space M)) (h : (LinearMap.id : Bits M →ₗ[ZMod 2] Bits M) z = (0 : Bits M)) :
      g z = 0 := by rw [show z = 0 from h,map_zero]
  obtain ⟨y,ok⟩ := Scalar.potential kill
  have val (z) : z ⬝ᵥ y = collapse p z ⬝ᵥ σ :=
    (ok z Submodule.mem_top).symm.trans (dotProduct_comm _ _)
  refine ⟨y,mem_dual.mpr ?_,val⟩
  intro z hz
  rw [val z,LinearMap.mem_ker.mp (cls.ker.ge hz),zero_dotProduct]

omit [Fintype M] in
theorem LocalWord.dot {w : Bits E} {e : E} (word : LocalWord A P tag e w)
    (hx : x ∈ center W P) : w ⬝ᵥ x = x e := by
  rw [dotProduct,Finset.sum_eq_single e]
  · rw [word.2.1,one_mul]
  · intro i _ ne
    by_cases eq : w i = 0
    · rw [eq,zero_mul]
    have mem : i ∈ P := (word.2.2 eq).1.resolve_left ne
    rw [(Wing.mem_center_iff.mp hx).2 _ mem,mul_zero]
  simp

theorem classGraph : ClassGraph := by
  intro E M C _ _ A W P tag f p n q w a b duality cls spec words
  have eq (x : Bits E) (hx : x ∈ center W P) (y : Bits M) (h : Reads A f x y)
      (σ : Bits M) (val : ∀ z, z ⬝ᵥ y = collapse p z ⬝ᵥ σ) :
      Replication.read (ZMod 2) q x = cuts (p ∘ a) (p ∘ b) σ := by
    funext e
    obtain ⟨loc,_,fw⟩ := words e
    rw [Replication.read_apply,← loc.dot hx,h _ loc.1,val,fw,collapse_pair,ScalarChoices.pair_dot]
    rfl
  obtain ⟨find,lift⟩ := readPins A W P f duality
  rw [← spec.2.2]
  apply le_antisymm
  · rintro _ ⟨σ,rfl⟩
    obtain ⟨y,hy,val⟩ := cls.lift σ
    obtain ⟨x,hx,h⟩ := lift y hy
    exact ⟨x,hx,eq x hx y h σ val⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,h⟩ := find x hx
  obtain ⟨σ,val⟩ := cls.evaluate y hy
  exact ⟨σ,(eq x hx y h σ val).symm⟩

end GroupOptimization.GeneralDeltaIP.Clique
