import GeneralDeltaIP.AstraPlanar.Minimum
import GeneralDeltaIP.AstraPlanar.CornerDrawing
import GeneralDeltaIP.AstraPlanar.Runs

/-! # A uniform arithmetic program for both plane networks and the deletion -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Finset
variable {T : Table} {L : Layout} {Ω : Finset Triple} {l u : Triple} {ρ : ℕ} {f : Triple → ℤ}

open Certificates TrimodularIP.Program

def listed (e : Fin Ω.card ≃ Ω) (f : Triple → ℤ) (dom : ∀ q, q ∈ Ω ↔ Box l u q) : Table where
  size := Ω.card
  q := fun j ↦ (e j).val
  h := fun _ ↦ 0
  c := fun j ↦ f (e j).val
  valid := fun j ↦ ((dom _).mp (e j).property).1
  distinct := fun _ _ eq ↦ e.injective (Subtype.ext (congrArg Prod.fst eq))

theorem listed_given (e : Fin Ω.card ≃ Ω) (ne : Ω.Nonempty)
    (dom : ∀ q, q ∈ Ω ↔ Box l u q) (w : ∀ i, u i - l i ≤ 2 * ρ) (r : RootsOn l u f) :
    Given (listed e f dom) ρ l u f := by
  refine ⟨card_pos.mpr ne,⟨fun j ↦ (dom _).mp (e j).property,?_,fun _ ↦ le_rfl⟩,r.full,w⟩
  intro q h
  let x : Ω := ⟨q,(dom q).mpr h⟩
  exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x),congrArg (fun z : Ω ↦ f z) (e.apply_symm_apply x)⟩

theorem source_eq (e : Fin Ω.card ≃ Ω) (dom : ∀ q, q ∈ Ω ↔ Box l u q) :
    source Ω f e = input (listed e f dom) := by
  simp [source,input,Menu.input,listed,Value.groupIndex]

def asSet (i : Job) := univ.image i.T.q

theorem mem_asSet (i : Job) (q) : q ∈ asSet i ↔ Box i.lo i.hi q := by
  constructor
  · intro a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact i.h.costs.inBox j
  · intro a
    obtain ⟨j,eq,_⟩ := i.h.costs.attains _ a
    exact mem_image.mpr ⟨j,mem_univ _,eq⟩

def reply (i : Job) (out : Value) :=
  ∃ D : Data, out = D.encode ∧ Correct D i.R (asSet i) i.C

theorem realizations : Realizations := by
  let E := make Job.n Job.src Job.words
  have arg : Act E Job.src := Act.arg _ rfl
  choose L fit eq sub d using fun i : Job ↦ fits i.h
  have out := mapAct arg.fst arg fun _ z ↦ dataCode fit z
  have ok (i : Job) : reply i (data (L i)).encode :=
    ⟨_,rfl,certify i.h (mem_asSet i) (fit i) (eq i) (sub i) (d i)
      (GridFlow.outside _) (corners_outside _)⟩
  obtain ⟨q,a,b,run⟩ := Act.finish (N := Job.n) (src := Job.src) (h := Job.words)
    (accept := reply) out ok
  refine ⟨q,a,b,?_⟩
  intro Ω f e ρ l u _ ne dom w r
  let i : Job := ⟨listed e f dom,ρ,l,u,f,listed_given e ne dom w r⟩
  have s : asSet i = Ω := by ext x; exact (mem_asSet i x).trans (dom x).symm
  have src : source Ω f e = i.src := source_eq e dom
  rw [src]
  have tr := run i
  unfold reply at tr
  rw [s] at tr
  exact tr

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
