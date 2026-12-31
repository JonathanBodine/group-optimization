import GeneralDeltaIP.MarkFlags.Single
import GeneralDeltaIP.FlagChain.Results
import GeneralDeltaIP.Flags.Grade

/-! # One nonregular layer per disjoint bad wing

A flag adds the pads in order. The reading of each graded minor on its
new pad decodes to the augmented block, so no such layer is regular.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Wing Replication
open scoped Classical

namespace Layers

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {D : Fin n → Set ι} {g : Fin n → Ports ι} {f : Fin n → Fin 3 → ι}

def stages (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (k : ℕ) : Set ι :=
  {a | ∃ i : Fin n, i.val < k ∧ a ∈ pad D f i}

theorem mono (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) : Monotone (stages D f) := by
  rintro j k le a ⟨i,hi,ha⟩
  exact ⟨i,hi.trans_le le,ha⟩

theorem fresh (lay : Layout D f) (i : Fin n) {a : ι} (ha : a ∈ pad D f i) :
    a ∈ stages D f (i.val+1) \ stages D f i.val := by
  refine ⟨⟨i,Nat.lt_succ_self _,ha⟩,?_⟩
  rintro ⟨j,lt,hj⟩
  exact Set.disjoint_left.mp (lay.separate j i (Fin.ne_of_lt lt)) hj ha

def index (lay : Layout D f) (i : Fin n) :
    D i ⊕ Fin 3 → ↥(stages D f (i.val+1) \ stages D f i.val) :=
  Sum.elim (fun a ↦ ⟨a.val,fresh lay i (.inl a.property)⟩)
    (fun j ↦ ⟨f i j,fresh lay i (.inr ⟨j,rfl⟩)⟩)

theorem describes (lay : Layout D f)
    (ports : ∀ j, Boundary B (D j) (g j) ∧ Local (D j) (g j))
    (b : Fin n → Bool) (i : Fin n) :
    Describes B (D i) (g i) (b i) (copies (Flag.grade (assembly B D f g (shape b))
      (stages D f i.val) (stages D f (i.val+1))) (index lay i)) := by
  intro x
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,hu,_,val⟩ := Flag.mem_grade.mp hw
    obtain ⟨_,proj,law⟩ := mem_assembly.mp hu
    obtain ⟨y,hy,eq⟩ := mem_project.mp (proj i)
    have same (a) (ha : a ∈ D i) : y a = u a := congrFun eq ⟨a,ha⟩
    refine ⟨y,hy,fun a ↦ (same _ a.property).trans (val (index lay i (.inl a))),fun j ↦ ?_⟩
    have extval : u ∘ f i = read (ZMod 2) (index lay i) w ∘ Sum.inr :=
      funext fun k ↦ val (index lay i (.inr k))
    rw [(ports i).2 _ _ same,← extval]
    exact (law i).2 j
  rintro ⟨y,hy,block,eq⟩
  obtain ⟨u,hu,off,inside,extval⟩ := assemble lay ports hy eq
  refine mem_copies.mpr ⟨restrictCoords (ZMod 2) _ u,Flag.mem_grade.mpr
    ⟨u,hu,fun a ha ↦ off a (fun h ↦ (fresh lay i h).2 ha),fun _ ↦ rfl⟩,?_⟩
  funext j
  cases j with
  | inl a => exact (inside _ a.property).trans (block a)
  | inr k => exact extval k

end Layers

theorem manyFlags : ManyFlags := by
  intro ι _ n B D f g b lay bad ports
  apply Flag.chain_le _ _ n (Layers.mono D f)
  intro k hk reg
  let i : Fin n := ⟨k,hk⟩
  exact (bad i).2 ((Layers.describes lay ports b i).augment (ports i).1
    (regular (Layers.index lay i) reg))

end GroupOptimization.GeneralDeltaIP.Mark
