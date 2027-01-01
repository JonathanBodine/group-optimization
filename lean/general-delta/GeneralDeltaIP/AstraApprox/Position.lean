import GeneralDeltaIP.AstraApprox.Step

/-! # Theorem B. Record a coordinate minor by two sets of original labels. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Route

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication Cuts


variable {n : ℕ} {K : Type} [Field K] {U : Submodule K (Fin n → K)}

theorem mem_segment {X : Finset (Fin n)} {p : Bool} {x : Fin X.card → K} :
    x ∈ segment U X p ↔ ∃ u ∈ U,
        (p = true → ∀ i ∉ X, u i = 0) ∧ u ∘ X.orderEmbOfFin rfl = x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    cases p
    · obtain ⟨u,hu,rfl⟩ := mem_project.mp (show y ∈ project U (↑X) from hy)
      exact ⟨u,hu,by simp,rfl⟩
    obtain ⟨u,hu,eq,rfl⟩ := mem_sectionSpace.mp (show y ∈ sectionSpace U (↑X) from hy)
    exact ⟨u,hu,fun _ i hi ↦ congrFun eq ⟨i,hi⟩,rfl⟩
  rintro ⟨u,hu,h,rfl⟩
  refine ⟨restrictCoords K (↑X) u,?_,rfl⟩
  cases p
  · exact mem_project.mpr ⟨u,hu,rfl⟩
  exact mem_sectionSpace.mpr ⟨u,hu,funext fun i ↦ h rfl i i.2,rfl⟩

/-- We first set coordinates outside free to zero. Then we keep the
listed labels, in order. No rational numbers are stored between rounds. -/
structure Position (n : ℕ) where
  m : ℕ
  live : Fin m → Fin n
  pos : 0 < m
  ordered : StrictMono live
  free : Finset (Fin n)
  valid : ∀ i, live i ∈ free

namespace Position

variable (s : Position n)

abbrev root (h : 0 < n) : Position n :=
  ⟨n,id,h,strictMono_id,univ,fun _ ↦ mem_univ _⟩

def pick (i : Fin s.m) : Fin s.free.card :=
  (s.free.orderIsoOfFin rfl).symm ⟨s.live i,s.valid i⟩

@[simp] theorem label_pick (i : Fin s.m) : s.free.orderEmbOfFin rfl (s.pick i) = s.live i :=
  congrArg Subtype.val ((s.free.orderIsoOfFin rfl).apply_symm_apply _)

def minor (U : Submodule K (Fin n → K)) :=
  copies (segment U s.free true) s.pick

theorem mem_minor {x : Fin s.m → K} :
    x ∈ s.minor U ↔ ∃ u ∈ U, (∀ i ∉ s.free, u i = 0) ∧ u ∘ s.live = x := by
  have eq : s.free.orderEmbOfFin rfl ∘ s.pick = s.live := funext s.label_pick
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,hu,h,rfl⟩ := mem_segment.mp hy
    exact ⟨u,hu,h rfl,congrArg (u ∘ ·) eq.symm⟩
  rintro ⟨u,hu,h,rfl⟩
  exact ⟨u ∘ s.free.orderEmbOfFin rfl,mem_segment.mpr ⟨u,hu,fun _ ↦ h,rfl⟩,congrArg (u ∘ ·) eq⟩

@[simp] theorem minor_root (h : 0 < n) (U : Submodule K (Fin n → K)) :
    (root h).minor U = U := by
  ext x
  rw [mem_minor]
  simp [root]

def remaining (X : Finset (Fin s.m)) (p : Bool) :=
  if p then s.free \ (Xᶜ.image s.live) else s.free

theorem mem_remaining (X : Finset (Fin s.m)) (p : Bool) (i : Fin n) :
    i ∈ s.remaining X p ↔ i ∈ s.free ∧ (p = true → ∀ j ∉ X, s.live j ≠ i) := by
  cases p <;> simp [remaining]

abbrev child (X : Finset (Fin s.m)) (p : Bool) (h : 0 < X.card) : Position n where
  m := X.card
  live := s.live ∘ X.orderEmbOfFin rfl
  pos := h
  ordered := s.ordered.comp (X.orderEmbOfFin rfl).strictMono
  free := s.remaining X p
  valid i := (s.mem_remaining X p _).mpr ⟨s.valid _,fun _ _ hj eq ↦ hj
    ((s.ordered.injective eq).symm ▸ (show X.orderEmbOfFin rfl i ∈ X from (X.orderIsoOfFin rfl i).2))⟩

theorem child_minor (X : Finset (Fin s.m)) (p : Bool) (h : 0 < X.card)
    (U : Submodule K (Fin n → K)) :
    (s.child X p h).minor U = segment (s.minor U) X p := by
  ext x
  rw [mem_minor,mem_segment]
  constructor
  · rintro ⟨u,hu,hz,rfl⟩
    have e : u ∘ s.live ∈ s.minor U := (s.mem_minor).mpr ⟨u,hu,fun i hi ↦
      hz i (fun he ↦ hi ((s.mem_remaining X p i).mp he).1),rfl⟩
    exact ⟨_,e,fun hp i hi ↦ hz (s.live i)
      (fun he ↦ ((s.mem_remaining X p _).mp he).2 hp i hi rfl),rfl⟩
  rintro ⟨v,hv,hp,rfl⟩
  obtain ⟨u,hu,hz,rfl⟩ := (s.mem_minor).mp hv
  refine ⟨u,hu,?_,rfl⟩
  intro i he
  by_cases hi : i ∈ s.free
  · by_contra hn
    exact he ((s.mem_remaining X p i).mpr ⟨hi,fun e j hj eq ↦ hn (eq ▸ hp e j hj)⟩)
  exact hz _ hi

def encode := Value.pair (PathTest.points s.live) (.mask s.free)

end Position

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
