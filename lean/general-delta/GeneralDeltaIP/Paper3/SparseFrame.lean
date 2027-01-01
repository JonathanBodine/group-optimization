import GeneralDeltaIP.Paper3.SparseStar

/-!
# Column restrictions, matching contraction and the alphabet
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Switch (Rect Axis)
open Grid (readMinor mem_pinRead)

def bipartite (K : Type) [Field K] (n : ℕ) := Subdivision.tension K
  (Sum.inl ∘ (Prod.fst : Rect n n → Fin n)) (Sum.inr ∘ Prod.snd)

theorem frameMinor [Fintype V] [Fintype W] (A : R → Word K V) (a : I → R) (b : W → V)
    (ia : Injective a) (ib : Injective b) :
    HasMinor (frame A) (frame fun i j ↦ A (a i) (b j)) := by
  let P : Set (V ⊕ R) := Sum.inl '' (Set.range b)ᶜ
  let f := Sum.map b a
  let B : I → Word K W := fun i j ↦ A (a i) (b j)
  have off (i) : f i ∉ P := by
    rcases i with j|i
    · rintro ⟨v,hv,eq⟩
      exact hv ⟨j,(Sum.inl.inj eq).symm⟩
    rintro ⟨v,_,eq⟩
    exact Sum.inl_ne_inr eq
  have restrict (y : Word K V) (zero : ∀ v ∉ Set.range b, y v = 0) :
      Sum.elim y (readings A y) ∘ f =
        Sum.elim (y ∘ b) (readings B (y ∘ b)) := by
    funext i
    rcases i with j|i
    · rfl
    change A (a i) ⬝ᵥ y = B i ⬝ᵥ (y ∘ b)
    symm
    exact Fintype.sum_of_injective b ib _ _
      (fun v hv ↦ by rw [zero v hv,mul_zero]) (fun _ ↦ rfl)
  refine (readMinor _ _).mpr ⟨P,f,ib.sumMap ia,off,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,pin,rfl⟩
    exact ⟨y ∘ b,(restrict y (fun v hv ↦ pin _ ⟨v,hv,rfl⟩)).symm⟩
  rintro ⟨w,rfl⟩
  let y := (Set.range b).indicator (extend b w 0)
  have zero : ∀ v ∉ Set.range b, y v = 0 := fun _ hv ↦ Set.indicator_of_notMem hv _
  have back : y ∘ b = w := funext fun j ↦
    (Set.indicator_of_mem (Set.mem_range_self j) _).trans (ib.extend_apply w 0 j)
  refine ⟨_,⟨y,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact zero v hv
  change Sum.elim y (readings A y) ∘ f = Sum.elim w (readings B w)
  rw [restrict y zero,back]

theorem matchMinor (K : Type) [Field K] (n : ℕ) : HasMinor (bipartite K n) (full K n) := by
  let P : Set (Rect n n) := {e | e.1 = e.2}
  let f : Clique.Edge n → Rect n n := Subtype.val
  have inj : Injective f := Subtype.val_injective
  refine (readMinor _ _).mpr ⟨P,f,inj,fun e ↦ e.property.ne,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,pin,rfl⟩
    have same (i : Fin n) : p (.inr i) = p (.inl i) := sub_eq_zero.mp (pin (i,i) rfl)
    refine ⟨p ∘ Sum.inl,?_⟩
    funext e
    change p (.inl e.val.2) - p (.inl e.val.1) = p (.inr e.val.2) - p (.inl e.val.1)
    rw [same]
  rintro ⟨u,rfl⟩
  refine ⟨_,⟨Sum.elim u u,rfl⟩,?_,rfl⟩
  rintro ⟨i,j⟩ eq
  change i = j at eq
  change u j - u i = 0
  rw [eq,sub_self]


theorem frame_rank [Fintype V] (A : R → Word K V) :
    finrank K (frame A) = Fintype.card V := by
  unfold frame
  rw [LinearMap.finrank_range_of_inj,Module.finrank_fintype_fun_eq_card]
  intro x y h
  exact funext fun i ↦ congrFun h (.inl i)

theorem Palette.entry [Fintype V] {A : R → Word K V} (h : Palette (frame A) C)
    (i : R) (v : V) : A i v ∈ insert 0 C := by
  by_cases hz : A i v = 0
  · simp [hz]
  let B : Unit → Word K Unit := fun _ _ ↦ A i v
  let x : Word K (Unit ⊕ Unit) := Sum.elim 1 (readings B 1)
  have minor : HasMinor (frame A) (frame B) :=
    frameMinor A (fun _ ↦ i) (fun _ ↦ v) (injective_of_subsingleton _) (injective_of_subsingleton _)
  have val : x (.inr ()) = A i v := by
    change B () ⬝ᵥ (1 : Word K Unit) = _
    simp [dotProduct,B]
  have one : x (.inl ()) = 1 := rfl
  have hit := (h _ minor (by simp [frame_rank]) x ⟨1,rfl⟩ (.inr ()) (.inl ())
    (val ▸ hz) (by simp [one])).1
  rw [val,one,div_one] at hit
  exact mem_insert_of_mem hit

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
