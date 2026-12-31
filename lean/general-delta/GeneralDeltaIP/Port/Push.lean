import GeneralDeltaChallenges.SparseRepair
import GeneralDeltaIP.Glue.Section
import GeneralDeltaIP.Port.Reading

/-! # Push a sparse equation through a single matching

The pushed equation agrees on every locally admissible word, whether
or not the right component is in the actual space. This is the support
argument in the simultaneous charge of c388fcad589b5103.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary.Port

variable {ι κ μ : Type} {k : ℕ} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V : Submodule (ZMod 2) (κ → ZMod 2)} {a : μ → ι} {b : μ → κ}
variable (f : (ι ⊕ κ → ZMod 2) →ₗ[ZMod 2] ZMod 2)

def left : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  f.comp ((joinWords (ZMod 2) ι κ).comp (LinearMap.inl _ _ _))

def right : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  f.comp ((joinWords (ZMod 2) ι κ).comp (LinearMap.inr _ _ _))

theorem split (z : ι ⊕ κ → ZMod 2) :
    f z = left f (z ∘ Sum.inl) + right f (z ∘ Sum.inr) := by
  change f z = f (Sum.elim (z ∘ Sum.inl) 0) + f (Sum.elim 0 (z ∘ Sum.inr))
  rw [← map_add]
  congr 1
  funext i
  cases i <;> simp

theorem push (ha : Reads P a) (hs : SparseEquation k f)
    (hf : matching P V a b ≤ LinearMap.ker f) :
    ∃ g : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2, SparseEquation k g ∧
      ∀ z : ι ⊕ κ → ZMod 2, z ∘ Sum.inl ∈ P →
        (∀ j, z (.inl (a j)) = z (.inr (b j))) → g (z ∘ Sum.inr) = f z := by
  classical
  obtain ⟨S,hS,hzero⟩ := hs
  have hright (y : κ → ZMod 2) (hy : ∀ j ∈ S.toRight, y j = 0) : right f y = 0 := by
    apply hzero (Sum.elim 0 y)
    rintro (i | j) h
    · rfl
    · exact hy j (Finset.mem_toRight.mpr h)
  by_cases hleft : ∀ x ∈ P, left f x = 0
  · refine ⟨right f,⟨S.toRight,Finset.card_toRight_le.trans hS,hright⟩,fun z hz _ ↦ ?_⟩
    rw [split f z,hleft _ hz,zero_add]
  have hpriv (x) (hx : x ∈ P) (h : ∀ j, x (a j) = 0) : left f x = 0 :=
    LinearMap.mem_ker.mp (hf ((mem_matching (x := Sum.elim x 0)).mpr
      ⟨mem_directSum.mpr ⟨hx,V.zero_mem⟩,h⟩))
  obtain ⟨j,hj⟩ := (ha (left f) hpriv).resolve_left hleft
  have hpos : 0 < S.toLeft.card := by
    by_contra! hn
    apply hleft
    intro x _
    apply hzero (Sum.elim x 0)
    rintro (i | t) h
    · exact (hn.not_gt (Finset.card_pos.mpr ⟨i,Finset.mem_toLeft.mpr h⟩)).elim
    · rfl
  refine ⟨LinearMap.proj (b j) + right f,⟨insert (b j) S.toRight,?_,?_⟩,?_⟩
  · apply (Finset.card_insert_le ..).trans
    have := Finset.card_toLeft_add_card_toRight (u := S)
    omega
  · intro y hy
    change y (b j) + right f y = 0
    rw [hy _ (Finset.mem_insert_self ..),hright y (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)),
      zero_add]
  · intro z hz hm
    rw [split f z,hj _ hz]
    change z (.inr (b j)) + _ = z (.inl (a j)) + _
    rw [hm j]

end GroupOptimization.GeneralDeltaIP.Binary.Port
