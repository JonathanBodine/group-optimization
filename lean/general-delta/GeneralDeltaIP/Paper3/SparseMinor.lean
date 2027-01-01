import GeneralDeltaChallenges.Paper3Sparse
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.GridGood.Results
import GeneralDeltaIP.GridTransfer.Basic

/-!
# Signed read minors, distance and the finite palette
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

@[simp] theorem orient_apply (s : E → Bool) (x : E → K) (i) :
    orient K s x i = if s i then -x i else x i := rfl

@[simp] theorem twice (s : E → Bool) (x : E → K) :
    orient K s (orient K s x) = x := by
  funext e
  cases h : s e <;> simp [h]

theorem mem_turn {s : E → Bool} {x : E → K} :
    x ∈ turn s U ↔ orient K s x ∈ U := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [twice]
  intro h
  exact ⟨_,h,twice _ _⟩

@[simp] theorem turn_turn (s : E → Bool) (U : Code K E) : turn s (turn s U) = U := by
  ext
  rw [mem_turn,mem_turn,twice]

@[simp] theorem idle (U : Code K E) : turn (fun _ ↦ false) U = U := by
  ext x
  rw [mem_turn,show orient K (fun _ : E ↦ false) x = x from rfl]

theorem merge (s t : E → Bool) (U : Code K E) :
    turn s (turn t U) = turn (fun e ↦ xor (s e) (t e)) U := by
  ext x
  have same : orient K t (orient K s x) = orient K (fun e ↦ xor (s e) (t e)) x := by
    funext e
    cases h : s e <;> cases g : t e <;> simp [h,g]
  rw [mem_turn,mem_turn,same,mem_turn]

theorem turn_rank [Fintype E] (s : E → Bool) (U : Code K E) :
    finrank K (turn s U) = finrank K U := by
  have le (W : Code K E) : finrank K (turn s W) ≤ finrank K W := Submodule.finrank_map_le _ _
  exact le_antisymm (le _) (by have hh := le (turn s U); rwa [turn_turn] at hh)

theorem turn_minor (s : E → Bool) (h : HasMinor U Y) : sMinor (turn s U) Y := by
  obtain ⟨P,f,inj,off,rfl⟩ := (Grid.readMinor _ _).mp h
  refine ⟨s ∘ f,(Grid.readMinor _ _).mpr ⟨P,f,inj,off,?_⟩⟩
  ext x
  rw [Grid.mem_pinRead,mem_turn,Grid.mem_pinRead]
  have keep (z : E → K) (zero : ∀ e ∈ P, z e = 0) (e) (he : e ∈ P) :
      orient K s z e = 0 := by simp [zero e he]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    exact ⟨_,mem_turn.mp hy,keep _ zero,rfl⟩
  rintro ⟨z,hz,zero,eq⟩
  exact ⟨_,⟨z,hz,rfl⟩,keep _ zero,(congrArg (orient K (s ∘ f)) eq).trans (twice _ _)⟩

theorem unsigned (h : HasMinor U Y) : sMinor U Y := ⟨fun _ ↦ false,by rwa [idle]⟩

theorem sMinor.trans (h : sMinor U Y) (g : sMinor Y Z) : sMinor U Z := by
  obtain ⟨s,hit⟩ := h
  obtain ⟨t,next⟩ := g
  obtain ⟨b,ready⟩ := turn_minor s next
  rw [merge] at ready
  exact ⟨_,hit.trans ready⟩

theorem sMinor.symm (s : E → Bool) (U : Code K E) : sMinor (turn s U) U :=
  ⟨s,Minor.refl.has⟩

theorem sMinor.forward (s : E → Bool) (U : Code K E) : sMinor U (turn s U) :=
  ⟨s,by rw [turn_turn]; exact Minor.refl.has⟩

theorem Palette.below (pal : Palette U C) (h : sMinor U Y) : Palette Y C := by
  intro J _ Z hit dim x hx i j hi hj
  obtain ⟨s,minor⟩ := h.trans (unsigned hit)
  have nz (k) (ne : x k ≠ 0) : orient K s x k ≠ 0 := by
    cases eq : s k <;> simp [eq,ne]
  have pair := pal _ minor ((turn_rank _ _).trans dim) _ ⟨x,hx,rfl⟩ i j (nz i hi) (nz j hj)
  cases l : s i <;> cases r : s j <;>
    simp only [orient_apply,l,r,ite_true,Bool.false_eq_true,ite_false,neg_div,div_neg,neg_neg] at pair <;>
    first | exact pair | exact pair.symm

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
