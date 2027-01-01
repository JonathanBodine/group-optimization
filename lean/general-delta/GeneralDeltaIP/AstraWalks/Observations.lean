import GeneralDeltaChallenges.AstraWalksCells
import GroupOptimization.Minimization.CandidatePrograms

/-! # Boolean combinations via representatives of observation classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {B : List (Mask n)} {A : Mask n}

def tuples (B : List (Mask n)) : ℕ → List (List (Mask n))
  | 0 => [[]]
  | k+1 => tuples B k ++ (B.product (tuples B k)).map (fun p ↦ p.1 :: p.2)

theorem mem_tuples {L : List (Mask n)} :
    L ∈ tuples B K ↔ L.length ≤ K ∧ ∀ b ∈ L, b ∈ B := by
  induction K generalizing L with
  | zero => cases L <;> simp [tuples]
  | succ k ih =>
    cases L with
    | nil => simp [tuples,ih]
    | cons b L =>
      simp only [tuples,List.mem_append,List.mem_map,Prod.exists,ih,
        List.cons.injEq,List.length_cons,List.forall_mem_cons]
      constructor
      · rintro (⟨l,p⟩|⟨a,L',d,rfl,rfl⟩)
        · exact ⟨by omega,p⟩
        obtain ⟨m,t⟩ := List.mem_product.mp d
        obtain ⟨l,p⟩ := ih.mp t
        exact ⟨by omega,m,p⟩
      rintro ⟨l,m,p⟩
      exact Or.inr ⟨_,_,List.mem_product.mpr ⟨m,ih.mpr ⟨by omega,p⟩⟩,rfl,rfl⟩

def same (L : List (Mask n)) (x y : Fin n) := ∀ j, x ∈ L.get j ↔ y ∈ L.get j

def collect (L : List (Mask n)) (R : Mask n) :=
  univ.filter fun x ↦ ∃ y ∈ R, same L x y

def stages (B : List (Mask n)) (K : ℕ) :=
  ((tuples B K).product (choices (List.finRange n) (2^K))).map (fun p ↦ collect p.1 p.2)

theorem depends (L : List (Mask n)) (R : Mask n) : Depends L.toFinset (collect L R) := by
  intro x y h
  have t (z) : same L x z ↔ same L y z := by
    unfold same
    exact forall_congr' fun j ↦ iff_congr (h _ (List.mem_toFinset.mpr (List.get_mem ..))) Iff.rfl
  simp only [collect,mem_filter,mem_univ,true_and,t]

theorem reps (L : List (Mask n)) (h : Depends L.toFinset A) :
    ∃ R : Mask n, R.card ≤ 2^L.length ∧ collect L R = A := by
  let code (x : Fin n) (i : Fin L.length) := decide (x ∈ L.get i)
  let T := A.image code
  have ex (y : T) : ∃ x ∈ A, code x = y.val := mem_image.mp y.property
  choose f m e using ex
  let R := univ.image f
  have count : R.card ≤ 2^L.length := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe]
    simpa using card_le_univ T
  refine ⟨R,count,?_⟩
  ext x
  rw [collect,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨y,p,s⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp p
    refine (h x (f j) ?_).mpr (m j)
    intro b g
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp g)
    exact s i
  intro p
  let y : T := ⟨code x,mem_image_of_mem _ p⟩
  refine ⟨f y,mem_image_of_mem _ (mem_univ _),fun j ↦ ?_⟩
  have u : code (f y) j = code x j := congrFun (e y) j
  simpa [code] using u.symm

theorem enumerated {basic : Mask n → Prop} (h : ∀ A, A ∈ B ↔ basic A) :
    A ∈ stages B K ↔ Form basic K A := by
  constructor
  · intro p
    obtain ⟨⟨L,R⟩,m,rfl⟩ := List.mem_map.mp p
    obtain ⟨d,g⟩ := mem_tuples.mp (List.mem_product.mp m).1
    exact ⟨L.toFinset,L.toFinset_card_le.trans d,fun b t ↦ (h b).mp (g b (List.mem_toFinset.mp t)),
      depends L R⟩
  rintro ⟨D,l,b,t⟩
  obtain ⟨R,c,u⟩ := reps D.toList (by simpa using t)
  refine List.mem_map.mpr ⟨(D.toList,R),List.mem_product.mpr ⟨mem_tuples.mpr ⟨by simpa,?_⟩,
    mem_choices (by simp) (c.trans (Nat.pow_le_pow_right (by decide) (by simpa)))⟩,u⟩
  exact fun x m ↦ (h _).mpr (b x (mem_toList.mp m))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
