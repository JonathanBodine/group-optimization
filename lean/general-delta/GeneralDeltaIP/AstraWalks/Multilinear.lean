import GeneralDeltaChallenges.AstraWalksTests
import GeneralDeltaIP.AstraWalks.Pfaffians

/-! # Extending weighted identities from standard columns to arbitrary vectors -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {side : P → Bool} {K : Type} [Field K] {ρ : G}
variable [Fintype P] [CharZero K] {J : Type} [Fintype J] {B : J → Matrix P P K}

def standard (K : Type) [Field K] (i : P) : P → K := Pi.single i 1

def weighted (B : J → Matrix P P K) (a : J → K) (L : List (P → K)) :=
  ∑ j, a j * pf (pairing (bilinear (B j))) L

omit [CharZero K] in
private theorem slot (sk : ∀ j, Skew (pairing (bilinear (B j)))) (a : J → K)
    (X Y : List (P → K)) : ∃ f : (P → K) →ₗ[K] K, ∀ v, f v = weighted B a (X ++ v :: Y) := by
  have lin (v w : P → K) (c : K) : weighted B a (X ++ (v+c • w) :: Y) =
      weighted B a (X ++ v :: Y) + c * weighted B a (X ++ w :: Y) := by
    rw [weighted,weighted,weighted,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [Wick.shift (sk j),Wick.shift (sk j) v,Wick.shift (sk j) w,
      Wick.linear (bilinear (B j))]
    ring
  have add (v w : P → K) : weighted B a (X ++ (v+w) :: Y) =
      weighted B a (X ++ v :: Y) + weighted B a (X ++ w :: Y) := by simpa using lin v w 1
  have z : weighted B a (X ++ 0 :: Y) = 0 := by
    have h := add 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  exact ⟨{toFun := fun v ↦ weighted B a (X ++ v :: Y)
          map_add' := add
          map_smul' := fun c v ↦ by simpa [z] using lin 0 v c},fun _ ↦ rfl⟩

private theorem repeated (A : Matrix P P K) (s : Skew (pairing (bilinear A))) (L : List P)
    (h : ¬ L.Nodup) : pf (pairing (bilinear A)) (L.map (standard K)) = 0 := by
  have each (L : List P) (n : ¬ L.Nodup) : ∃ X i Y, L = X ++ i :: Y ∧ i ∈ Y := by
    induction L with
    | nil => simp at n
    | cons x L ih =>
      by_cases m : x ∈ L
      · exact ⟨[],x,L,rfl,m⟩
      obtain ⟨X,i,Y,e,b⟩ := ih fun d ↦ n (List.nodup_cons.mpr ⟨m,d⟩)
      exact ⟨x::X,i,Y,by rw [e]; rfl,b⟩
  obtain ⟨X,i,Y,rfl,b⟩ := each L h
  rw [List.map_append,List.map_cons,Wick.shift s,repeat_zero s,mul_zero]
  exact List.mem_append_right _ (List.mem_map_of_mem b)

theorem extend_tests (sk : ∀ j, Skew (pairing (bilinear (B j)))) (a : J → K)
    (allow : List Bool → Prop)
    (zero : ∀ L : List P, L.Nodup → allow (L.map side) →
      ∑ j, a j * pf (fun x y ↦ B j x y) L = 0)
    (U : List (Column K side)) (ok : allow (U.map Sigma.fst)) :
    ∑ j, a j * pf (test (B j)) U = 0 := by
  suffices ∀ L : List P, allow (L.map side ++ U.map Sigma.fst) →
      weighted B a (L.map (standard K) ++ U.map pad) = 0 by
    have h := this [] ok
    simp [weighted,pf_map,pairing,bilinear] at h
    exact h
  clear ok
  induction U with
  | nil =>
    intro L h
    simp only [List.map_nil,List.append_nil] at h ⊢
    by_cases n : L.Nodup
    · simpa [weighted,pf_map,pairing,bilinear,standard] using zero L n h
    exact sum_eq_zero fun j _ ↦ by rw [repeated _ (sk j) L n,mul_zero]
  | cons v U ih =>
    intro L h
    obtain ⟨f,e⟩ := slot sk a (L.map (standard K)) (U.map pad)
    have eq : pad v = ∑ i : P, pad v i • standard K i := by
      ext i
      simp [standard,Pi.single_apply]
    rw [List.map_cons,← e,eq,map_sum]
    refine sum_eq_zero ?_
    intro i _
    rw [map_smul]
    by_cases m : side i = v.1
    · rw [e]
      have z := ih (L ++ [i]) (by simpa [m] using h)
      simpa using congrArg (fun t ↦ pad v i • t) z
    simp [pad,m]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
