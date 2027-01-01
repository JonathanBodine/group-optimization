import GeneralDeltaIP.AstraWalks.Costs
import GeneralDeltaIP.MaximalUp.Results
import GeneralDeltaIP.Paper5.Common
import GeneralDeltaIP.Paper5.Slice

/-! # P.6. A maximal passing up-set with fewer than n₀ omitted maximal profiles. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

open private frontier price retained_eq enlarge unary enlarged_up Frontier.omitted Frontier.cover
  from GeneralDeltaIP.MaximalUp.Results

variable {V : Type} [Fintype V] [DecidableEq V] {r D : ℕ} {q : Fin r → ℕ}
  {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}

theorem together (pr : ∀ i, (q i).Prime) (g : (i : Fin r) → Finset V → ZMod (q i))
    (deg : ∀ i, Degree D (g i)) (P : Finset V)
    (big : (List.ofFn q).foldl (cubeStep D 1) 1 ≤ P.card) :
    ∃ Y ⊆ P, Y.Nonempty ∧ ∀ i, g i Y = g i ∅ := by
  let qs := List.ofFn q
  have len : qs.length = r := by simp [qs]
  let e := finCongr len
  have val (i : Fin qs.length) : q (e i) = qs.get i := by
    simp [qs,e,Fin.cast]
  choose f df eq using fun i ↦ reindex (val i) (fun _ : Fin 1 ↦ g (e i)) (fun _ ↦ deg _)
  let a := Function.Embedding.subtype (fun v ↦ v ∈ P)
  have prime (p) (hp : p ∈ qs) : p.Prime := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact pr j
  obtain ⟨X,ne,h⟩ := commonValue D 1 qs prime (V := P) (by rwa [Fintype.card_coe])
    (fun i j T ↦ f i j (T.map a)) (fun i j ↦ substitution (df i j) (embedUnary a))
  refine ⟨X.map a,?_,ne.map,?_⟩
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact x.property
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact eq i (X.map a) (fun k ↦ by simpa using h i k) 0

theorem sharpFrontier (pr : ∀ i, (q i).Prime) (g : (i : Fin r) → Finset V → ZMod (q i))
    (deg : ∀ i, Degree D (g i)) (h : Reward L F) (nonneg : 0 ≤ M)
    (cap : ∀ X ∈ L, F X ≤ M) :
    let n := (List.ofFn q).foldl (cubeStep D 1) 1
    ∃ B P : Finset V, Up (rows L F) B ∧ (∀ i, g i B = g i ∅) ∧ -(n:ℚ)*M ≤ F B ∧
      P.card < n ∧ ∀ X ∈ rows L F, Disjoint X P → X ⊆ B := by
  intro n
  let R := rows L F
  let C := L.filter fun B ↦ Up R B ∧ ∀ i, g i B = g i ∅
  have empty : ∅ ∈ C := mem_filter.mpr ⟨h.empty, by simp [Up], fun _ ↦ rfl⟩
  obtain ⟨B, hb, maximal⟩ := C.exists_max_image card ⟨∅, empty⟩
  obtain ⟨_, up, value⟩ := mem_filter.mp hb
  obtain ⟨P, hp⟩ := frontier R B
  have small : P.card < n := by
    by_contra! big
    obtain ⟨S, sub, ne, same⟩ := together pr (fun i X ↦ g i (enlarge R B P X))
      (fun i ↦ substitution (deg i) (unary hp)) P big
    have eq : enlarge R B P ∅ = B := by simp [enlarge]
    have raised := enlarged_up up P S
    have good : enlarge R B P S ∈ C :=
      mem_filter.mpr ⟨h.up_mem raised, raised,
        fun i ↦ (same i).trans ((congrArg (g i) eq).trans (value i))⟩
    have back : B = enlarge R B P S := eq_of_subset_of_card_le subset_union_left (maximal _ good)
    obtain ⟨x, hx⟩ := ne
    obtain ⟨mem, miss⟩ := mem_sdiff.mp (Frontier.omitted hp (sub hx))
    apply miss
    rw [back]
    simp only [enlarge,mem_union,mem_filter]
    exact .inr ⟨mem, x, sub hx, hx, higher.refl _ _⟩
  refine ⟨B, P, up, value, ?_, small, ?_⟩
  · have bd := (price h cap P).2
    rw [retained_eq up hp] at bd
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr small.le)) nonneg).trans bd
  intro X hx dis x mem
  by_contra miss
  obtain ⟨p, hP, xp⟩ := Frontier.cover hp x (mem_sdiff.mpr ⟨mem_sky.mpr ⟨X, hx, mem⟩, miss⟩)
  exact disjoint_left.mp dis (xp X hx mem) hP

end GroupOptimization.GeneralDeltaIP.AstraWalks
