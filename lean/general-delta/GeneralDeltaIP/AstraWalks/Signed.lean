import GeneralDeltaChallenges.AstraWalksPairings

/-! # Disjoint union and insertion preserve signed monomial expansions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K E U : Type} [Field K] {l r : E → U} {x y z : U}
  {A : Finset U} {S T : Finset E} {e f : E} {L X Y : List U}

namespace Signed

variable {F G : Finset (Finset E)} {a b : (E → K) → K}

theorem congr (h : Signed F a) (eq : ∀ w, a w = b w) : Signed F b :=
  funext eq ▸ h

theorem one : Signed ({∅} : Finset (Finset E)) (fun _ : E → K ↦ 1) :=
  ⟨fun _ ↦ 1,by simp⟩

theorem zero : Signed (∅ : Finset (Finset E)) (fun _ : E → K ↦ 0) :=
  ⟨fun _ ↦ 1,by simp⟩

theorem neg (h : Signed F a) : Signed F (fun w ↦ -a w) := by
  obtain ⟨σ,s,r⟩ := h
  refine ⟨fun S ↦ -σ S,?_,fun w ↦ by simp [r]⟩
  intro S m
  rcases s S m with e|e <;> simp [e]

theorem add (h : Signed F a) (k : Signed G b) (d : Disjoint F G) :
    Signed (F ∪ G) (fun w ↦ a w + b w) := by
  obtain ⟨σ,s,r⟩ := h
  obtain ⟨τ,t,u⟩ := k
  let α (S : Finset E) := if S ∈ F then σ S else τ S
  have left (S) (m : S ∈ F) : α S = σ S := ite_eq_left m
  have right (S) (m : S ∈ G) : α S = τ S := ite_eq_right (disjoint_right.mp d m)
  refine ⟨α,?_,?_⟩
  · intro S m
    rcases mem_union.mp m with m|m
    · rw [left S m]; exact s S m
    rw [right S m]; exact t S m
  intro w
  simp only [sum_union d,r,u]
  exact congrArg₂ (· + ·)
    (sum_congr rfl (fun S m ↦ by rw [left S m]))
    (sum_congr rfl (fun S m ↦ by rw [right S m]))

theorem sub (h : Signed F a) (k : Signed G b) (d : Disjoint F G) :
    Signed (F ∪ G) (fun w ↦ a w - b w) :=
  (h.add k.neg d).congr fun _ ↦ (sub_eq_add_neg ..).symm

theorem extra (e : E) (h : Signed F a) (fresh : ∀ S ∈ F, e ∉ S) :
    Signed (F.image (Insert.insert e)) (fun w ↦ w e * a w) := by
  obtain ⟨σ,s,r⟩ := h
  have rev (S) (m : S ∈ F) : (insert e S : Finset E).erase e = S :=
    erase_insert (fresh S m)
  refine ⟨fun S ↦ σ (S.erase e),?_,?_⟩
  · intro S m
    obtain ⟨T,p,rfl⟩ := mem_image.mp m
    simp only [rev T p]
    exact s T p
  intro w
  simp only [r,mul_sum]
  rw [sum_image]
  · refine sum_congr rfl ?_
    intro S m
    rw [rev S m,prod_insert (fresh S m),mul_left_comm]
  intro S m T n eq
  exact (rev S m).symm.trans ((congrArg (fun Z : Finset E ↦ Z.erase e) eq).trans (rev T n))

theorem collect (S : Finset E) (F : E → Finset (Finset E)) (a : E → (E → K) → K)
    (h : ∀ i ∈ S, Signed (F i) (a i))
    (d : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j)) :
    Signed (S.biUnion F) (fun w ↦ ∑ i ∈ S, a i w) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero (K := K) (E := E))
  | @insert i S n ih =>
    rw [biUnion_insert]
    have prev := ih (fun j m ↦ h j (mem_insert_of_mem m))
      (fun j m k p ↦ d j (mem_insert_of_mem m) k (mem_insert_of_mem p))
    refine ((h i (mem_insert_self ..)).add prev ?_).congr (fun w ↦ by rw [sum_insert n])
    refine disjoint_left.mpr ?_
    intro T u v
    obtain ⟨j,m,a⟩ := mem_biUnion.mp v
    exact disjoint_left.mp (d i (mem_insert_self ..) j (mem_insert_of_mem m)
      (fun e ↦ n (e ▸ m))) u a

end Signed

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
