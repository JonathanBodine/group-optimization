import GeneralDeltaIP.AstraWalks.Partners
import GeneralDeltaIP.AstraWalks.Leading
import GeneralDeltaIP.FlowEquality.WickBasic

/-! # The signed matching sum for arbitrary edge weights -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K E U : Type} [Field K] {l r : E → U} {x y z : U}
  {A : Finset U} {S T : Finset E} {e f : E} {L X Y : List U}

variable [Fintype E]

def value (l r : E → U) (L : List U) (w : E → K) :=
  pf (fun x y ↦ matrix l r w x y) L

private theorem contract_sum {n : ℕ} (h : (x :: (X ++ Y)).Nodup)
    (len : (X ++ Y).length ≤ n)
    (small : ∀ Z : List U, Z.Nodup → Z.length < n →
      Signed (matchings l r Z.toFinset) (value (K := K) l r Z)) :
    Signed (partners l r x X Y) (fun w : E → K ↦
      contract (fun y ↦ matrix l r w x y) (fun Z ↦ value l r (X ++ Z) w) Y) := by
  induction Y generalizing X with
  | nil => simpa [partners,contract] using (Signed.zero (K := K) (E := E))
  | cons y Y ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    obtain ⟨s,c,d⟩ := List.nodup_append.mp b
    obtain ⟨n',t⟩ := List.nodup_cons.mp c
    have hy : y ∉ X := fun m ↦ d y m y (by simp) rfl
    have u : (X ++ Y).Nodup := List.nodup_append.mpr
      ⟨s,t,fun i m j k ↦ d i m j (List.mem_cons_of_mem _ k)⟩
    have nx : x ∉ (X ++ Y).toFinset := by simp at a ⊢; tauto
    have ny : y ∉ (X ++ Y).toFinset := by simp [n',hy]
    have ne : x ≠ y := fun e ↦ a (by simp [e])
    have hd := leading ne nx ny (small (X ++ Y) u (by simp at len ⊢; omega))
    have tl := ih (X := X ++ [y]) (by simpa using h) (by simpa using len)
    obtain ⟨eq,dis⟩ := split_partners (l := l) (r := r) h
    rw [eq]
    exact (hd.sub tl dis).congr (fun w ↦ by simp [contract])

theorem expansion : Expansion := by
  intro K E U _ _ l r ne L h
  change Signed _ (value (K := K) l r L)
  induction L using WellFounded.induction (measure List.length).wf with
  | h L ih =>
    cases L with
    | nil => rw [List.toFinset_nil,Pairings.none]; exact Signed.one
    | cons x L =>
      have small (Z : List U) (u : Z.Nodup) (m : Z.length < L.length) :=
        ih Z (show Z.length < (x :: L).length from Nat.lt_succ_of_lt m) u
      rw [← all_partners ne]
      exact (contract_sum (X := []) (Y := L) h le_rfl small).congr
        (fun w ↦ by simp [value,pf_cons])

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
