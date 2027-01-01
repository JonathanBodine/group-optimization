import GeneralDeltaIP.AstraApprox.Loop
import GeneralDeltaIP.AstraApprox.Budget

/-! # Theorem B. The paths agree at each leaf and account for all split costs. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Route

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication Cuts


variable {n : ℕ} {K : Type} [Field K] {U : Submodule K (Fin n → K)}


variable {u : Request} {s : Position u.n} {t : ℕ} {out : Fin u.n → Value}

def agree (u : Request) (s : Position u.n) (t : ℕ) (out : Fin u.n → Value) :=
  ∀ i, out (s.live i) = result u (walk u (s.live i) s t)

theorem descend (same : agree u s (t+1) out) {v : Position u.n}
    (next : ∀ i, follow u (v.live i) s = v)
    (inside : ∀ i, ∃ k, s.live k = v.live i) : agree u v t out := by
  intro i
  obtain ⟨k,he⟩ := inside i
  have h := same k
  rw [he,walk,iterate_succ_apply,next] at h
  exact h

theorem fork {X : Finset (Fin s.m)} {p q : Bool} {h}
    (same : agree u s (t+1) out) (eq : turn u s = .split X p q h) :
    agree u (s.child X p h.proper.1) t out ∧
    agree u (s.child Xᶜ q h.proper.2) t out := by
  constructor
  · apply descend same _ (fun i ↦ ⟨X.orderEmbOfFin rfl i,rfl⟩)
    intro i
    rw [follow,eq,advance,ite_eq_left]
    exact mem_image.mpr ⟨_,orderEmbOfFin_mem X _ i,rfl⟩
  apply descend same _ (fun i ↦ ⟨Xᶜ.orderEmbOfFin rfl i,rfl⟩)
  intro i
  rw [follow,eq,advance,ite_eq_right]
  rintro hy
  obtain ⟨j,hj,e⟩ := mem_image.mp hy
  have he : j = Xᶜ.orderEmbOfFin rfl i := s.ordered.injective e
  exact (mem_compl.mp (orderEmbOfFin_mem Xᶜ _ i)) (he ▸ hj)

theorem stationary {z : Value} {h} (same : agree u s t out)
    (eq : turn u s = .stop z h) (i : Fin s.m) :
    out (s.live i) = .pair (.mask (univ.image s.live)) z := by
  have halt : follow u (s.live i) s = s := by rw [follow,eq,advance]
  rw [same i,walk,iterate_fixed halt,result,eq]
  rfl

theorem finish (size : s.m ≤ t) (same : agree u s t out) :
    ∃ R q, q ≤ Hub.rate * defect (s.minor u.L) (s.minor u.V) ∧
      Factors out s.live q R ∧
      codimSum (s.minor u.L) R ≤ cost * defect (s.minor u.L) (s.minor u.V)^2 := by
  induction t generalizing s with
  | zero => exact False.elim (s.pos.not_ge size)
  | succ t ih =>
    cases eq : turn u s with
    | stop z h =>
      have enc := stationary same eq
      obtain ⟨p,F,q,rfl,bound,valid,cap,dyadic,dist⟩ := h
      refine ⟨_,q,bound,.one p F s.ordered valid cap dyadic enc,?_⟩
      have d : distance (s.minor u.L) (polar p F.space) ≤ q := by
        cases p
        · exact dist
        simpa [polar] using
          (show distance (dual (dual (s.minor u.L))) (dual F.space) ≤ q by
            rw [distance_dual]; exact dist)
      refine (codimSum_le_twice_distance _ _).trans
        ((Nat.mul_le_mul_left 2 (d.trans bound)).trans ?_)
      rw [← mul_assoc]
      exact Nat.mul_le_mul (Nat.le_add_right _ 8)
        (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    | split X p q h =>
      obtain ⟨west,east⟩ := fork same eq
      have a := h.proper
      have b : X.card + Xᶜ.card = s.m := by simp
      obtain ⟨V,x,bx,l,cx⟩ := ih (show X.card ≤ t by omega) west
      obtain ⟨W,y,by',r,cy⟩ := ih (show Xᶜ.card ≤ t by omega) east
      rw [Position.child_minor, Position.child_minor] at bx by'
      rw [Position.child_minor, Position.child_minor] at cx cy
      refine ⟨_,x+y,(Nat.add_le_add bx by').trans ?_,.sum X l r,?_⟩
      · rw [← mul_add]
        exact Nat.mul_le_mul_left _ h.total
      exact (joinCost _ X p q V W).trans ((Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left 2 h.thin) cx) cy).trans
        (charge h.west h.east h.total))

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
