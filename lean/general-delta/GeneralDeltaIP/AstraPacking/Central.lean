import GeneralDeltaIP.AstraPacking.Serve
import GeneralDeltaIP.AstraPacking.BookCases

/-! # Applying the uniform central estimate -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing GroupConstrainedIP
variable {D : Arena N n e} {I : Type} [Fintype I] {w : I → ℝ}
  {γ : (Fin N → ℤ) →+ G} {H : AddSubgroup G} {x : I → Fin n → ℤ} {k J : ℕ}
variable (P : Node G D b l) {A : P.Local} {t : Transfer} {a : G}
open Localize Assembly StarRefinement

def budget (g J : ℕ) := roots.card * threshold g J

def UniformBooks (q J r : ℕ) :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
    ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
    ∀ {I : Type} [Fintype I] {a : ℕ} (B : Book I a G) (d : Display a),
      B.Shape d → B.Rule d J S → B.Estimate d H (budget q J) r

variable [Fintype G] {r : ℕ}

theorem central (bound : UniformBooks (Fintype.card G) J r) (cen : Center P J)
    (couple : Coupled T D.E D.π) (groups : ContainsGroups (spectrum T P.label) H)
    (f : Family D P.label H x w) :
    ∑ i, w i ≤ (r : ℝ) := by
  obtain ⟨B,good⟩ := book P cen
  have shape : B.Shape (P.L.S.display P.u) := by
    rw [good.slots]
    exact P.hub.shape _ rfl
  choose z ker read using fun i ↦ P.view (f.work i).ker
  have eq (i j) : B.read (z i) j = P.signal j (x i) := by rw [good.slots]; exact read i j
  let τ i j := P.label (P.clip j (x i))
  have work (i) : D.Work P.R (x i) := by rw [cen.1]; exact f.work i
  have ok (i j) : (B.entry j).allow (P.signal j (x i)) (τ i j) :=
    (good.allow _ _ _).mpr ⟨P.small (f.atom i) j,x i,P.legal (work i) (f.atom i) j,rfl,rfl⟩
  refine bound le_rfl _ H groups B _ shape (rule P couple good) z τ w ker
    (fun i j ↦ by rw [eq]; exact ok i j) ?_ f.nn ?_
  · intro i
    unfold τ
    rw [← map_sum,P.clip_sum]
    exact f.mark i
  · intro j
    simp_rw [fun i ↦ eq i j]
    refine spend f.nn (fun i ↦ P.small (f.atom i) j)
      (fun i ↦ (B.entry j).balanced _ _ (ok i j))
      (fun t ↦ t ∈ (B.entry j).high) (B.entry j).free ?_
    exact fun t rt off ↦ low_load P cen f j rt fun h ↦ off ((good.high _ _).mpr (Or.inr h))

theorem bounded (bound : UniformBooks (Fintype.card G) J r) (tu : T.IsTotallyUnimodular)
    (groups : ContainsGroups (spectrum T γ) H)
    (ih : Below (spectrum T γ) H k) (rigid : Rigid (spectrum T γ)) :
    Packed (fun x ↦ BinaryKernel T x ∧ γ x ∉ H)
      (max r (expense k (Fintype.card G) J)) := by
  intro I _ u w ok nn load
  by_cases pos : 0 < N
  · obtain ⟨n,e,b,l,D,L,zero,couple⟩ := model tu pos
    obtain ⟨x,f⟩ := liftFamily couple u ok nn load
    rw [Nat.cast_max]
    by_cases big : (expense k (Fintype.card G) J : ℝ) < ∑ i, w i
    · obtain ⟨v,hv⟩ := sink L (orient L couple groups ih rigid f big)
      have quiet : L.Sink univ v := by
        intro j _ x _
        simp [Arena.val,zero]
      let P : Node G D b l := ⟨L,univ,v,quiet,γ⟩
      exact le_max_of_le_left (central P bound ⟨rfl,hv⟩ couple groups f)
    exact le_max_of_le_right (le_of_not_gt big)
  have empty : IsEmpty I := by
    refine ⟨fun i ↦ (ok i).2 ?_⟩
    have eq : u i = 0 := by ext a; have := a.isLt; omega
    rw [eq,map_zero]; exact H.zero_mem
  simp

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
