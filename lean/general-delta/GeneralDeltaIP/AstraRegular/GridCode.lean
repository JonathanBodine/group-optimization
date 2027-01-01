import GeneralDeltaIP.AstraRegular.GridPorts

/-! # Weighted star spaces and the circuit obstruction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

namespace Code


variable {k : ℕ}

def sums {k : ℕ} (A B : Board k → 𝕜ˣ) : (Bits 𝕜 (Fin k) × Bits 𝕜 (Fin k)) →ₗ[𝕜] Bits 𝕜 (Board k) where
  toFun p z := p.1 z.1 * ↑(A z) + p.2 z.2 * ↑(B z)
  map_add' _ _ := by ext; simp [add_mul,add_add_add_comm]
  map_smul' _ _ := by ext; simp [mul_add,mul_assoc]

def stars {k : ℕ} (A B : Board k → 𝕜ˣ) : Space 𝕜 (Board k) := LinearMap.range (sums A B)

variable (A B : Board k → 𝕜ˣ)

theorem eval (x y : Bits 𝕜 (Fin k)) (z : Board k) :
    sums A B (x,y) z = x z.1 * ↑(A z) + y z.2 * ↑(B z) := rfl

theorem dot (x y : Bits 𝕜 (Fin k)) (u : Bits 𝕜 (Board k)) :
    sums A B (x,y) ⬝ᵥ u = x ⬝ᵥ (fun i ↦ ∑ j, ↑(A (i,j)) * u (i,j)) + y ⬝ᵥ (fun j ↦ ∑ i, ↑(B (i,j)) * u (i,j)) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [eval,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_comm)

theorem mem_dual_stars (u : Bits 𝕜 (Board k)) : u ∈ dual (stars A B) ↔ Fits false (fun z ↦ ↑(A z) * u z) (fun z ↦ ↑(B z) * u z) := by
  rw [mem_dual]
  simp only [Fits,Mode,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro orth
    constructor
    · intro i
      have h := orth _ (show sums A B (Pi.single i 1,0) ∈ stars A B from ⟨_,rfl⟩)
      simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,add_zero] using h
    intro j
    have h := orth _ (show sums A B (0,Pi.single j 1) ∈ stars A B from ⟨_,rfl⟩)
    simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,zero_add] using h
  rintro ⟨rows,cols⟩ _ ⟨⟨x,y⟩,rfl⟩
  rw [dot]
  simp [rows,cols,dotProduct]

variable {A B}

theorem bound {n a : ℕ} (sparse : Sparse 𝕜 n a) (exc : OmitBoth n (stars A B)) :
    k * k ≤ a * (2*k) := by
  have rank : rk (stars A B) Set.univ ≤ 2*k := by
    rw [rank_univ,stars,two_mul]
    have h := LinearMap.finrank_range_le (sums A B)
    rw [finrank_prod,finrank_pi,Fintype.card_fin] at h
    exact h
  have live (z : Board k) (_ : z ∈ Set.univ) : ∃ u ∈ stars A B, u z ≠ 0 :=
    ⟨sums A B (Pi.single z.1 1,0),⟨_,rfl⟩,by simp [eval, (A z).ne_zero]⟩
  have sep (z : Board k) (_ : z ∈ Set.univ) (w : Board k) (_ : w ∈ Set.univ)
      (same : ∀ u ∈ stars A B, u z = u w) : z = w := by
    apply Prod.ext
    · by_contra ne
      have h := same (sums A B (Pi.single w.1 1,0)) ⟨_,rfl⟩
      simp [eval,ne,(A w).ne_zero.symm] at h
    by_contra ne
    have h := same (sums A B (0,Pi.single w.2 1)) ⟨_,rfl⟩
    simp [eval,ne,(B w).ne_zero.symm] at h
  have h := labelDensity n a sparse _ _ exc live sep
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ rank)

end Code

end

section

namespace Code

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {n k : ℕ}

theorem read_omit (exc : OmitBoth n U) (J : Set E) (f : Board k → E)
    (free : ∀ u : Bits 𝕜 (Board k), ∃ x ∈ U, ∀ z, x (f z) = u z) :
    OmitBoth n (Replication.copies (center U J) f) := by
  have inj : Injective f := by
    intro z w eq
    obtain ⟨x,_,hx⟩ := free (Pi.single w 1)
    by_contra ne
    have bad := hx z
    rw [eq,hx w] at bad
    simp [ne] at bad
  have pin := (paddedExclusion n U J exc).1
  exact pin.hasMinor ((Minor.refl (U := center U J)).has.read_inj inj)

theorem common {a : ℕ} (sparse : Sparse 𝕜 n a) (exc : OmitBoth n U) (code : HasCode U k true) :
    k * k ≤ a * (2*k) := by
  obtain ⟨r,p,q,A,B,L,R,readout,lift⟩ := code
  let T (z) := -(A z) / L z
  have pin (z) (x u : 𝕜) : ↑(A z) * x + ↑(L z) * u = 0 ↔ u = ↑(T z) * x := by
    rw [add_comm,add_eq_zero_iff_eq_neg,mul_comm (↑(L z) : 𝕜),← eq_div_iff (L z).ne_zero]
    simp only [T,Units.val_div_eq_div_val,Units.val_neg]
    ring_nf
  have omitQ := read_omit exc (Set.range p) q (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 (fun z ↦ u z / ↑(R z)) (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ by rw [(eq z).2.2]; simp; field_simp⟩)
  have image : Replication.copies (center U (Set.range p)) q = stars (R * T) B := by
    ext u
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := Replication.mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      simp only [Fits,Mode,↓reduceIte] at fit
      have fixed (z : Board k) : x (r z) = ↑(T z) * a z := by
        apply (pin _ _ _).mp
        rw [← (eq z).1]
        exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨p z,Set.mem_range_self _⟩
      refine ⟨(fun i ↦ a (i,i),fun j ↦ b (j,j)),?_⟩
      funext z
      obtain ⟨i,j⟩ := z
      rw [eval,Replication.read_apply,(eq _).2,fixed]
      simp only [Pi.mul_apply,Units.val_mul,fit.1 i i j,fit.2 j j i]
      ring
    rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨x,hx,eq⟩ := lift (fun z ↦ a z.1) (fun z ↦ b z.2) (fun z ↦ ↑(T z) * a z.1)
      (by simp [Fits,Mode])
    refine Replication.mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · funext i
      obtain ⟨i,⟨z,rfl⟩⟩ := i
      exact (eq z).2.1.trans ((pin _ _ _).mpr rfl)
    funext z
    rw [eval,Replication.read_apply,(eq z).2.2,Pi.mul_apply,Units.val_mul]
    ring
  rw [image] at omitQ
  exact bound sparse omitQ

theorem distinct {a : ℕ} (sparse : Sparse 𝕜 n a) (exc : OmitBoth n U) (code : HasCode U k false) :
    k * k ≤ a * (2*k) := by
  obtain ⟨r,p,q,A,B,L,R,readout,lift⟩ := code
  let P (z) := -(L z) / A z
  let Q (z) := -(R z) / B z
  have pin (a b : 𝕜ˣ) (x u : 𝕜) : ↑a * x + ↑b * u = 0 ↔ x = ↑(-b / a) * u := by
    rw [add_eq_zero_iff_eq_neg,mul_comm (↑a : 𝕜),← eq_div_iff a.ne_zero]
    simp only [Units.val_div_eq_div_val,Units.val_neg]
    ring_nf
  let J := Set.range p ∪ Set.range q
  have omitR := read_omit exc J r (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 u (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ (eq z).1⟩)
  have image : Replication.copies (center U J) r = dual (stars P Q) := by
    ext u
    rw [mem_dual_stars]
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := Replication.mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      have zero (i : E) (h : i ∈ J) : x i = 0 :=
        congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,h⟩
      have left : a = fun z ↦ ↑(P z) * x (r z) := funext fun z ↦ (pin _ _ _ _).mp
        ((eq z).1.symm.trans (zero _ (.inl (Set.mem_range_self z))))
      have right : b = fun z ↦ ↑(Q z) * x (r z) := funext fun z ↦ (pin _ _ _ _).mp
        ((eq z).2.symm.trans (zero _ (.inr (Set.mem_range_self z))))
      rw [left,right] at fit
      exact fit
    intro fit
    obtain ⟨x,hx,eq⟩ := lift _ _ u fit
    refine Replication.mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,funext fun z ↦ (eq z).1⟩
    funext i
    obtain ⟨i,⟨z,rfl⟩|⟨z,rfl⟩⟩ := i
    · exact (eq z).2.1.trans ((pin _ _ _ _).mpr rfl)
    exact (eq z).2.2.trans ((pin _ _ _ _).mpr rfl)
  rw [image] at omitR
  apply bound sparse (A := P) (B := Q)
  simpa only [dual_dual] using omitR.dual

end Code

theorem codeDensity : CodeDensity 𝕜 := by
  intro n a k sparse E _ U mode exc code
  cases mode with
  | false => exact Code.distinct sparse exc code
  | true => exact Code.common sparse exc code

end

section

theorem portSelection [Fintype 𝕜] : PortSelection 𝕜 := portSelection_of_gates bothSides leftGate rightGate

theorem forceCode [Fintype 𝕜] : ForceCode 𝕜 := by
  intro n k hn hk
  obtain ⟨b,hb,select⟩ := portSelection (𝕜 := 𝕜) k hk
  obtain ⟨m,h,hm,hh,force⟩ := forceBipartite (𝕜 := 𝕜) n (2 * (2*k)) b hn (by omega) hb
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,A,B,omits,bic,ca,cb⟩ := force U P exc dir count links
  obtain ⟨u,C,D,K,L,p,r,e,ports⟩ := select V A B bic ca cb
  obtain ⟨J,proj⟩ := portProjection V u C D K L p r e ports
  exact ⟨_,u,(paddedExclusion n V J omits).1,proj⟩

theorem noCircuitFamily [Fintype 𝕜] : NoCircuitFamily 𝕜 := by
  intro n hn
  obtain ⟨a,ha,sparse⟩ := sparseBound (𝕜 := 𝕜) n hn
  obtain ⟨m,h,hm,hh,force⟩ := forceCode (𝕜 := 𝕜) n (2*a+1) hn (by omega)
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,u,omits,code⟩ := force U P exc dir count links
  have := codeDensity n a _ sparse V u omits code
  nlinarith

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
