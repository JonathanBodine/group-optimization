import GeneralDeltaIP.AstraPacking.Compress
import GeneralDeltaIP.MixedLabels.Selection

/-! # Moving along a one-sided high ray from an arbitrary bounded choice -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}

theorem moves {x u : Fin A.n → ℤ} (ht : Root t) (hs : Box J s)
    (hx : A.Lift x) (tx : x ∘ A.σ = s) (hu : A.Lift u) (tu : u ∘ A.σ = (m : ℤ) • t) :
    ∃ (l : ℕ) (f : Fin l → Fin A.n → ℤ), m ≤ 2*J + (HighMotion.hits A f t).card ∧
      ∀ S : Finset (Fin l), A.Lift (x + ∑ i ∈ S, f i) ∧ A.Lift (u - ∑ i ∈ S, f i) := by
  obtain ⟨l, f, atoms, total, mass, _, move⟩ := HighMotion.moves (A := A) hx hu
  have close (j) : |((∑ r, f r (A.σ j) : ℤ) : ℝ) + (m : ℝ) * ((-t) j : ℝ)| ≤ J := by
    have ux : u (A.σ j) = (m : ℤ) * t j := congrFun tu j
    have xx : x (A.σ j) = s j := congrFun tx j
    rw [total, ux, xx, Pi.neg_apply]
    push_cast
    rw [show (m : ℝ) * t j - s j + m * -(t j : ℝ) = -(s j : ℝ) by ring, abs_neg]
    exact_mod_cast hs j
  have count := rootCount f A.σ ∅ (-t) J m ht.neg (by positivity)
    (fun r j ↦ (atoms r).unit (A.σ j)) (fun r ↦ A.balance _ (atoms r).ker)
    (fun a ↦ by rw [total, mass]) close (by simp)
  refine ⟨l,f,?_,move⟩
  have eq : opposite f A.σ ∅ (-t) = HighMotion.hits A f t := by
    ext i
    simp [opposite, HighMotion.hits]
  rw [card_empty, Nat.cast_zero,zero_add,eq] at count
  exact_mod_cast count

def priced (A : Arm G) (t : Transfer) (c : Transfer →+ G) :=
  ∀ z, offer A t z → z = c t

theorem more {c : Transfer →+ G} (ht : Root t)
    (supply : A.Can ((m : ℤ) • t)) (eq : ∀ i : ℤ, priced A (i • t) c)
    (hs : Box J s) (room : 2*J < m) (hz : offer A s z) :
    offer A (s + t) (z + c t) := by
  obtain ⟨x,hx,tx,rfl⟩ := hz
  obtain ⟨u,hu,tu⟩ := supply
  obtain ⟨l,f,count,move⟩ := moves (A := A) ht hs hx tx hu tu
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (HighMotion.hits A f t).card by omega)
  have tf := (mem_filter.mp hi).2
  have h := move {i}
  rw [sum_singleton] at h
  have pay := eq m _ ⟨u,hu,tu,rfl⟩
  have pay' : A.label (u - f i) = c (((m : ℤ) - 1) • t) := by
    refine eq _ _ ⟨_,h.2,?_,rfl⟩
    change u ∘ A.σ - f i ∘ A.σ = _
    rw [tu,tf,sub_smul,one_smul]
  rw [map_sub,sub_smul,one_smul,map_sub,pay,sub_right_inj] at pay'
  refine ⟨_,h.1,?_,by rw [map_add,pay']⟩
  change x ∘ A.σ + f i ∘ A.σ = _
  rw [tx,tf]

theorem extend [Fintype G] (ht : t = 0 ∨ Root t) (supply : A.Can ((m : ℤ) • t))
    (hs : Box J s) (room : 2*J + Fintype.card G * q ≤ m) (kill : ∀ a : G, (q : ℤ) • a = 0)
    (hz : offer A s z) : offer A (s + (q : ℤ) • t) z := by
  rcases ht with rfl | ht
  · simpa using hz
  obtain ⟨x,hx,tx,rfl⟩ := hz
  obtain ⟨u,hu,tu⟩ := supply
  obtain ⟨l,f,count,move⟩ := moves (A := A) ht hs hx tx hu tu
  obtain ⟨a,_,give⟩ := HighMotion.pool (A := A) (f := f) (t := t)
    (Or.inr le_rfl) (show Fintype.card G * q ≤ (HighMotion.hits A f t).card by omega)
  obtain ⟨S,_,trace,lab⟩ := give q le_rfl
  refine ⟨_, (move S).1, ?_, by rw [map_add,lab,kill,add_zero]⟩
  change x ∘ A.σ + (∑ i ∈ S, f i) ∘ A.σ = _
  rw [tx,trace]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
