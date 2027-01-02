import TrimodularIP.Negative.Dual
import TrimodularIP.Representatives.FromSplit

/-!
# Lemma 9.2, Step 2. The signed support split

Give each neutral circuit reward |h q| and each charged circuit reward
30. Packing these is the circuit version of the auxiliary LP. The dual
price dominates ±h on the positive cone. Splitting the corresponding
nonnegative rows recovers the two signed supports of Proposition 4.1.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {P Q h : ι → ℤ} {B C : ℝ}

theorem split_rows (hv : UnitSpace V) {d : ι → ℝ}
    (hd : ∀ q : Dir V, |pay h (realVec q.vec)| ≤ d ⬝ᵥ realVec q.vec) :
    ∃ a b : ι → ℝ, 0 ≤ b ∧ (∀ i, |a i| ≤ b i) ∧
      (∀ y ∈ V, a ⬝ᵥ y = pay h y) ∧ ∀ y ∈ V, b ⬝ᵥ y = d ⬝ᵥ y := by
  have hp : Price V (row d - pay h) := by
    apply price_of_circuits hv
    intro q hq hn
    exact sub_nonneg.mpr (le_trans (le_abs_self _) (hd ⟨q,hq,hn⟩))
  have hn : Price V (row d + pay h) := by
    apply price_of_circuits hv
    intro q hq hn
    exact neg_le_iff_add_nonneg.mp (le_trans (neg_le_abs _) (hd ⟨q,hq,hn⟩))
  obtain ⟨α,hα,hαe⟩ := nonneg_dual _ hp
  obtain ⟨β,hβ,hβe⟩ := nonneg_dual _ hn
  let a := (1/2 : ℝ) • (β-α)
  let b := (1/2 : ℝ) • (α+β)
  refine ⟨a,b,smul_nonneg (by norm_num) (add_nonneg hα hβ),?_,?_,?_⟩
  · intro i
    simp only [a,b,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,abs_le]
    have hp : 0 ≤ α i := hα i
    have hn : 0 ≤ β i := hβ i
    constructor <;> linarith
  · intro y hy
    rw [smul_dotProduct,sub_dotProduct,hβe y hy,hαe y hy,smul_eq_mul,
      LinearMap.add_apply,LinearMap.sub_apply]
    ring
  · intro y hy
    rw [smul_dotProduct,add_dotProduct,hβe y hy,hαe y hy,smul_eq_mul,
      LinearMap.add_apply,LinearMap.sub_apply]
    change 1/2 * (d ⬝ᵥ y - pay h y + (d ⬝ᵥ y + pay h y)) = _
    ring

/-- Equality on a nonnegative displacement forces coordinatewise
equality throughout its support. -/
theorem tight {a b : ι → ℝ} (hab : a ≤ b) (hx : 0 ≤ x)
    (he : a ⬝ᵥ x = b ⬝ᵥ x) (i : ι) (hi : x i ≠ 0) : a i = b i := by
  have e : (b-a) ⬝ᵥ x = 0 := by rw [sub_dotProduct,he,sub_self]
  have hnn : 0 ≤ b-a := sub_nonneg.mpr hab
  have h := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (univ : Finset ι)) ↦ mul_nonneg (show 0 ≤ (b-a) j from hnn j)
      (show 0 ≤ x j from hx j))).mp e i (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hi)).symm

def reward (h : ι → ℤ) (q : Dir V) : ℝ :=
  if live h q then 30 else |pay h (realVec q.vec)|

def up (h : ι → ℤ) (q : Dir V) : Prop := ¬ live h q ∧ 0 ≤ pay h (realVec q.vec)

def down (h : ι → ℤ) (q : Dir V) : Prop := ¬ live h q ∧ pay h (realVec q.vec) < 0

variable [Fintype (Dir V)]

theorem divide (h : ι → ℤ) (w : Dir V → ℝ) :
    load (cut w (up h)) + load (cut w (down h)) + load (cut w (live h)) = load w ∧
    (∑ q, w q * reward h q) =
      pay h (load (cut w (up h))) - pay h (load (cut w (down h))) +
        30 * ∑ q, cut w (live h) q := by
  constructor
  · simp only [load, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    by_cases hl : live h q
    · simp [cut,up,down,hl]
    rcases le_or_gt 0 (pay h (realVec q.vec)) with hp|hp
    · simp [-pay_cast,cut,up,down,hl,hp,not_lt.mpr hp]
    simp [-pay_cast,cut,up,down,hl,hp,not_le.mpr hp]
  · rw [load_eval,load_eval,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    by_cases hl : live h q
    · simp [cut,up,down,reward,hl,mul_comm]
    rcases le_or_gt 0 (pay h (realVec q.vec)) with hp|hp
    · simp [-pay_cast,cut,up,down,reward,hl,hp,not_lt.mpr hp,abs_of_nonneg hp]
    simp [-pay_cast,cut,up,down,reward,hl,hp,not_le.mpr hp,abs_of_neg hp]
theorem pay_charged {w : Dir V → ℝ} (hw : 0 ≤ w)
    (hl : ∀ q, 0 < w q → live h q) {b : ι → ℝ} (hc : Covers V 3 h b 30) :
    30 * ∑ q, w q ≤ b ⬝ᵥ load w := by
  rw [load_dot,mul_sum]
  apply sum_le_sum
  intro q _
  rcases (show 0 ≤ w q from hw q).eq_or_lt with hz|hz
  · simp [← hz]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hc _ q.circ q.nn (hl q hz)) hz.le

/-- The auxiliary optimum furnishes both a signed split and a charged
packing. The same objective identity certifies both cost bounds. -/
theorem auxiliary (hv : UnitSpace V) (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3)
    (hx : x ∈ V) (hn : 0 ≤ x) :
    ∃ (y z a b : ι → ℝ) (w : Dir V → ℝ), SignedSplit V (realVec h) x y z a b ∧
      Covers V 3 h b 30 ∧ Fits x w ∧ (∀ q, 0 < w q → live h q) ∧
      b ⬝ᵥ load w = 30 * ∑ q, w q ∧ y + z + load w = x ∧
      exteriorCost b x y z ≤ 30 * ∑ q, w q := by
  have hr (q : Dir V) : |pay h (realVec q.vec)| ≤ reward h q ∧ reward h q ≤ 30 := by
    have he : |pay h (realVec q.vec)| ≤ 3 := by rw [pay_cast]; exact_mod_cast hb _ q.circ
    unfold reward
    split <;> constructor <;> linarith
  obtain ⟨v,d,hv',_,hd,ho⟩ := dual hn (reward h (V := V)) (fun q ↦ (hr q).2)
  obtain ⟨a,b,hbn,hab,ha,hb'⟩ := split_rows (h := h) hv
    (fun q ↦ (hr q).1.trans (hd q))
  have hc : Covers V 3 h b 30 := by
    intro q hq hp hl
    let t : Dir V := ⟨q,hq,hp⟩
    have he : live h t := hl
    rw [hb' _ hq.elementary.mem]
    exact le_trans (show 30 ≤ reward h t by rw [reward,ite_eq_left he]) (hd t)
  let y := load (cut v (up h))
  let z := load (cut v (down h))
  let w := cut v (live h)
  have hym : y ∈ V := load_mem _
  have hzm : z ∈ V := load_mem _
  have hy : 0 ≤ y := load_nn (hv'.cut _).nn
  have hz : 0 ≤ z := load_nn (hv'.cut _).nn
  have hw : Fits x w := hv'.cut _
  have hl (q) (hq : 0 < w q) : live h q := (cut_pos.mp hq).2
  have hle : y + z + load w ≤ x := (divide h v).1.trans_le hv'.le
  have htotal := dotProduct_le_dotProduct_of_nonneg_left hle hbn
  rw [dotProduct_add,dotProduct_add,hb' _ hx,ho,(divide h v).2] at htotal
  change b ⬝ᵥ y + b ⬝ᵥ z + b ⬝ᵥ load w ≤ pay h y - pay h z + 30 * ∑ q, w q at htotal
  rw [← ha _ hym,← ha _ hzm] at htotal
  have hpos : a ≤ b := fun i ↦ (abs_le.mp (hab i)).2
  have hneg : -a ≤ b := fun i ↦ (neg_le_abs (a i)).trans (hab i)
  have h1 := dotProduct_le_dotProduct_of_nonneg_right hpos hy
  have h2 := dotProduct_le_dotProduct_of_nonneg_right hneg hz
  rw [neg_dotProduct] at h2
  have h3 := pay_charged hw.nn hl hc
  have hye : a ⬝ᵥ y = b ⬝ᵥ y := by linarith
  have hze : -a ⬝ᵥ z = b ⬝ᵥ z := by rw [neg_dotProduct]; linarith
  have hwc : b ⬝ᵥ load w = 30 * ∑ q, w q := by linarith
  -- Put any unused capacity in the first nonnegative vector. Both
  -- signed prices vanish there by equality in the packing dual.
  let u := x - (y + z + load w)
  have hu : 0 ≤ u := sub_nonneg.mpr hle
  have hum : u ∈ V := V.sub_mem hx (V.add_mem (V.add_mem hym hzm) (load_mem _))
  have hu0 : b ⬝ᵥ u = 0 := by
    unfold u
    rw [dotProduct_sub,dotProduct_add,dotProduct_add,hb' _ hx,ho,(divide h v).2]
    change pay h y - pay h z + 30 * ∑ q, w q - (b ⬝ᵥ y + b ⬝ᵥ z + b ⬝ᵥ load w) = _
    rw [← ha _ hym,← ha _ hzm,hwc,← hye,← hze,neg_dotProduct]
    ring
  have hau : a ⬝ᵥ u = 0 := by
    have hi := dotProduct_le_dotProduct_of_nonneg_right hpos hu
    have lo := dotProduct_le_dotProduct_of_nonneg_right hneg hu
    rw [neg_dotProduct] at lo
    linarith only [lo,hi,hu0]
  have hie : a ⬝ᵥ (y+u) = b ⬝ᵥ (y+u) := by
    rw [dotProduct_add,dotProduct_add,hau,hu0,hye]
  have full : y + u + z + load w = x := by unfold u; abel
  have hle' : y + u + z ≤ x :=
    (le_add_of_nonneg_right (load_nn hw.nn)).trans_eq full
  refine ⟨y+u,z,a,b,w,⟨V.add_mem hym hum,hzm,add_nonneg hy hu,hz,hle',hbn,hab,ha,
    tight hpos (add_nonneg hy hu) hie,?_⟩,hc,hw,hl,hwc,full,?_⟩
  · intro i hi
    have e : -a i = b i := tight hneg hz hze i hi
    linarith
  calc
    exteriorCost b x (y+u) z ≤ b ⬝ᵥ (x - (y+u+z)) := by
      unfold exteriorCost
      apply sum_le_sum
      intro i _
      split
      · next hi => simp [hi.1,hi.2]
      · exact mul_nonneg (hbn i) (sub_nonneg.mpr (hle' i))
    _ = 30 * ∑ q, w q := by rw [← full,add_sub_cancel_left,hwc]

end GroupOptimization.TrimodularIP.Negative
