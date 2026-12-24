import TrimodularIP.Caps.HalfGrid

/-! # Cap size and the four-site rule, Claim 7.A -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

open GroupOptimization.TrimodularIP.Positive

variable [Fintype κ] {h : LocalData D F γ I} {p i j k : ι} {q : Index ι κ → ℤ}

def Complete (h : LocalData D F γ I) := ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Hit h {i,j}

structure Cap (h : LocalData D F γ I) (S : Finset ι) : Prop where
  inside : S ⊆ I
  pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Hit h {i,j}
  triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → ¬ Hit h {i,j,k}

def Ordinary (h : LocalData D F γ I) (S : Finset ι) :=
  Cap h S ∧ ∀ T ⊆ S, ¬ Marked D I T

theorem Cap.subset (hc : Cap h S) (ht : T ⊆ S) : Cap h T :=
  ⟨ht.trans hc.inside,fun i hi j hj ↦ hc.pair i (ht hi) j (ht hj),
    fun i hi j hj k hk ↦ hc.triple i (ht hi) j (ht hj) k (ht hk)⟩

/-- Each hit set in the six-set cover can contain at most one other cap site. -/
theorem capBound (hc : Cap h S) : S.card ≤ 7 := by
  by_contra! hn
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  have hl (i) (hi : i ∈ S.erase p) := hc.pair p hp i (mem_erase.mp hi).2
    (Ne.symm (mem_erase.mp hi).1)
  have he : 6 < (S.erase p).card := by rw [card_erase_of_mem hp];omega
  obtain ⟨l,hl'⟩ := card_pos.mp (show 0 < (S.erase p).card by omega)
  obtain ⟨Z,hz,hq,hu⟩ := six h (hc.inside hp) ((hl _ hl').mono (by simp))
  choose! f hf hf' using fun i (hi : i ∈ S.erase p) ↦
    hu i (hc.inside (mem_erase.mp hi).2) (mem_erase.mp hi).1 (hl i hi)
  obtain ⟨i,hi,j,hj,hij,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (hz.trans_lt he)
    (f := f) (fun i hi ↦ hf i hi)
  obtain ⟨hq',hb,hp'⟩ := hq _ (hf i hi)
  apply hc.triple p hp i (mem_erase.mp hi).2 j (mem_erase.mp hj).2
    (Ne.symm (mem_erase.mp hi).1) (Ne.symm (mem_erase.mp hj).1) hij
  exact (hitSet_hit h hq' hb).mono
    (insert_subset hp' (insert_subset (hf' _ hi) (singleton_subset_iff.mpr (heq.symm ▸ hf' _ hj))))

omit [Fintype κ] in
theorem threeDot (a : ι → ℝ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    a ⬝ᵥ bit {i,j,k} = a i + (a j + a k) := by
  have he : univ.filter (fun t ↦ t = i ∨ t = j ∨ t = k) = ({i,j,k} : Finset ι) := by
    ext; simp
  simp [dotProduct,bit,← sum_filter,he,hij,hik,hjk]

/-- The proposed motion along three leaves belongs to the projected tangent cone. -/
theorem admitsThree (h : LocalData D F γ I) (hp : p ∈ I)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (n₁ : ¬ Hit h {p,i,j}) (n₂ : ¬ Hit h {p,i,k}) (n₃ : ¬ Hit h {p,j,k}) :
    Admitted h (halfSite p) (bit {i,j,k}) := by
  intro q hq ht
  rw [threeDot _ hij hik hjk]
  rcases (beta_nn hq.2).eq_or_lt with hz|hb
  · linarith [normal_zero h hq hz.symm i,normal_zero h hq hz.symm j,
      normal_zero h hq hz.symm k]
  obtain ⟨hb',hp'⟩ := half_tight h hp hq hb ht
  have hm := hitSet_hit h hq hb'
  have no {a b} (ha : a ∈ I) (hb : b ∈ I) (hn : ¬ Hit h {p,a,b})
      (ha' : normal h q a = 2/3) (hb' : normal h q b = 2/3) : False :=
    hn (hm.mono (insert_subset hp' (insert_subset (mem_filter.mpr ⟨ha,ha'⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,hb'⟩)))))
  rcases normal_hit h hq hb' hi with a|a
  · rw [a,(normal_hit h hq hb' hj).resolve_left (no hi hj n₁ a),
      (normal_hit h hq hb' hk).resolve_left (no hi hk n₂ a)]
    norm_num
  rcases normal_hit h hq hb' hj with b|b
  · rw [a,b,(normal_hit h hq hb' hk).resolve_left (no hj hk n₃ b)]
    norm_num
  rcases normal_hit h hq hb' hk with c|c <;> linarith

/-- A witness through the center and one leaf is tight throughout this
projected motion, with exactly the two other leaves missed. -/
theorem pairTight (h : LocalData D F γ I)
    (hj : j ∈ I) (hk : k ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hl : Hit h {p,i}) (n₁ : ¬ Hit h {p,i,j}) (n₂ : ¬ Hit h {p,i,k}) :
    ∃ q, Cancellation D F I q ∧ normal h q ⬝ᵥ halfSite p = beta q ∧
      normal h q ⬝ᵥ bit {i,j,k} = 0 ∧
      normal h q p = 2/3 ∧ normal h q i = 2/3 ∧
      normal h q j = -1/3 ∧ normal h q k = -1/3 := by
  obtain ⟨_,q,hq,hb,he⟩ := (hit_def _ _).mp hl
  have hp := he p (by simp)
  have hi := he i (by simp)
  have ht (a) (ha : a ∈ I) (hn : ¬ Hit h {p,i,a}) : normal h q a = -1/3 := by
    refine (normal_hit h hq hb ha).resolve_left fun e ↦ hn ?_
    apply (hitSet_hit h hq hb).mono
    exact insert_subset (mem_filter.mpr ⟨hl.1 (by simp),hp⟩)
      (insert_subset (mem_filter.mpr ⟨hl.1 (by simp),hi⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨ha,e⟩)))
  exact ⟨q,hq,by rw [halfSite,dotProduct_single,hp,hb];ring,
    by rw [threeDot _ hij hik hjk,hi,ht _ hj n₁,ht _ hk n₂];norm_num,
    hp,hi,ht _ hj n₁,ht _ hk n₂⟩

omit [Fintype κ] in
theorem fourSum (a b : ι → ℝ) (hpi : p ≠ i) (hpj : p ≠ j) (hpk : p ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hz : ∀ l, l ∉ ({p,i,j,k} : Finset ι) → a l * b l = 0) :
    a ⬝ᵥ b = a p * b p + (a i * b i + (a j * b j + a k * b k)) := by
  rw [dotProduct,← sum_subset (subset_univ ({p,i,j,k} : Finset ι)) (fun l _ hl ↦ hz l hl)]
  simp [hpi,hpj,hpk,hij,hik,hjk]

set_option maxHeartbeats 850000 in
/-- Any first blocking inequality along the three leaves gives a projected
vertex. The three persistent pair equalities leave just the step parameter. -/
theorem threeEndpoint (h : LocalData D F γ I)
    (hpi : p ≠ i) (hpj : p ≠ j) (hpk : p ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (li : Hit h {p,i}) (lj : Hit h {p,j}) (lk : Hit h {p,k})
    (n₁ : ¬ Hit h {p,i,j}) (n₂ : ¬ Hit h {p,i,k}) (n₃ : ¬ Hit h {p,j,k})
    {t : ℝ}
    (hq : Cancellation D F I q) (hq' : 0 < normal h q ⬝ᵥ bit {i,j,k})
    (hbq : normal h q ⬝ᵥ (halfSite p + t • bit {i,j,k}) = beta q) :
    ProjectedVertex D F Set.univ I (halfSite p + t • bit {i,j,k}) := by
  have hi : i ∈ I := li.1 (by simp)
  have hj : j ∈ I := lj.1 (by simp)
  have hk : k ∈ I := lk.1 (by simp)
  intro x y hx hy _ _ he
  let w := realMat D *ᵥ x
  have off (l) (hl : l ∈ I) (hn : l ∉ ({p,i,j,k} : Finset ι)) : w l = 0 := by
    have e := he l hl
    simp at hn
    simp [half_away hn.1,bit,hn.2] at e
    unfold w
    linarith [(hx.1 l).1,(hy.1 l).1]
  have ht (r) (hr : Cancellation D F I r) (ha : normal h r ⬝ᵥ halfSite p = beta r)
      (hz : normal h r ⬝ᵥ bit {i,j,k} = 0) : normal h r ⬝ᵥ w = normal h r p * (1/2) := by
    have hh := tightMidpoint h hx hy he r hr (by
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul,hz,mul_zero,add_zero,ha])
    rw [← ha,halfSite,dotProduct_single] at hh
    exact hh
  have hd (q : Index ι κ → ℤ) : normal h q ⬝ᵥ w =
      normal h q p * w p + (normal h q i * w i + (normal h q j * w j + normal h q k * w k)) := by
    apply fourSum _ _ hpi hpj hpk hij hik hjk
    intro l hl
    by_cases hm : l ∈ I
    · simp [off l hm hl]
    simp [normal,hm]
  obtain ⟨a,ha,hat,haz,ap,ai,aj,ak⟩ := pairTight h hj hk hij hik hjk li n₁ n₂
  obtain ⟨b,hb,hbt,hbz,bp,bj,bi,bk⟩ := pairTight h hi hk hij.symm hjk hik lj
    (by rwa [show ({p,j,i} : Finset ι) = {p,i,j} by ext; simp; tauto]) n₃
  obtain ⟨c,hc',hct,hcz,cp,ck,ci,cj⟩ := pairTight h hi hj hik.symm hjk.symm hij lk
    (by rwa [show ({p,k,i} : Finset ι) = {p,i,k} by ext; simp; tauto])
    (by rwa [show ({p,k,j} : Finset ι) = {p,j,k} by ext; simp; tauto])
  rw [show ({j,i,k} : Finset ι) = {i,j,k} by ext; simp; tauto] at hbz
  rw [show ({k,i,j} : Finset ι) = {i,j,k} by ext; simp; tauto] at hcz
  have ea := ht a ha hat haz
  have eb := ht b hb hbt hbz
  have ec := ht c hc' hct hcz
  rw [hd,ap,ai,aj,ak] at ea
  rw [hd,bp,bi,bj,bk] at eb
  rw [hd,cp,ci,cj,ck] at ec
  have wp : w p = 1/2 := by linarith only [ea,eb,ec]
  have wj : w j = w i := by linarith only [ea,eb]
  have wk : w k = w i := by linarith only [ea,ec]
  have ho : Over D I x (halfSite p + w i • bit {i,j,k}) := by
    intro l hl
    change w l = _
    by_cases hn : l ∈ ({p,i,j,k} : Finset ι)
    · simp at hn
      rcases hn with rfl|rfl|rfl|rfl <;>
        simp [bit,halfSite,wp,wj,wk,hpi,hpj,hpk,Ne.symm hpi,Ne.symm hpj,Ne.symm hpk]
    rw [off l hl hn]
    simp at hn
    simp [half_away hn.1,bit,hn.2]
  have eq := (over_dot h ho q).symm.trans ((tightMidpoint h hx hy he q hq hbq).trans hbq.symm)
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq
  rwa [mul_right_cancel₀ hq'.ne' (add_left_cancel eq)] at ho

/-- The endpoint keeps the center at 1/2, so its three positive leaves must
also reach at least 1/2 before the first blocking inequality. -/
theorem threeHalf (h : LocalData D F γ I)
    (hpi : p ≠ i) (hpj : p ≠ j) (hpk : p ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (li : Hit h {p,i}) (lj : Hit h {p,j}) (lk : Hit h {p,k})
    (n₁ : ¬ Hit h {p,i,j}) (n₂ : ¬ Hit h {p,i,k}) (n₃ : ¬ Hit h {p,j,k}) :
    Feasible D F I (halfSite p + (1/2:ℝ) • bit {i,j,k}) := by
  have hp : p ∈ I := li.1 (by simp)
  have hi : i ∈ I := li.1 (by simp)
  have hj : j ∈ I := lj.1 (by simp)
  have hk : k ∈ I := lk.1 (by simp)
  by_contra hn
  obtain ⟨t,ht,hu,hf,q,hq,hq',hbq⟩ := firstBlock h (half_feasible h hp)
    (admitsThree h hp hi hj hk hij hik hjk n₁ n₂ n₃) hn
  have hv := threeEndpoint h hpi hpj hpk hij hik hjk li lj lk n₁ n₂ n₃ hq hq' hbq
  have hc : (halfSite p + t • bit {i,j,k}) p = 1/2 := by simp [halfSite,bit,hpi,hpj,hpk]
  have hl : (halfSite p + t • bit {i,j,k}) i = t := by simp [half_away hpi.symm,bit]
  exact hu.not_ge ((halfGrid h hp hc hf hv hi (ht.trans_eq hl.symm)).trans_eq hl)

/-- With complete linkage, the fourth triple cannot be hit either. -/
theorem fourSite (h : LocalData D F γ I)
    (hpi : p ≠ i) (hpj : p ≠ j) (hpk : p ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (li : Hit h {p,i}) (lj : Hit h {p,j}) (lk : Hit h {p,k})
    (n₁ : ¬ Hit h {p,i,j}) (n₂ : ¬ Hit h {p,i,k}) (n₃ : ¬ Hit h {p,j,k}) :
    ¬ Hit h {i,j,k} := by
  have hp : p ∈ I := li.1 (by simp)
  have hf := threeHalf h hpi hpj hpk hij hik hjk li lj lk n₁ n₂ n₃
  intro hhit
  obtain ⟨_,q,hq,hb',he⟩ := (hit_def _ _).mp hhit
  have hle := (feasible_iff h _).mp hf q hq
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,halfSite,dotProduct_single,
    threeDot _ hij hik hjk,hb',he i (by simp),he j (by simp),he k (by simp)] at hle
  rcases normal_hit h hq hb' hp with e|e <;> linarith

end GroupOptimization.TrimodularIP.Caps
