import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions
import GroupOptimization.Circuits.Basic
import GroupOptimization.DeltaModularIP.Shared.PortSign.PortRigidity

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

/-! ## Statements -/

namespace terminalDifferencesInConnectedBlocks_aux_basis

open Finset Shared.PortSign

variable {I E V J : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {T : Matrix I E ℤ} {basis : I ↪ E} {P : Matrix V E ℚ}

private lemma linked_kernel (hId : T.submatrix id basis = 1)
    (hc : ConnectedBlock T basis) : linked (kernel T) := by
  intro S closed
  have cross (e : E) (he : e ∉ Set.range basis) (i) (hi : T i e ≠ 0) :
      basis i ∈ S ↔ e ∈ S := by
    let z := fund T basis e
    have sub : Function.support (S.indicator (rat z)) ⊆ Function.support z := by
      intro j hj h
      exact hj (by simp [rat,h])
    have eq := congrFun (line hId he (closed _ (inside hId e)) sub) (basis i)
    have hne : rat z (basis i) ≠ 0 := by simp [z,rat,on_basis he,hi]
    have one : rat z e = 1 := by simp [z,rat,off he]
    change S.indicator (rat z) (basis i) = S.indicator (rat z) e * rat z (basis i) at eq
    by_cases a : basis i ∈ S <;> by_cases b : e ∈ S <;> simp [a,b,one,hne,hne.symm] at eq <;> simp [a,b]
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact Or.inl h
  right
  apply Set.eq_univ_of_forall
  intro y
  have reach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc.preconnected x y)
  induction reach with
  | refl => exact hx
  | @tail u v _ e ih =>
    rcases e.2 with ⟨hv,i,rfl,h⟩|⟨hu,i,rfl,h⟩
    · exact (cross _ hv i h).mp ih
    · exact (cross _ hu i h).mpr ih

private lemma normalize {K : RationalSpace E} {x : E → ℚ} (h : atom K x) :
    ∃ (z : E → ℤ) (t : ℚ), Circuit K z ∧ t ≠ 0 ∧ rat z = t • x := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  change ∀ i, ∃ a : ℤ, algebraMap ℤ ℚ a = (d : ℤ) • x i at hd
  choose w hw using hd
  have nd : ((d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have eq (i) : (w i : ℚ) = (d : ℤ) * x i := by simpa using hw i
  have nw : w ≠ 0 := by
    intro zero
    exact h.2.1 (funext fun i ↦ by simpa [zero,nd] using (eq i).symm)
  obtain ⟨g,z,hg,wz,prim⟩ := Circuits.primitiveFactor nw
  have gn : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  let t : ℚ := (d : ℤ) / (g : ℚ)
  have nt : t ≠ 0 := div_ne_zero nd gn
  have rel : rat z = t • x := by
    funext i
    have a := eq i
    rw [wz,Int.cast_mul,Int.cast_natCast] at a
    change (z i : ℚ) = (d : ℤ) / (g : ℚ) * x i
    field_simp
    linear_combination a
  refine ⟨z,t,⟨fun zero ↦ nw (funext fun i ↦ by simp [wz,zero]),?_,prim,?_⟩,nt,rel⟩
  · change rat z ∈ K
    rw [rel]
    exact K.smul_mem _ h.1
  intro y ny hy sub
  have ex : x = t⁻¹ • rat z := by rw [rel,inv_smul_smul₀ nt]
  have se := support (inv_ne_zero nt) ex
  obtain ⟨c,rfl⟩ := h.2.2 y hy (sub.trans se.ge)
  have cn : c ≠ 0 := fun e ↦ ny (by simp [e])
  exact support (mul_ne_zero cn (inv_ne_zero nt)) (by rw [mul_smul,← ex])

variable [Fintype J] {a : J → V → ℚ}

/-- Pull back the coordinate forms of the homogeneous lift of the list. -/
private lemma dual (ha : AffineIndependent ℚ a) :
    ∃ f : J → ((V → ℚ) →ₗ[ℚ] ℚ), ∀ i j k,
      f i (a j - a k) = (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
  let L : (J → ℚ) →ₗ[ℚ] ((V → ℚ) × ℚ) :=
    { toFun := fun w ↦ (∑ i, w i • a i, ∑ i, w i)
      map_add' := by intro u v; simp [add_smul,sum_add_distrib]
      map_smul' := by intro c w; simp [smul_sum,smul_smul,mul_sum] }
  have ker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hh : (∑ i, w i • a i, ∑ i, w i) = (0,0) := hw
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    exact funext fun i ↦ ha.eq_zero_of_sum_eq_zero h2 h1 i (mem_univ _)
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective ker
  have ev (i : J) : g (a i,1) = Pi.single i 1 := by
    have eq : L (Pi.single i 1) = (a i,1) := by
      simp [L,Pi.single_apply,ite_smul]
    rw [← eq, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
  refine ⟨fun i ↦ (LinearMap.proj i).comp (g.comp (LinearMap.inl ℚ _ _)), ?_⟩
  intro i j k
  change g (a j - a k,0) i = _
  rw [show (a j - a k,(0 : ℚ)) = (a j,1) - (a k,1) by simp, map_sub,ev,ev]
  simp [Pi.single_apply]

omit [Fintype I] [DecidableEq I] in
private lemma all_pairs (ha : AffineIndependent ℚ a) (h : Images T P a)
    (link : linked (kernel T)) (i j : J) (hi : a i ∈ used T P (Set.range a))
    (hj : a j ∈ used T P (Set.range a)) (hne : a i ≠ a j) : Occurs T P (a i) (a j) := by
  obtain ⟨f,hf⟩ := dual ha
  let g (l) := (f l).comp P.mulVecLin
  have act (l : J) (hl : a l ∈ used T P (Set.range a)) : active (kernel T) (g l) := by
    obtain ⟨_,_,⟨k,rfl⟩,ne,hor⟩ := hl
    obtain ⟨z,hz,eq⟩ := hor.elim id reverse
    have neq : l ≠ k := fun e ↦ ne (congrArg a e)
    refine ⟨rat z,hz.2.1,?_⟩
    change f l (P *ᵥ rat z) ≠ 0
    change P *ᵥ rat z = _ at eq
    simp [eq,hf,neq]
  obtain ⟨x,hx,pi,pj⟩ := bothActive link (act _ hi) (act _ hj)
  obtain ⟨z,t,hz,ht,rel⟩ := normalize hx
  have nonzero (l) (p : g l x ≠ 0) : f l (P *ᵥ rat z) ≠ 0 := by
    change g l (rat z) ≠ 0
    rw [rel,map_smul,smul_eq_mul]
    exact mul_ne_zero ht p
  have h1 := nonzero _ pi
  have h2 := nonzero _ pj
  rcases h _ hz with eq|⟨u,v,eq⟩
  · simp [eq] at h1
  rw [eq,hf] at h1 h2
  have hi' : i = u ∨ i = v := by by_contra! hn; simp [hn.1,hn.2] at h1
  have hj' : j = u ∨ j = v := by by_contra! hn; simp [hn.1,hn.2] at h2
  have occ : Occurs T P (a u) (a v) := ⟨z,hz,eq⟩
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl
  · exact (hne rfl).elim
  · exact occ
  · exact reverse occ
  · exact (hne rfl).elim

variable {d : ℕ}

omit [Fintype I] [DecidableEq I] in
private lemma lower (u : Fin (d+1) → V → ℚ) (hu : AffineIndependent ℚ u)
    (h : ∀ i j, i ≠ j → Occurs T P (u i) (u j)) : d ≤ P.rank := by
  let F (i : Fin d) := u i.castSucc - u (Fin.last d)
  have li : LinearIndependent ℚ F := by
    have v := (affineIndependent_iff_linearIndependent_vsub ℚ u (Fin.last d)).mp hu
    exact v.comp (fun i : Fin d ↦ ⟨i.castSucc,Fin.castSucc_ne_last i⟩)
      (fun i j e ↦ Fin.castSucc_injective _ (congrArg Subtype.val e))
  have sub : Submodule.span ℚ (Set.range F) ≤ LinearMap.range P.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨z,_,hz⟩ := h _ _ (Fin.castSucc_ne_last i)
    exact ⟨rat z,hz⟩
  have le := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li,Fintype.card_fin] at le
  exact le

end terminalDifferencesInConnectedBlocks_aux_basis
open terminalDifferencesInConnectedBlocks_aux_basis in
/-- Lemma 11.1 (Terminal differences in connected blocks). For a connected integral
matrix with the specified identity column basis and coupling of positive rank r, exactly
r + 1 listed points occur. All ordered differences of distinct used points occur,
and successive differences give a unique integral factor with independent rows. -/
theorem terminalDifferencesInConnectedBlocks {I E V J : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [Fintype V] [Fintype J] (T : Matrix I E ℤ) (basis : I ↪ E)
    (P : Matrix V E ℚ) (a : J → V → ℚ) (r : ℕ)
    (hId : T.submatrix id basis = 1) (hP : P.submatrix id basis = 0)
    (ha : AffineIndependent ℚ a)
    (himages : ∀ z, Circuit (kernel T) z →
      let y := P *ᵥ (fun j ↦ (z j : ℚ))
      y = 0 ∨ ∃ i j, y = a i - a j)
    (hconnected : ConnectedBlock T basis) (hrank : P.rank = r) (hr : 0 < r) :
    ∃ u : Fin (r + 1) ↪ (V → ℚ), Set.range u = used T P (Set.range a) ∧
      (∀ i j, i ≠ j → Occurs T P (u i) (u j)) ∧
      ∃! A : Matrix (Fin r) E ℤ, P = differences u * overQ A ∧
        LinearIndependent ℚ (overQ A).row ∧ A.submatrix id basis = 0 := by
  have images : Images T P a := himages
  have cols := columns hId hP images
  let U := {i : J // a i ∈ used T P (Set.range a)}
  have inhabited : Nonempty U := by
    by_contra hn
    have zero : P = 0 := by
      ext v e
      by_cases h : P.col e = 0
      · exact congrFun h v
      obtain ⟨i,_,hi,_⟩ := cols e h
      exact (hn ⟨⟨i,hi⟩⟩).elim
    rw [zero,Matrix.rank_zero] at hrank
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr inhabited).ne'
  let e := (Fintype.equivFinOfCardEq hd).symm
  let f : Fin (d+1) ↪ J := e.toEmbedding.trans (Function.Embedding.subtype _)
  let u : Fin (d+1) ↪ (V → ℚ) := f.trans ⟨a,ha.injective⟩
  have range : Set.range u = used T P (Set.range a) := by
    ext p
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hp
      obtain ⟨i,rfl⟩ := hp.1
      obtain ⟨j,eq⟩ := e.surjective (⟨i,hp⟩ : U)
      exact ⟨j,congrArg (fun x : U ↦ a x.val) eq⟩
  have occ : ∀ i j, i ≠ j → Occurs T P (u i) (u j) :=
    fun i j ne ↦ all_pairs ha images (linked_kernel hId hconnected)
      (f i) (f j) (e i).property (e j).property (u.injective.ne ne)
  obtain ⟨A,hA⟩ := factor (P := P) u (by
    intro c hc
    obtain ⟨i,j,hi,hj,h⟩ := cols c hc
    rw [← range] at hi hj
    obtain ⟨k,hk⟩ := hi
    obtain ⟨l,hl⟩ := hj
    exact ⟨k,l,by rw [hk,hl,h]⟩)
  have lo := lower u (ha.comp_embedding f) occ
  have up : P.rank ≤ d := by
    rw [hA]
    exact (Matrix.rank_mul_le_left _ _).trans ((differences u).rank_le_card_width.trans_eq
      (Fintype.card_fin _))
  have ed : r = d := hrank.symm.trans (le_antisymm up lo)
  rw [ed]
  exact ⟨u,range,occ,terminalDifferencesInConnectedBlocks_aux_basis.unique u hP A hA lo⟩

end GroupOptimization.DeltaModularIP
end
