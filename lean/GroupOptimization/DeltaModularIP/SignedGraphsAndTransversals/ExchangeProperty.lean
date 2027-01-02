import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ExchangePropertyHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

section

open Ports Finset

variable {G : Type} [AddCommGroup G] {C : TraceTable G}

private def exchangeProperty_aux_project (s : ℕ) : ((Fin s ⊕ Fin 3) → ℤ) →+ Triple where
  toFun x i := x (.inr i)
  map_add' _ _ := rfl
  map_zero' := rfl

private def exchangeProperty_aux_value {n : ℕ} (γ : Fin n → G) : ((Fin n ⊕ Fin 3) → ℤ) →+ G where
  toFun x := IP.evaluate γ (x ∘ Sum.inl)
  map_zero' := by simp [IP.evaluate]
  map_add' x y := by simp [IP.evaluate, add_smul, sum_add_distrib]

private theorem exchangeProperty_aux_realized (h : 0 < C.size)
    (ht : GroupConstrainedIP.TURealizable (asTable C h)) : C.Exchange := by
  let T := asTable C h
  obtain ⟨s,p,A,l,u,c,γ,hA,hW,hT⟩ := ht
  let proj := exchangeProperty_aux_project s
  let val := exchangeProperty_aux_value γ
  let cost := exchangeProperty_aux_value c
  have unpair (x : Fin s ⊕ Fin 3 → ℤ) : Sum.elim (x ∘ Sum.inl) (proj x) = x := by
    ext (i | j) <;> rfl
  let K := fun x ↦ A *ᵥ x = 0 ∧ l ≤ x ∧ x ≤ u
  have lattice (x) (h : A *ᵥ x = 0) : proj x ∈ W :=
    hW (x ∘ Sum.inl) (proj x) (by rwa [unpair])
  have attain : ∀ ⦃q h a⦄, T.offers q h a →
      ∃ x, K x ∧ proj x = q ∧ val x = h ∧ cost x = a := by
    intro q h a ha
    obtain ⟨z,⟨hz,hl,hu,he⟩,hc⟩ := ((hT q (T.lattice ha.mem) h a).mp ha).1
    exact ⟨Sum.elim z q, ⟨hz,hl,hu⟩, rfl, he, hc⟩
  have bound (x) (hx : K x) : ∃ a, T.offers (proj x) (val x) a ∧ a ≤ cost x := by
    let q := proj x
    let F : Set (Fin s → ℤ) := {z | K (Sum.elim z q) ∧ IP.evaluate γ z = val x}
    have hn : x ∘ Sum.inl ∈ F := ⟨by rw [show q = proj x from rfl, unpair]; exact hx, rfl⟩
    have hf : F.Finite :=
      (Set.finite_Icc (l ∘ Sum.inl) (u ∘ Sum.inl)).subset fun z hz ↦
        ⟨fun i ↦ hz.1.2.1 (.inl i), fun i ↦ hz.1.2.2 (.inl i)⟩
    obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_min_image (IP.evaluate c) ⟨_,hf.mem_toFinset.mpr hn⟩
    obtain ⟨⟨ha,hl,hu⟩,he⟩ := hf.mem_toFinset.mp hz
    refine ⟨IP.evaluate c z, (hT _ (lattice _ hx.1) _ _).mpr ?_, hm _ (hf.mem_toFinset.mpr hn)⟩
    exact ⟨⟨z,⟨ha,hl,hu,he⟩,rfl⟩,fun w hw ↦ hm w
      (hf.mem_toFinset.mpr ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩)⟩
  intro i j
  obtain ⟨x,hx,hqx,hax,hcx⟩ := attain (q := (C.entry i).q) (h := (C.entry i).h)
    (a := (C.entry i).c) ⟨i,rfl⟩
  obtain ⟨y,hy,hqy,hay,hcy⟩ := attain (q := (C.entry j).q) (h := (C.entry j).h)
    (a := (C.entry j).c) ⟨j,rfl⟩
  obtain ⟨cs,hs,hcs⟩ := liftSteps hA (y-x) (by rw [mulVec_sub,hy.1,hx.1,sub_zero])
  let f := cs.get
  have he : ∑ i, f i = y - x := by rw [← Fin.sum_ofFn, List.ofFn_get,hs]
  have hc (i) := hcs _ (cs.get_mem i)
  dsimp only
  rw [← hqx, ← hqy, ← hax, ← hay, ← hcx, ← hcy]
  refine ⟨cs.length, fun a ↦ proj (f a), fun a ↦ val (f a), fun a ↦ cost (f a),
    by rw [← map_sum, he, map_sub], by rw [← map_sum, he, map_sub],
    by rw [← map_sum, he, map_sub], ?_, ?_⟩
  · intro a
    refine ⟨⟨lattice _ (hc a).1, fun k ↦ (hc a).2.1 (.inr k)⟩, fun k ↦ ?_⟩
    have hi := (hc a).2.2 (.inr k)
    change min 0 (y (.inr k) - x (.inr k)) ≤ f a (.inr k) ∧
      f a (.inr k) ≤ max 0 (y (.inr k) - x (.inr k)) at hi
    change 0 ≤ f a (.inr k) * (y (.inr k) - x (.inr k)) ∧
      |f a (.inr k)| ≤ |y (.inr k) - x (.inr k)|
    rw [mul_nonneg_iff, abs_le, abs_eq_max_neg]
    omega
  intro J
  have hsub := conformal_subsum (c := f) (fun a _ ↦ (hc a).2.2) (subset_univ J)
  rw [he] at hsub
  have hz : K (x + ∑ a ∈ J, f a) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mulVec_add, hx.1, zero_add, mulVec_sum]
      exact sum_eq_zero fun a _ ↦ (hc a).1
    all_goals
      intro k
      have hi := hsub k
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      have hxl : l k ≤ x k := hx.2.1 k
      have hxu : x k ≤ u k := hx.2.2 k
      have hyl : l k ≤ y k := hy.2.1 k
      have hyu : y k ≤ u k := hy.2.2 k
      omega
  obtain ⟨v, hv, le⟩ := bound _ hz
  rw [map_add, map_sum, map_add, map_sum] at hv
  rw [map_add, map_sum] at le
  exact ⟨v, hv, le⟩

private theorem exchangeProperty_aux_split (hC : C.Exchange) (h : 0 < C.size) :
    (asTable C h).Splitting := by
  intro x a u y b v hx hy
  obtain ⟨m,z,g,c,hz,hg,hc,step,sub⟩ := exchangeProperty_aux_steps hC hx hy
  refine ⟨⟨m,z,g⟩, hz, hg, fun i ↦ ⟨(step i).1, exchangeProperty_aux_conformal (step i).2⟩, ?_⟩
  intro s _ block
  choose price offer le using fun j ↦ sub (univ.filter fun i ↦ block i = j)
  refine ⟨price, offer, ?_⟩
  exact (sum_le_sum (fun j _ ↦ sub_le_iff_le_add'.mpr (le j))).trans
    (le_of_eq ((sum_fiberwise univ block c).trans hc))

private theorem exchangeProperty_aux_box [Fintype G] (hC : C.Exchange) :
    ∃ l u, (↑C.domain : Set Triple) = traceBox l u := by
  by_cases h : 0 < C.size
  · let T := asTable C h
    have ne : C.domain.Nonempty := ⟨_, T.row_mem ⟨0,h⟩⟩
    choose lo hlo hmin using fun i : Fin 3 ↦ C.domain.exists_min_image (fun x ↦ x i) ne
    choose hi hhi hmax using fun i : Fin 3 ↦ C.domain.exists_max_image (fun x ↦ x i) ne
    have he : (↑C.domain : Set Triple) = GroupConstrainedIP.traceBox C.domain :=
      (GroupConstrainedIP.traceBoxes T (exchangeProperty_aux_split hC h)).1
    refine ⟨fun i ↦ lo i i, fun i ↦ hi i i, ?_⟩
    ext x
    constructor
    · intro hx
      exact ⟨T.lattice hx, fun i ↦ hmin i _ hx, fun i ↦ hmax i _ hx⟩
    intro hx
    rw [he]
    exact ⟨hx.1, fun i ↦ ⟨⟨_, hlo i, hx.2.1 i⟩, ⟨_, hhi i, hx.2.2 i⟩⟩⟩
  · refine ⟨fun _ ↦ 1, 0, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, _⟩ := mem_image.mp hx
      exact (h (Nat.zero_lt_of_lt i.isLt)).elim
    · intro hx
      exact (show ¬ (1:ℤ) ≤ 0 from by decide) (le_trans (hx.2.1 0) (hx.2.2 0)) |>.elim

omit [AddCommGroup G] in
private theorem exchangeProperty_aux_le {x : Triple} {a : G} {u : ℚ}
    (hx : C.Offers x a u) : C.cheapest x ≤ u := by
  obtain ⟨i, hi⟩ := hx
  unfold TraceTable.cheapest
  exact (Finset.inf_le (f := fun j ↦ if (C.entry j).q = x then
    ((C.entry j).c : WithTop ℚ) else ⊤) (mem_univ i)).trans (by simp [hi])

omit [AddCommGroup G] in
private theorem exchangeProperty_aux_min {x : Triple} (hx : x ∈ C.domain) :
    ∃ a u, C.Offers x a u ∧ C.cheapest x = u := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, hj⟩ := univ.exists_mem_eq_inf ⟨i,mem_univ i⟩
    (fun j ↦ if (C.entry j).q = (C.entry i).q then ((C.entry j).c : WithTop ℚ) else ⊤)
  change C.cheapest (C.entry i).q = _ at hj
  split at hj
  next h => exact ⟨_, _, ⟨j, by rw [← h]⟩, hj⟩
  next =>
    have le := exchangeProperty_aux_le (C := C) (x := (C.entry i).q) (a := (C.entry i).h)
      (u := (C.entry i).c) ⟨i,rfl⟩
    rw [hj] at le
    simp at le

private theorem exchangeProperty_aux_between (x z w : Triple) (hz : Transfer z) (hw : Transfer w)
    (h : z = w ∨ z ⬝ᵥ w = 1) : x ⊓ (x + z + w) ≤ x + z ∧ x + z ≤ x ⊔ (x + z + w) := by
  have same (i : Fin 3) : 0 ≤ z i * w i := by
    rcases h with rfl | dot
    · exact mul_self_nonneg _
    have bd (i : Fin 3) : z i * w i ≤ |z i| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hw.1.2 i))
    have zero : z 0 + z 1 + z 2 = 0 := hz.1.1
    have bnd : |z 0| + |z 1| + |z 2| ≤ 2 := by
      have h₀ := abs_le.mp (hz.1.2 0)
      have h₁ := abs_le.mp (hz.1.2 1)
      have h₂ := abs_le.mp (hz.1.2 2)
      simp only [abs_eq_max_neg]
      omega
    rw [dotProduct, Fin.sum_univ_three] at dot
    have h₀ := bd 0
    have h₁ := bd 1
    have h₂ := bd 2
    by_contra! lt
    have pos : 1 ≤ |z i| := by
      have ne : z i ≠ 0 := fun eq ↦ by simp [eq] at lt
      exact Int.add_one_le_of_lt (abs_pos.mpr ne)
    fin_cases i <;> norm_num at pos lt <;> omega
  constructor <;> intro i <;>
    simp only [Pi.inf_apply, Pi.sup_apply, Pi.add_apply]
  all_goals
    rcases mul_nonneg_iff.mp (same i) with h|h <;> omega

private theorem exchangeProperty_aux_root [Fintype G] (hC : C.Exchange) :
    RootInequalities C.cheapest ↑C.domain false := by
  intro x hx z w hz hw h hy _
  obtain ⟨a,u,hu,hu'⟩ := exchangeProperty_aux_min (C := C) hx
  obtain ⟨b,v,hv,hv'⟩ := exchangeProperty_aux_min (C := C) hy
  have pos : 0 < C.size := by obtain ⟨i,_⟩ := hu; exact Nat.zero_lt_of_lt i.isLt
  let T := asTable C pos
  have inW : x + z ∈ W := by
    have hx' : x 0 + x 1 + x 2 = 0 := T.lattice hx
    have hz' : z 0 + z 1 + z 2 = 0 := hz.1.1
    simp only [W, Set.mem_ofPred_eq, Pi.add_apply]
    omega
  obtain ⟨lo, hi⟩ := exchangeProperty_aux_between x z w hz hw h
  have interp := ((GroupConstrainedIP.splittingAndInterpolation T).2
    (exchangeProperty_aux_split hC pos)).2.1
  obtain ⟨a',b',u',v',_,h₁,h₂,le⟩ := interp x a u _ b v hu hv _ inW lo hi
  rw [show x + (x + z + w) - (x + z) = x + w by abel] at h₂
  rw [hu', hv']
  refine (add_le_add (exchangeProperty_aux_le (C := C) (a := a') (u := u') h₁)
    (exchangeProperty_aux_le (C := C) (a := b') (u := v') h₂)).trans ?_
  exact_mod_cast le

omit [AddCommGroup G] in
private theorem exchangeProperty_aux_dom {x : Triple} {a : G} {v : ℚ}
    (h : C.Offers x a v) : x ∈ C.domain := by
  obtain ⟨i, hi⟩ := h
  exact mem_image.mpr ⟨i,mem_univ _,by simp [hi]⟩

private theorem exchangeProperty_aux_affine {ψ : Triple → ℚ} (h : AffineCost ψ) :
    ∃ p : Triple →+ ℚ, ∀ x z, ψ (x + z) = ψ x + p z := by
  obtain ⟨b, p, hp⟩ := h
  let f : Triple →+ ℚ := {
    toFun := fun x ↦ ∑ i, p i * x i
    map_zero' := by simp
    map_add' := by simp [mul_add, sum_add_distrib] }
  exact ⟨f, fun x z ↦ by rw [hp, hp]; change b + f (x + z) = b + f x + f z; rw [map_add, add_assoc]⟩

private theorem exchangeProperty_aux_change (hC : C.Exchange) (D : TraceTable G)
    (ch : TableChange C D.Offers) : D.Exchange := by
  intro i j
  let x := D.entry i
  let y := D.entry j
  have hx : D.Offers x.q x.h x.c := ⟨i, rfl⟩
  have hy : D.Offers y.q y.h y.c := ⟨j, rfl⟩
  rcases ch with ⟨l,u,he⟩ | ⟨t,_,he⟩ | ⟨ψ,hψ,he⟩ | ⟨φ,hφ,he⟩
  · obtain ⟨ex, lx, lo, hi⟩ := (he _ _ _).mp hx
    obtain ⟨ey, _, lo', hi'⟩ := (he _ _ _).mp hy
    obtain ⟨m,z,a,c,hz,ha,hc,step,sub⟩ := exchangeProperty_aux_steps hC ex ey
    refine ⟨m,z,a,c,hz,ha,hc,step,fun J ↦ ?_⟩
    obtain ⟨v,hv,le⟩ := sub J
    refine ⟨v, (he _ _ _).mpr ⟨hv, ?_⟩, le⟩
    have hw : x.q + ∑ j ∈ J, z j ∈ W := by
      obtain ⟨k,hk⟩ := hv
      simpa [hk] using C.valid k
    have h := conformal_subsum (c := z) (fun i _ ↦
      ConformalWithin (exchangeProperty_aux_conformal (step i).2) (step i).1.2)
      (subset_univ J)
    rw [hz] at h
    refine ⟨hw, ?_, ?_⟩
    all_goals
      intro k
      have hk := h k
      have lx : l k ≤ x.q k := lo k
      have ly : l k ≤ y.q k := lo' k
      have ux : x.q k ≤ u k := hi k
      have uy : y.q k ≤ u k := hi' k
      simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
      unfold x y at *
      omega
  · obtain ⟨m,z,a,c,hz,ha,hc,step,sub⟩ := exchangeProperty_aux_steps hC
      ((he _ _ _).mp hx) ((he _ _ _).mp hy)
    rw [sub_sub_sub_cancel_right] at hz step
    refine ⟨m,z,a,c,hz,ha,hc,step,fun J ↦ ?_⟩
    obtain ⟨v,hv,le⟩ := sub J
    refine ⟨v, (he _ _ _).mpr ?_, le⟩
    rwa [add_sub_right_comm]
  · obtain ⟨p,hp⟩ := exchangeProperty_aux_affine hψ
    obtain ⟨m,z,a,c,hz,ha,hc,step,sub⟩ := exchangeProperty_aux_steps hC
      ((he _ _ _).mp hx) ((he _ _ _).mp hy)
    refine ⟨m,z,a,fun i ↦ c i + p (z i),hz,ha,?_,step,fun J ↦ ?_⟩
    · have hh := hp x.q (y.q - x.q)
      rw [add_sub_cancel] at hh
      rw [sum_add_distrib, hc, ← map_sum, hz]
      change _ = y.c - x.c
      linarith
    obtain ⟨v,hv,le⟩ := sub J
    refine ⟨v + ψ (x.q + ∑ i ∈ J, z i), (he _ _ _).mpr ?_, ?_⟩
    · rw [add_sub_cancel_right]
      exact hv
    rw [sum_add_distrib, ← map_sum, hp]
    change _ ≤ x.c + _
    linarith
  · have ex := (he _ _ _).mp hx
    have ey := (he _ _ _).mp hy
    obtain ⟨m,z,a,c,hz,ha,hc,step,sub⟩ := exchangeProperty_aux_steps hC ex ey
    obtain ⟨t,_,b,p,hp⟩ := hφ
    have mem (i : Fin m) : z i ∈ traceLattice C := by
      obtain ⟨_,hu,_⟩ := sub {i}
      rw [sum_singleton] at hu
      exact AddSubgroup.subset_closure ⟨_, exchangeProperty_aux_dom hu, _,
        exchangeProperty_aux_dom ex, by abel⟩
    let z' (i) : traceLattice C := ⟨z i, mem i⟩
    have shift (J : Finset (Fin m)) :
        φ (x.q + ∑ i ∈ J, z i) = φ x.q + ∑ i ∈ J, p (z' i) := by
      obtain ⟨_,hu,_⟩ := sub J
      obtain ⟨h₀,e₀⟩ := hp _ (exchangeProperty_aux_dom ex)
      obtain ⟨h₁,e₁⟩ := hp _ (exchangeProperty_aux_dom hu)
      have eq : (⟨_,h₁⟩ : traceLattice C) = ⟨_,h₀⟩ + ∑ i ∈ J, z' i := by
        apply (traceLattice C).subtype_injective
        rw [map_add, map_sum]
        change x.q + (∑ i ∈ J, z i) - t = (x.q - t) + ∑ i ∈ J, z i
        abel
      rw [e₁, e₀, eq, map_add, map_sum, add_assoc]
    refine ⟨m,z,fun i ↦ a i + p (z' i),c,hz,?_,hc,step,fun J ↦ ?_⟩
    · have hh := shift univ
      rw [hz, add_sub_cancel] at hh
      rw [sum_add_distrib, ha, hh]
      change _ = y.h - x.h
      abel
    obtain ⟨v,hv,le⟩ := sub J
    refine ⟨v, (he _ _ _).mpr ?_, le⟩
    rw [sum_add_distrib, shift]
    convert hv using 2
    change x.h + _ - _ = _
    abel

private theorem exchangeProperty_aux_subgroup (hC : C.Exchange) (H : AddSubgroup G)
    (all : ∀ i, (C.entry i).h ∈ H) (D : TraceTable H)
    (he : ∀ x a u, D.Offers x a u ↔ C.Offers x a.val u) : D.Exchange := by
  intro i j
  let x := D.entry i
  let y := D.entry j
  obtain ⟨m,z,a,c,hz,ha,hc,step,sub⟩ := exchangeProperty_aux_steps hC
    ((he x.q x.h x.c).mp ⟨i,rfl⟩) ((he y.q y.h y.c).mp ⟨j,rfl⟩)
  have mem (i) : a i ∈ H := by
    obtain ⟨_,⟨k,hk⟩,_⟩ := sub {i}
    have hx := all k
    simp only [hk, sum_singleton] at hx
    exact (H.add_mem_cancel_left x.h.property).mp hx
  let a' (i) : H := ⟨a i, mem i⟩
  refine ⟨m,z,a',c,hz,?_,hc,step,fun J ↦ ?_⟩
  · apply H.subtype_injective
    rw [map_sum, map_sub]
    exact ha
  obtain ⟨v,hv,le⟩ := sub J
  refine ⟨v, (he _ _ _).mpr ?_, le⟩
  change C.Offers _ (H.subtype (x.h + ∑ i ∈ J, a' i)) v
  rw [map_add, map_sum]
  exact hv

omit [AddCommGroup G] in
private theorem exchangeProperty_aux_filter (C : TraceTable G) (ψ : Triple → ℚ) (t : ℚ) :
    ∃ D : TraceTable G, ∀ x a v, D.Offers x a v ↔ C.Offers x a v ∧ v + ψ x ≤ t := by
  let S := {i // (C.entry i).c + ψ (C.entry i).q ≤ t}
  let e := (Fintype.equivFin S).symm
  let f := fun j ↦ (e j).val
  let D : TraceTable G := ⟨Fintype.card S, C.entry ∘ f, fun j ↦ C.valid _,
    C.distinct.comp (Subtype.val_injective.comp e.injective)⟩
  refine ⟨D, fun x a v ↦ ?_⟩
  constructor
  · rintro ⟨j,hj⟩
    change C.entry (f j) = _ at hj
    have h : (C.entry (f j)).c + ψ (C.entry (f j)).q ≤ t := (e j).property
    exact ⟨⟨f j,hj⟩, by simpa [hj] using h⟩
  rintro ⟨⟨i,hi⟩, le⟩
  let k : S := ⟨i, by simpa [hi] using le⟩
  exact ⟨e.symm k, by change C.entry (e (e.symm k)).val = _; rw [e.apply_symm_apply]; exact hi⟩

private theorem exchangeProperty_aux_keep (hC : C.Exchange) (ψ : Triple → ℚ) (hψ : AffineCost ψ)
    (nn : ∀ i, 0 ≤ (C.entry i).c + ψ (C.entry i).q)
    (t : ℚ) (gap : ∀ i, (C.entry i).c + ψ (C.entry i).q ≤ t + t →
      (C.entry i).c + ψ (C.entry i).q ≤ t)
    {D : TraceTable G} (he : ∀ x a v, D.Offers x a v ↔ C.Offers x a v ∧ v + ψ x ≤ t) :
    D.Exchange := by
  intro i j
  let x := D.entry i
  let y := D.entry j
  obtain ⟨ex, lx⟩ := (he x.q x.h x.c).mp ⟨i,rfl⟩
  obtain ⟨ey, ly⟩ := (he y.q y.h y.c).mp ⟨j,rfl⟩
  obtain ⟨m,z,a,c,hz,ha,hc,step,sub⟩ := exchangeProperty_aux_steps hC ex ey
  obtain ⟨p,hp⟩ := exchangeProperty_aux_affine hψ
  refine ⟨m,z,a,c,hz,ha,hc,step,fun J ↦ ?_⟩
  obtain ⟨u, hu, lu⟩ := sub J
  obtain ⟨v, hv, lv⟩ := sub Jᶜ
  refine ⟨u, (he _ _ _).mpr ⟨hu, ?_⟩, lu⟩
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  have h₀ := nn l
  have h₁ := gap k
  simp only [hk, hl, hp] at h₀ h₁
  rw [hp]
  apply h₁
  have hq := congrArg p (J.sum_add_sum_compl z)
  rw [hz, map_add, map_sub] at hq
  have hh := hp x.q (y.q - x.q)
  rw [add_sub_cancel, map_sub] at hh
  linarith [J.sum_add_sum_compl c]

end

private def exchangeProperty_aux_next {n : ℕ} (w : Fin n → ℚ) (t : ℚ) :=
  if ∃ i, t < w i ∧ w i ≤ t + t then t / 2 else t

private theorem exchangeProperty_aux_gap {n : ℕ} (w : Fin n → ℚ) (T : ℚ) (ht : 0 < T) :
    let t := (exchangeProperty_aux_next w)^[n] T
    (∃ j ≤ n, t = T / 2 ^ j) ∧ ∀ i, w i ≤ t + t → w i ≤ t := by
  let F := exchangeProperty_aux_next w
  let A (t : ℚ) := Finset.univ.filter fun i ↦ t < w i ∧ w i ≤ t + t
  let B (t : ℚ) := Finset.univ.filter fun i ↦ w i ≤ t + t
  have inv (k : ℕ) : (∃ j ≤ k, F^[k] T = T / 2 ^ j) ∧
      ((A (F^[k] T)).Nonempty → (B (F^[k] T)).card + k ≤ n) := by
    induction k with
    | zero =>
      exact ⟨⟨0, le_rfl, by simp⟩, fun _ ↦ by simpa using Finset.card_le_univ (B T)⟩
    | succ k ih =>
      obtain ⟨⟨j,hj,eq⟩, size⟩ := ih
      let t := F^[k] T
      rw [Function.iterate_succ_apply']
      by_cases h : ∃ i, t < w i ∧ w i ≤ t + t
      · have hf : F t = t / 2 := ite_eq_left h
        change (∃ j ≤ k+1, F t = T / 2 ^ j) ∧ ((A (F t)).Nonempty → (B (F t)).card + (k+1) ≤ n)
        rw [hf]
        refine ⟨⟨j+1, Nat.succ_le_succ hj, by rw [pow_succ, ← div_div]; exact congrArg (· / 2) eq⟩, fun _ ↦ ?_⟩
        obtain ⟨i,hi,hii⟩ := h
        have le := size ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hii⟩⟩
        have pos : 0 < t := by unfold t; rw [eq]; positivity
        have sub : B (t / 2) ⊂ B t := by
          refine ⟨fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun h ↦ ?_⟩
          · linarith [(Finset.mem_filter.mp hl).2]
          · have hh := h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hii⟩)
            linarith [(Finset.mem_filter.mp hh).2]
        have hs := Finset.card_lt_card sub
        change (B t).card + k ≤ n at le
        omega
      · have hf : F t = t := ite_eq_right h
        rw [show F (F^[k] T) = t from hf]
        refine ⟨⟨j,by omega,eq⟩, ?_⟩
        rintro ⟨i,hi⟩
        exact (h ⟨i,(Finset.mem_filter.mp hi).2⟩).elim
  obtain ⟨he,hi⟩ := inv n
  refine ⟨he, fun i h ↦ le_of_not_gt fun lt ↦ ?_⟩
  have size := hi ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,h⟩⟩
  have hb : 0 < (B (F^[n] T)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  omega

section

open RationalTape
open private num_divInt_bound from GroupOptimization.Computation.RationalSize

private lemma exchangeProperty_aux_fractionSize (a : ℤ) (b : ℕ) (hb : b ≠ 0) :
    ratSize (Rat.divInt a b) ≤ 1 + a.natAbs.size + b.size := by
  have den : (Rat.divInt a b).den ∣ b := Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.size_le_size (num_divInt_bound a (b : ℤ) (Int.ofNat_ne_zero.mpr hb))) _)
    (Nat.size_le_size (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) den))

/-- Doubling changes only the unreduced numerator and halving only the
unreduced denominator. In either case reduction can only shorten the result. -/
private lemma exchangeProperty_aux_dyadic (q : ℚ) :
    ratSize (q + q) ≤ ratSize q + 1 ∧ ratSize (q / 2) ≤ ratSize q + 1 := by
  have double (n : ℕ) : (n+n).size ≤ n.size+1 := by
    simpa using Nat.size_add_le_max n n
  constructor
  · have eq : q+q = Rat.divInt (q.num + q.num) q.den := by
      rw [Rat.divInt_eq_div,Int.cast_add,Int.cast_natCast,add_div,q.num_div_den]
    rw [eq]
    refine (exchangeProperty_aux_fractionSize _ _ q.den_nz).trans ?_
    have h := (Nat.size_le_size (Int.natAbs_add_le q.num q.num)).trans (double _)
    unfold ratSize
    omega
  have eq : q / 2 = Rat.divInt q.num (q.den + q.den : ℕ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,Nat.cast_add,← mul_two,← div_div,q.num_div_den]
  rw [eq]
  refine (exchangeProperty_aux_fractionSize _ _ (by have := q.pos; omega)).trans ?_
  have h := double q.den
  unfold ratSize
  omega

private lemma exchangeProperty_aux_iterateSize {n : ℕ} (w : Fin n → ℚ) (q : ℚ) (j : ℕ) :
    ratSize ((exchangeProperty_aux_next w)^[j] q) ≤ ratSize q + j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rw [exchangeProperty_aux_next]
    split
    · exact (exchangeProperty_aux_dyadic _).2.trans (Nat.succ_le_succ ih)
    exact ih.trans (by omega)

private lemma exchangeProperty_aux_decodeSize {n : ℕ} (w : IP.Fractions n) (i : Fin n) :
    ratSize (w.val i) ≤ 2 * (Value.fractions w).width := by
  have h := ratSize_div (w.num i : ℚ) (w.den i : ℚ) (by exact_mod_cast (w.pos i).ne')
  have h₁ := Value.rats_entry (fun j ↦ (w.num j : ℚ)) i
  have h₂ := Value.rats_entry (fun j ↦ (w.den j : ℚ)) i
  refine h.trans ?_
  rw [Value.fractions,Value.width,Value.integerVector]
  omega

/-- The spare term pays for the joins and the quadratic loop overhead.
The same syntax and the same output are used for both charges. -/
private def exchangeProperty_aux_Charged (m B : ℕ) (p : Program) (x : Value) (a : ℕ)
    (y : Value) : Prop :=
  Interface.Operations p x a y ∧ ∃ c, p.Exec x c y ∧ c.calls = 0 ∧
    c.time + ((64 * (m+2))^2 + 2) ≤ a * (2 * ((64 * (m+2))^2 + 2)) ∧
    c.bits ≤ B ∧ y.width ≤ B

namespace exchangeProperty_aux_Charged

variable {m B a b : ℕ} {p q r : Program} {x y z : Value}

private lemma prim {p : Prim} (h : p.eval x = some y)
    (small : x.words + y.words + 1 ≤ 64 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.fractions,Value.integerVector,Value.rats]; omega)
    (width : max x.width y.width ≤ B := by
      simp +zetaDelta only [Value.width,start,ratSize_one,sub_self,ratSize_zero]; omega) :
    exchangeProperty_aux_Charged m B (.code (.rational (.prim p))) x 1 y := by
  refine ⟨.prim h,_,.code (.rational (.prim h)),rfl,?_,width,(le_max_right _ _).trans width⟩
  simp only [Cost.step,one_mul]
  have := Nat.pow_le_pow_left small 2
  omega

private lemma comp (h : exchangeProperty_aux_Charged m B p x a y)
    (k : exchangeProperty_aux_Charged m B q y b z) :
    exchangeProperty_aux_Charged m B (.comp p q) x (a+b) z := by
  obtain ⟨h,c,i,ic,hc,bc,wy⟩ := h
  obtain ⟨k,d,j,jc,hd,bd,wz⟩ := k
  refine ⟨.comp h k,_,.comp i j,by simp [Cost.join,ic,jc],?_,max_le bc bd,wz⟩
  simp only [Cost.join,add_mul]
  omega

private lemma pair (h : exchangeProperty_aux_Charged m B p x a y)
    (k : exchangeProperty_aux_Charged m B q x b z)
    (small : 1 + y.words + z.words + (Value.pair y z).words ≤ 64 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.fractions,Value.integerVector,Value.rats]; omega) :
    exchangeProperty_aux_Charged m B (.pair p q) x (a+b+1) (.pair y z) := by
  obtain ⟨h,c,i,ic,hc,bc,wy⟩ := h
  obtain ⟨k,d,j,jc,hd,bd,wz⟩ := k
  refine ⟨.pair h k,_,.pair i j,by simp [Cost.pair,Cost.join,ic,jc],?_,
    max_le (max_le bc bd) (max_le wy wz),max_le wy wz⟩
  simp only [Cost.pair,Cost.join,Cost.formPair,add_mul,one_mul]
  have := Nat.pow_le_pow_left small 2
  omega

private lemma branch {flag : Bool} (h : exchangeProperty_aux_Charged m B p x a (.bit flag))
    (k : exchangeProperty_aux_Charged m B (if flag then q else r) x b y) :
    exchangeProperty_aux_Charged m B (.branch p q r) x (a+b) y := by
  obtain ⟨h,c,i,ic,hc,bc,wy⟩ := h
  obtain ⟨k,d,j,jc,hd,bd,wz⟩ := k
  refine ⟨.branch h k,c.join d,?_,by simp [Cost.join,ic,jc],?_,max_le bc bd,wz⟩
  · cases flag
    · exact .branchF i j
    · exact .branchT i j
  simp only [Cost.join,add_mul]
  omega

private lemma loop {n : ℕ} {y : ℕ → Value} {c : Fin n → ℕ}
    (h : exchangeProperty_aux_Charged m B p x a (.idx n))
    (k : exchangeProperty_aux_Charged m B q x b (y 0))
    (l : ∀ i : Fin n, exchangeProperty_aux_Charged m B r
      (.pair x (.pair (.idx i.val) (y i.val))) (c i) (y (i.val+1)))
    (small : n + 1 ≤ 64 * (m+2) := by omega) :
    exchangeProperty_aux_Charged m B (.loop p q r) x (a+b+∑ i, c i) (y n) := by
  obtain ⟨h,d,i,ic,hc,bc,_⟩ := h
  obtain ⟨k,e,j,jc,hd,bd,w₀⟩ := k
  choose f exe no le bits out using fun u ↦ (l u).2
  have last : (y n).width ≤ B := by
    by_cases e : n = 0
    · rwa [e]
    have w := out ⟨n-1,by omega⟩
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using w
  have many : (Cost.many f).bits ≤ B :=
    Finset.sup_le (s := Finset.univ) (f := fun u ↦ (f u).bits) fun u _ ↦ bits u
  refine ⟨.loop h k (fun u ↦ (l u).1),_,.loop i j exe,by simp [Cost.join,Cost.many,ic,jc,no],
    ?_,max_le bc (max_le bd many),last⟩
  have sum := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦
    (Nat.le_add_right _ _).trans (le u)
  rw [← Finset.sum_mul] at sum
  simp only [Cost.join,Cost.many,add_mul]
  have := Nat.pow_le_pow_left small 2
  omega

/-- Tabulating a fraction array starts with two operations to find its length.
Their joint allowance covers the array overhead even on an empty array. -/
private lemma tab {n : ℕ} {v : Fin n → Value} {c : Fin n → ℕ}
    (h : exchangeProperty_aux_Charged m B p x a y)
    (k : exchangeProperty_aux_Charged m B q y b (.idx n))
    (l : ∀ i : Fin n, exchangeProperty_aux_Charged m B r
      (.pair x (.idx i.val)) (c i) (v i))
    (small : n + 1 ≤ 64 * (m+2) := by omega) :
    exchangeProperty_aux_Charged m B (.tab (.comp p q) r) x (a+b+∑ i, c i) (.vec n v) := by
  obtain ⟨h,d,i,ic,hc,bc,_⟩ := h
  obtain ⟨k,e,j,jc,hd,bd,_⟩ := k
  choose f exe no le bits out using fun u ↦ (l u).2
  have many : (Cost.many f).bits ≤ B :=
    Finset.sup_le (s := Finset.univ) (f := fun u ↦ (f u).bits) fun u _ ↦ bits u
  refine ⟨.tab (.comp h k) (fun u ↦ (l u).1),_,.tab (.comp i j) exe,
    by simp [Cost.join,Cost.many,ic,jc,no],?_,max_le (max_le bc bd) many,?_⟩
  · have sum := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦
      (Nat.le_add_right _ _).trans (le u)
    rw [← Finset.sum_mul] at sum
    simp only [Cost.join,Cost.many,add_mul]
    have := Nat.pow_le_pow_left small 2
    omega
  · exact Finset.sup_le (s := Finset.univ) (f := fun u ↦ (v u).width) fun u _ ↦ out u

end exchangeProperty_aux_Charged

private abbrev exchangeProperty_aux_op (p : Prim) : Program := .code (.rational (.prim p))

private theorem exchangeProperty_aux_fst {m B : ℕ} (x y : Value)
    (size : (Value.pair x y).words ≤ 30 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.fractions,Value.integerVector,Value.rats]; omega)
    (width : (Value.pair x y).width ≤ B := by
      simp +zetaDelta only [Value.width,start,ratSize_one]; omega) :
    exchangeProperty_aux_Charged m B (exchangeProperty_aux_op .fst) (.pair x y) 1 x :=
  .prim rfl (by simp only [Value.words] at *; omega)
    (max_le width ((le_max_left _ _).trans width))

private theorem exchangeProperty_aux_snd {m B : ℕ} (x y : Value)
    (size : (Value.pair x y).words ≤ 30 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.fractions,Value.integerVector,Value.rats]; omega)
    (width : (Value.pair x y).width ≤ B := by
      simp +zetaDelta only [Value.width,start,ratSize_one]; omega) :
    exchangeProperty_aux_Charged m B (exchangeProperty_aux_op .snd) (.pair x y) 1 y :=
  .prim rfl (by simp only [Value.words] at *; omega)
    (max_le width ((le_max_right _ _).trans width))

private def exchangeProperty_aux_get : Program :=
  let op := exchangeProperty_aux_op
  let coord (p : Prim) : Program := .comp
    (.pair (.comp (op .fst) (op p)) (op .snd)) (op .get)
  .comp (.pair (coord .fst) (coord .snd)) (op .divQ)

private theorem exchangeProperty_aux_read {n m : ℕ} (hm : n ≤ m + 1)
    (w : IP.Fractions n) (i : Fin n) (B : ℕ) (hw : 2 * (Value.fractions w).width ≤ B) :
    exchangeProperty_aux_Charged m B exchangeProperty_aux_get
      (.pair (.fractions w) (.idx i.val)) 12 (.rat (w.val i)) := by
  let op := exchangeProperty_aux_op
  let coord (p : Prim) : Program := .comp
    (.pair (.comp (op .fst) (op p)) (op .snd)) (op .get)
  change exchangeProperty_aux_Charged m B (.comp (.pair (coord .fst) (coord .snd)) (op .divQ)) _ _ _
  have hw' : (Value.fractions w).width ≤ B := by omega
  have h₁ : (Value.integerVector w.num).width ≤ B := (le_max_left _ _).trans hw'
  have h₂ : (Value.rats fun j ↦ (w.den j : ℚ)).width ≤ B := (le_max_right _ _).trans hw'
  have h₃ : ratSize (w.num i : ℚ) ≤ B :=
    (Value.rats_entry (fun j ↦ (w.num j : ℚ)) i).trans h₁
  have h₄ : ratSize (w.den i : ℚ) ≤ B :=
    (Value.rats_entry (fun j ↦ (w.den j : ℚ)) i).trans h₂
  have h₅ := (exchangeProperty_aux_decodeSize w i).trans hw
  let x := Value.pair (.fractions w) (.idx i.val)
  have num : exchangeProperty_aux_Charged m B (coord .fst) x 5 (.rat ↑(w.num i)) := by
    refine exchangeProperty_aux_Charged.comp (.pair
      (.comp (exchangeProperty_aux_fst _ _) (exchangeProperty_aux_fst _ _))
      (exchangeProperty_aux_snd _ _)) (.prim ?_)
    simp [Prim.eval, Value.integerVector, Value.rats, i.isLt]
  have den : exchangeProperty_aux_Charged m B (coord .snd) x 5 (.rat ↑(w.den i)) := by
    refine exchangeProperty_aux_Charged.comp (.pair
      (.comp (exchangeProperty_aux_fst _ _) (exchangeProperty_aux_snd _ _))
      (exchangeProperty_aux_snd _ _)) (.prim ?_)
    simp [Prim.eval, Value.rats, i.isLt]
  refine exchangeProperty_aux_Charged.comp (.pair num den) (.prim ?_)
  simp [Prim.eval, IP.Fractions.val, (w.pos i).ne']

namespace exchangeProperty_aux_decoded

private abbrev op := exchangeProperty_aux_op

private def decode := Program.tab ((op .fst).comp (op .len)) exchangeProperty_aux_get

private lemma decode_run {n m : ℕ} (hm : n ≤ m + 1) (w : IP.Fractions n)
    (B : ℕ) (hw : 2 * (Value.fractions w).width ≤ B) :
    exchangeProperty_aux_Charged m B decode (.fractions w) (2 + n * 12) (.rats w.val) := by
  have h₁ : (Value.integerVector w.num).width ≤ (Value.fractions w).width := le_max_left _ _
  have h₂ : (Value.rats fun j ↦ (w.den j : ℚ)).width ≤ (Value.fractions w).width := le_max_right _ _
  have step (i : Fin n) := exchangeProperty_aux_read hm w i B hw
  have h := exchangeProperty_aux_Charged.tab (p := op .fst) (q := op .len)
    (c := fun _ ↦ 12) (v := fun i ↦ .rat (w.val i))
    (exchangeProperty_aux_fst (.integerVector w.num) (.rats fun i ↦ (w.den i : ℚ)))
    (.prim rfl) step
  simpa [decode,Value.fractions,Value.rats] using h

private lemma load_run {n m : ℕ} (hm : n ≤ m) (w : IP.Fractions n) (s : IP.Fractions 1)
    (B : ℕ) (hw : 2 * (Value.fractions w).width ≤ B)
    (hs : 2 * (Value.fractions s).width ≤ B) (four : 4 ≤ B) :
    exchangeProperty_aux_Charged m B loadCutoff (start (.pair (.fractions w) (.fractions s)))
      (22 + n * 12) (start (.pair (.rats w.val) (.rats s.val))) := by
  rw [show 22+n*12 = 1 + (1 + ((1+(2+n*12)) + (1+(2+1*12)) + 1)) + 1 by omega]
  exact .pair (exchangeProperty_aux_fst _ _) (.comp (exchangeProperty_aux_snd _ _)
    (.pair (.comp (exchangeProperty_aux_fst _ _) (decode_run (by omega) w B hw))
      (.comp (exchangeProperty_aux_snd _ _) (decode_run (by omega) s B hs))))

/-- Keep the register invariant together with the charged execution, propagating
the test on the input to intermediate values, including discarded outputs. -/
private structure Safe (m B : ℕ) (ok : ℚ → Prop) (p : Program) (x : Value)
    (a : ℕ) (y : Value) : Prop where
  run : exchangeProperty_aux_Charged m B p x a y
  safe : CutoffRegisters (fun q ↦ q = 1 ∨ ok q) x →
    CutoffInvariant ok run.1 ∧ CutoffRegisters (fun q ↦ q = 1 ∨ ok q) y

namespace Safe

variable {m B a b : ℕ} {ok : ℚ → Prop} {p q r : Program} {x y z : Value}

private lemma stored {i : ICode} (h : CutoffRegisters (CutoffResult ok i) y) :
    CutoffRegisters (fun q ↦ q = 1 ∨ ok q) y := by
  induction y with
  | bit | idx => trivial
  | rat q =>
    change CutoffResult ok i q at h
    change q = 1 ∨ ok q
    unfold CutoffResult at h
    split at h <;> first | exact h | exact Or.inr h
  | pair _ _ left right => exact ⟨left h.1, right h.2⟩
  | vec _ _ ih => exact fun j ↦ ih j (h j)

private lemma prim {p : Prim} (h : p.eval x = some y)
    (preserve : CutoffRegisters (fun q ↦ q = 1 ∨ ok q) x →
        CutoffRegisters (CutoffResult ok (.rational (.prim p))) y := by intro; trivial)
    (small : x.words + y.words + 1 ≤ 64 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.rats]; omega)
    (width : max x.width y.width ≤ B := by
      simp +zetaDelta only [Value.width,start,ratSize_one,sub_self,ratSize_zero]; omega) :
    Safe m B ok (op p) x 1 y :=
  ⟨.prim h small width, fun hx ↦ ⟨.code (preserve hx), stored (preserve hx)⟩⟩

private lemma fst (x y : Value)
    (size : (Value.pair x y).words ≤ 30 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.rats]; omega)
    (width : (Value.pair x y).width ≤ B := by
      simp +zetaDelta only [Value.width,start,ratSize_one]; omega) :
    Safe m B ok (op .fst) (.pair x y) 1 x :=
  ⟨exchangeProperty_aux_fst x y size width, fun hx ↦ ⟨.code hx.1,hx.1⟩⟩

private lemma snd (x y : Value)
    (size : (Value.pair x y).words ≤ 30 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.rats]; omega)
    (width : (Value.pair x y).width ≤ B := by
      simp +zetaDelta only [Value.width,start,ratSize_one]; omega) :
    Safe m B ok (op .snd) (.pair x y) 1 y :=
  ⟨exchangeProperty_aux_snd x y size width, fun hx ↦ ⟨.code hx.2,hx.2⟩⟩

private lemma comp (h : Safe m B ok p x a y) (k : Safe m B ok q y b z) :
    Safe m B ok (.comp p q) x (a+b) z := by
  refine ⟨.comp h.run k.run,fun hx ↦ ?_⟩
  obtain ⟨i,hy⟩ := h.safe hx
  obtain ⟨j,hz⟩ := k.safe hy
  exact ⟨.comp i j,hz⟩

private lemma pair (h : Safe m B ok p x a y) (k : Safe m B ok q x b z)
    (small : 1 + y.words + z.words + (Value.pair y z).words ≤ 64 * (m+2) := by
      simp +zetaDelta [Value.words,start,Value.rats]; omega) :
    Safe m B ok (.pair p q) x (a+b+1) (.pair y z) :=
  ⟨.pair h.run k.run small, fun hx ↦
    ⟨.pair (h.safe hx).1 (k.safe hx).1,(h.safe hx).2,(k.safe hx).2⟩⟩

private lemma branch {flag : Bool} (h : Safe m B ok p x a (.bit flag))
    (k : Safe m B ok (if flag then q else r) x b y) :
    Safe m B ok (.branch p q r) x (a+b) y :=
  ⟨.branch h.run k.run,fun hx ↦ ⟨.branch (h.safe hx).1 (k.safe hx).1,(k.safe hx).2⟩⟩

private lemma loop {n : ℕ} {y : ℕ → Value} {c : Fin n → ℕ}
    (h : Safe m B ok p x a (.idx n)) (k : Safe m B ok q x b (y 0))
    (l : ∀ i : Fin n, Safe m B ok r (.pair x (.pair (.idx i.val) (y i.val)))
      (c i) (y (i.val+1))) (small : n + 1 ≤ 64 * (m+2) := by omega) :
    Safe m B ok (.loop p q r) x (a+b+∑ i, c i) (y n) := by
  refine ⟨.loop (y := y) h.run k.run (fun i ↦ (l i).run) small,fun hx ↦ ?_⟩
  have state (i : ℕ) (hi : i ≤ n) : CutoffRegisters (fun q ↦ q = 1 ∨ ok q) (y i) := by
    induction i with
    | zero => exact (k.safe hx).2
    | succ i ih => exact ((l ⟨i,hi⟩).safe ⟨hx,trivial,ih (by omega)⟩).2
  exact ⟨.loop (l := fun i ↦ (l i).run.1) (h.safe hx).1 (k.safe hx).1
    (fun i ↦ ((l i).safe ⟨hx,trivial,state _ i.isLt.le⟩).1),state n le_rfl⟩

end Safe

set_option maxHeartbeats 1000000 in
private theorem scan :
    ∃ r : Program, ∀ {n m : ℕ}, n ≤ m → ∀ (w : Fin n → ℚ) (t : ℚ)
      (B : ℕ) (ok : ℚ → Prop), (Value.rats w).width ≤ B → ratSize t + 1 ≤ B →
      ok (t+t) → Safe m B ok r (.pair (.rats w) (.rat t)) (9 + n * 31)
        (.bit (decide (∃ i, t < w i ∧ w i ≤ t + t))) := by
  let l := op .fst
  let r := op .snd
  let bin (p : Prim) (a b : Program) := Program.comp (.pair a b) (op p)
  let len := l.comp (op .len)
  let init := (bin .eq len len).comp (op .not)
  let get := (Program.pair (l.comp l) (r.comp l)).comp (op .get)
  let cur := l.comp r
  let lo := (bin .leQ get cur).comp (op .not)
  let hi := bin .leQ get (bin .addQ cur cur)
  let body := bin .or (r.comp r) (bin .and lo hi)
  refine ⟨.loop len init body, ?_⟩
  intro n m hm w t B ok hw ht okadd
  have twice := (exchangeProperty_aux_dyadic t).1.trans ht
  let x := Value.pair (.rats w) (.rat t)
  let A (j : ℕ) := ∃ i : Fin n, i.val < j ∧ t < w i ∧ w i ≤ t + t
  let y (j : ℕ) := Value.bit (decide (A j))
  have hl : Safe m B ok len x 2 (.idx n) :=
    .comp (.fst _ _) (.prim rfl)
  have hinit : Safe m B ok init x 7 (y 0) := by
    have h₀ : y 0 = .bit false := by simp [y, A]
    rw [h₀]
    refine Safe.comp (.comp (.pair hl hl) (.prim (p := .eq)
      (y := .bit true) (by simp [Prim.eval]))) (.prim rfl)
  have step (i : Fin n) : Safe m B ok body
      (.pair x (.pair (.idx i.val) (y i.val))) 31 (y (i.val+1)) := by
    let z := Value.pair x (.pair (.idx i.val) (y i.val))
    have wi := (Value.rats_entry w i).trans hw
    have g : Safe m B ok get z 6 (.rat (w i)) :=
      .comp (.pair (.comp (.fst _ _) (.fst _ _))
        (.comp (.snd _ _) (.fst _ _))) (.prim (p := .get)
          (x := .pair (.rats w) (.idx i.val)) (y := .rat (w i))
          (by simp [Prim.eval, Value.rats, i.isLt]) (fun h ↦ h.1 i))
    have c : Safe m B ok cur z 2 (.rat t) :=
      .comp (.fst _ _) (.snd _ _)
    have a : Safe m B ok lo z 11 (.bit (!decide (w i ≤ t))) :=
      .comp (.comp (.pair g c) (.prim (p := .leQ) rfl)) (.prim rfl)
    have b : Safe m B ok hi z 14 (.bit (decide (w i ≤ t+t))) :=
      .comp (.pair g (.comp (.pair c c) (.prim (p := .addQ) rfl (fun _ ↦ okadd)))) (.prim rfl)
    have eq : A (i.val + 1) ↔ A i.val ∨ t < w i ∧ w i ≤ t+t := by
      constructor
      · rintro ⟨j,hj,hj'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|h
        · exact Or.inl ⟨j,h,hj'⟩
        exact Or.inr (Fin.ext h ▸ hj')
      rintro (⟨j,hj,hj'⟩|h)
      · exact ⟨j,by omega,hj'⟩
      exact ⟨i,by omega,h⟩
    have hy : y (i.val+1) = .bit (decide (A i.val) ||
        ((!decide (w i ≤ t)) && decide (w i ≤ t+t))) := by
      unfold y
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [eq]
    rw [hy]
    exact .comp (.pair (.comp (.snd _ _) (.snd _ _))
      (.comp (.pair a b) (.prim (p := .and) rfl))) (.prim rfl)
  have run := Safe.loop (y := y) (c := fun _ ↦ 31) hl hinit step
  have eq : A n ↔ ∃ i, t < w i ∧ w i ≤ t+t := by simp [A]
  simpa [y, eq] using run

set_option maxHeartbeats 1000000 in
private theorem search :
    ∃ r : Program, ∀ {n m : ℕ}, n ≤ m → ∀ (w : Fin n → ℚ) (T : ℚ)
      (B : ℕ), (Value.rats w).width ≤ B → ratSize T + n + 1 ≤ B → 0 < T →
      ∀ ok : ℚ → Prop, (∀ q, (q = T ∨ q = 2 ∨
        ∃ j ≤ m + 1, q = 2 * T / 2 ^ j) → ratSize q ≤ ratSize T + m + 1 → ok q) →
      Safe m B ok r (start (.pair (.rats w) (.rats fun _ : Fin 1 ↦ T)))
        (13 + n * (27 + n * 31)) (.rat ((exchangeProperty_aux_next w)^[n] T)) := by
  obtain ⟨scan,hscan⟩ := scan
  let l := op .fst
  let r := op .snd
  let bin (p : Prim) (a b : Program) := Program.comp (.pair a b) (op p)
  let len := (r.comp l).comp (op .len)
  let idx := l.comp l
  let init := (Program.pair (r.comp r) (bin .sub idx idx)).comp (op .get)
  let cur := r.comp r
  let test := (Program.pair ((l.comp r).comp l) cur).comp scan
  let unit := (l.comp l).comp r
  -- Both branches form (t, 2). Projecting t keeps the same cost without forming zero.
  let args := Program.pair cur (bin .addQ unit unit)
  let yes := args.comp (op .divQ)
  let no := args.comp l
  refine ⟨.loop len init (.branch test yes no), ?_⟩
  intro n m hm w T B hw hs pos ok allow
  have low : 3 ≤ ratSize T := by
    have num : T.num ≠ 0 := by
      intro e
      have h := T.num_div_den
      rw [e, Int.cast_zero, zero_div] at h
      exact pos.ne h
    have hn := Nat.size_pos.mpr (Int.natAbs_pos.mpr num)
    have hd := Nat.size_pos.mpr T.pos
    unfold ratSize
    omega
  have four : 4 ≤ B := by omega
  have scaleSize : (Value.rats fun _ : Fin 1 ↦ T).width ≤ B := by
    exact Finset.sup_le (s := Finset.univ) (f := fun _ : Fin 1 ↦ ratSize T) fun _ _ ↦ by omega
  let x := start (.pair (.rats w) (.rats fun _ : Fin 1 ↦ T))
  let F := exchangeProperty_aux_next w
  let y (j : ℕ) := Value.rat (F^[j] T)
  have dyadic (k : ℕ) : ∃ j ≤ k, F^[k] T = T / 2 ^ j := by
    induction k with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨j, hj, eq⟩ := ih
      rw [Function.iterate_succ_apply', eq]
      unfold F exchangeProperty_aux_next
      split
      · exact ⟨j + 1, Nat.succ_le_succ hj, by rw [pow_succ, ← div_div]⟩
      exact ⟨j, by omega, rfl⟩
  have hl : Safe m B ok len x 3 (.idx n) :=
    .comp (.comp (.snd _ _) (.fst _ _)) (.prim rfl)
  have hi : Safe m B ok idx x 2 (.idx 1) :=
    .comp (.fst _ _) (.fst _ _)
  have hinit : Safe m B ok init x 10 (y 0) :=
    .comp (.pair (.comp (.snd _ _) (.snd _ _)) (.comp (.pair hi hi) (.prim (p := .sub) rfl)))
      (.prim (p := .get) (y := .rat T) rfl (fun h ↦ h.1 0))
  have step (i : Fin n) : Safe m B ok (.branch test yes no)
      (.pair x (.pair (.idx i.val) (y i.val))) (27 + n * 31) (y (i.val+1)) := by
    let t := F^[i.val] T
    have it : ratSize t ≤ ratSize T + i.val :=
      exchangeProperty_aux_iterateSize _ _ _
    have ht : ratSize t + 1 ≤ B := by omega
    have current : ratSize ((exchangeProperty_aux_next w)^[i.val] T) + 1 ≤ B := ht
    have half := (exchangeProperty_aux_dyadic _).2.trans current
    have add : ratSize (1+1) ≤ B :=
      (exchangeProperty_aux_dyadic 1).1.trans (by rwa [ratSize_one])
    obtain ⟨j,hj,eqt⟩ := dyadic i.val
    have goodPlus : ok (t+t) := by
      refine allow _ (Or.inr (.inr ⟨j, by omega, ?_⟩))
        ((exchangeProperty_aux_dyadic t).1.trans (by omega))
      rw [show t = _ from eqt, ← two_mul, mul_div_assoc]
    have goodHalf : ok (t/2) := by
      refine allow _ (Or.inr (.inr ⟨j + 2, by omega, ?_⟩))
        ((exchangeProperty_aux_dyadic t).2.trans (by omega))
      rw [show t = _ from eqt, pow_succ, pow_succ]
      field_simp
    have goodTwo : ok (1+1) := allow _ (by norm_num)
      ((exchangeProperty_aux_dyadic 1).1.trans (by rw [ratSize_one]; omega))
    let z := Value.pair x (.pair (.idx i.val) (y i.val))
    have c : Safe m B ok cur z 2 (.rat t) :=
      .comp (.snd _ _) (.snd _ _)
    have one : Safe m B ok unit z 3 (.rat 1) :=
      .comp (.comp (.fst _ _) (.fst _ _))
        (.snd _ _)
    have pair : Safe m B ok args z 11 (.pair (.rat t) (.rat (1+1))) :=
      .pair c (.comp (.pair one one) (.prim (p := .addQ) rfl (fun _ ↦ goodTwo)))
    have flag : Safe m B ok test z (6 + (9+n*31))
        (.bit (decide (∃ i, t < w i ∧ w i ≤ t+t))) :=
      .comp (.pair (.comp (.comp (.fst _ _) (.snd _ _))
        (.fst _ _)) c) (hscan hm w t B ok hw ht goodPlus)
    rw [show 27 + n*31 = 6 + (9+n*31) + 12 by omega]
    refine Safe.branch flag ?_
    have eq : y (i.val+1) = .rat (exchangeProperty_aux_next w t) :=
      congrArg Value.rat (Function.iterate_succ_apply' F _ _)
    rw [eq]
    by_cases h : ∃ i, t < w i ∧ w i ≤ t+t
    · simp only [exchangeProperty_aux_next, h, ↓reduceIte, decide_true]
      refine Safe.comp pair (.prim (p := .divQ) (y := .rat (t/2)) ?_ (fun _ ↦ goodHalf))
      norm_num [Prim.eval]
    · simp only [exchangeProperty_aux_next, h, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact Safe.comp pair (.fst _ _)
  simpa using (Safe.loop (y := y) (c := fun _ ↦ 27 + n * 31) hl hinit step)

end exchangeProperty_aux_decoded

end

/-- Decode once, then retain only weights, dyadic endpoints and small constants.
The two arrays may have unrelated common factors in their input fractions. -/
private theorem exchangeProperty_aux_precise :
    ∃ (r : Program) (d e : ℕ), ∀ {G : Type} [AddCommGroup G] (C : TraceTable G),
      C.Exchange → OneCutoff C r 100 d e := by
  obtain ⟨r,hr⟩ := exchangeProperty_aux_decoded.search
  have N : Time (id : ℕ → ℕ) id := Small.base
  have cost : Time (id : ℕ → ℕ) (fun m ↦ (100 * (m^2+1)) *
      (2 * ((64 * (m+2))^2 + 2))) :=
    ((Small.const 100).mul ((N.pow 2).add (.const 1))).mul
      ((Small.const 2).mul ((((Small.const 64).mul (N.add (.const 2))).pow 2).add (.const 2)))
  obtain ⟨d,hd⟩ := cost
  refine ⟨r,d,2,?_⟩
  intro G _ C hC ψ hψ T hT m hm w nn weights scale hw hs input decoded ok
  let t := (exchangeProperty_aux_next w)^[C.size] T
  let L := (start input).width
  let B := 2*L + m + 4
  have weightWidth : (Value.fractions weights).width ≤ L :=
    (le_max_left _ _).trans (le_max_right _ _)
  have scaleWidth : (Value.fractions scale).width ≤ L :=
    (le_max_right _ _).trans (le_max_right _ _)
  have scaleEq : scale.val = fun _ ↦ T := by
    funext i
    rw [Subsingleton.elim i 0,hs]
  have load := exchangeProperty_aux_decoded.load_run hm weights scale B
    (by unfold B; omega) (by unfold B; omega) (by unfold B; omega)
  rw [hw,scaleEq] at load
  have decodedWidth : (Value.rats w).width ≤ B := by
    obtain ⟨_,_,_,_,_,_,bound⟩ := load
    exact (le_max_left _ _).trans ((le_max_right _ _).trans bound)
  have scaleBound : RationalTape.ratSize T + C.size + 1 ≤ B := by
    have le := exchangeProperty_aux_decodeSize scale 0
    rw [hs] at le
    unfold B
    omega
  have run := hr hm w T B decodedWidth scaleBound hT ok (fun _ hx h ↦ Or.inr ⟨hx,h⟩)
  have regs : CutoffRegisters (fun q ↦ q = 1 ∨ ok q) decoded := by
    exact ⟨⟨trivial, Or.inl rfl⟩, fun i ↦ Or.inr (.inl ⟨i, rfl⟩),
      fun _ ↦ Or.inr (.inr ⟨Or.inl rfl, Nat.le_succ_of_le (Nat.le_add_right _ _)⟩)⟩
  have count : 22 + C.size * 12 + (13 + C.size * (27 + C.size * 31)) ≤ 100 * (m^2+1) := by
    calc
      _ ≤ 22 + m * 12 + (13 + m * (27 + m * 31)) := by gcongr
      _ ≤ _ := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]
  have strong : StrongRun (loadCutoff.comp r) d 2 m input (fun out ↦ out = .rat t) := by
    obtain ⟨_,c,exec,zero,time,bits,_⟩ := exchangeProperty_aux_Charged.comp load run.run
    have size : B ≤ (m + L + 2)^2 := by unfold B; nlinarith
    refine ⟨c,_,exec,zero,?_,bits.trans size,rfl⟩
    exact (Nat.le_add_right _ _).trans (time.trans
      ((Nat.mul_le_mul_right _ count).trans (hd m 0 trivial)))
  obtain ⟨⟨j,hj,eq⟩,gap⟩ := exchangeProperty_aux_gap w T hT
  have low : T / 2 ^ m ≤ t := by
    rw [show t = _ from eq]
    exact div_le_div_of_nonneg_left hT.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (hj.trans hm))
  have high : t ≤ T := by
    rw [show t = _ from eq]
    exact div_le_self hT.le (one_le_pow₀ (by norm_num))
  obtain ⟨D, he⟩ := exchangeProperty_aux_filter C ψ t
  refine ⟨t, _, _, load.1, ⟨run.run.1,(run.safe regs).1⟩,regs,count,strong,⟨j,hj.trans hm,eq⟩,D,
    exchangeProperty_aux_keep hC ψ hψ nn t gap he, he, ?_, ?_⟩
  · exact fun i hi ↦ (he _ _ _).mpr ⟨⟨i,rfl⟩,hi.trans low⟩
  · exact fun x a u hu ↦ ((he _ _ _).mp hu).2.trans high

/-- Lemma 12.2 (Exchange property). TU realizations imply exchange. Exchange
gives splitting, trace boxes and root inequalities. It survives box restriction,
translation of traces, affine changes to costs or labels, and restriction to a subgroup
containing all labels. Paper II's `Ports.Table` requires a nonempty table, so `asTable` converts
a `TraceTable` only when it has an entry. An empty table has exchange because there are no
pairs of entries.

For nonnegative weights C + ψ and at most m entries, part (iv) finds a threshold
t = T / 2^j with 0 ≤ j ≤ m. The entries of weight at most t retain exchange, include
every entry of weight at most T / 2^m and exclude every entry of weight above T.
Decoding and search together take O(m² + 1) operations with polynomial word and
register bounds. Besides T, weights and 2, the search forms only endpoints 2T / 2^j
for 0 ≤ j ≤ m + 1, of encoding length at most that of T plus m + 1. -/
theorem exchangeProperty :
    ∃ (program : Program) (K d e : ℕ), ∀ {G : Type} [AddCommGroup G] [Fintype G] (C : TraceTable G),
      (∀ h : 0 < C.size, GroupConstrainedIP.TURealizable (asTable C h) → C.Exchange) ∧
      (C.Exchange →
        (∀ h : 0 < C.size, (asTable C h).Splitting) ∧
        (∃ l u, (↑C.domain : Set Triple) = traceBox l u) ∧
        -- Only the two endpoint values need to be finite.
        RootInequalities C.cheapest ↑C.domain false ∧
        (∀ D : TraceTable G, TableChange C D.Offers → D.Exchange) ∧
        (∀ H : AddSubgroup G, (∀ i, (C.entry i).h ∈ H) → ∀ D : TraceTable H,
          (∀ ξ a c, D.Offers ξ a c ↔ C.Offers ξ a.val c) → D.Exchange) ∧
        OneCutoff C program K d e) := by
  obtain ⟨program, d, e, run⟩ := exchangeProperty_aux_precise
  refine ⟨program,100,d,e,?_⟩
  intro G _ _ C
  refine ⟨fun h ↦ exchangeProperty_aux_realized h, fun hC ↦
    ⟨exchangeProperty_aux_split hC, exchangeProperty_aux_box hC,
      exchangeProperty_aux_root hC, exchangeProperty_aux_change hC,
      exchangeProperty_aux_subgroup hC, run C hC⟩⟩

end GroupOptimization.DeltaModularIP
end
