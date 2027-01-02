import GroupOptimization.DeltaModularIP.Shared.Clique.DoubledCycle
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

/-! # Sections on unchanged labels and sums over mark groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}

theorem Section.le {U S : Space I} (h : Section U S) : S ≤ U := by
  obtain ⟨_,rfl⟩ := h
  exact inf_le_left

theorem Section.trans {U S R : Space I} (h : Section U S) (j : Section S R) :
    Section U R := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨B,rfl⟩ := j
  refine ⟨A ∪ B,?_⟩
  ext w
  simp only [mem_center_iff,Set.forall_mem_union,and_assoc]

theorem Section.pin {U S : Space I} (h : Section U S) (A : Set I) :
    Section U (center S A) := h.trans ⟨A,rfl⟩

theorem Section.of_support {U S : Space I} (h : Section U S) {w : Bits I} (hw : w ∈ U)
    (sub : support w ⊆ live S) : w ∈ S := by
  obtain ⟨A,rfl⟩ := h
  refine mem_center_iff.mpr ⟨hw,fun i hi ↦ by_contra fun ne ↦ ?_⟩
  obtain ⟨y,hy,ny⟩ := sub (show i ∈ support w from ne)
  exact ny ((mem_center_iff.mp hy).2 _ hi)

theorem mem_restricted {D : Set M} :
    x ∈ restricted L D ↔ x ∈ L ∧ support (marks E M x) ⊆ D := by
  rw [restricted,mem_center_iff]
  refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ by_contra fun n ↦ hj (h _ ⟨j,n,rfl⟩),?_⟩
  rintro sub _ ⟨j,n,rfl⟩
  exact by_contra fun ne ↦ n (@sub j ne)

theorem Reps.inj (h : Reps L g f) : Injective f := h.2.injective

variable [Fintype M]

theorem collapse_apply (g : M → I) (z : Bits M) (i : I) :
    collapse g z i = ∑ a ∈ (fiber g i).toFinset, z a := rfl

theorem collapse_single (g : M → I) (a : M) (t : ZMod 2) :
    collapse g (Pi.single a t) = Pi.single (g a) t := by
  ext i
  rw [collapse_apply]
  by_cases h : g a = i
  · subst i
    rw [Finset.sum_eq_single_of_mem a (Set.mem_toFinset.mpr rfl)]
    · simp
    exact fun b _ ne ↦ Pi.single_eq_of_ne ne _
  rw [Pi.single_eq_of_ne (Ne.symm h)]
  exact sum_eq_zero fun b hb ↦ Pi.single_eq_of_ne (fun eq : b = a ↦
    h (eq ▸ (show g b = i from Set.mem_toFinset.mp hb))) _

theorem collapse_pair (g : M → I) (a b : M) :
    collapse g (pair a b) = pair (g a) (g b) := by
  rw [pair,map_add,collapse_single,collapse_single,pair]

theorem collapse_wt (g : M → I) (z : Bits M) : wt (collapse g z) ≤ wt z := by
  have sub : support (collapse g z) ⊆ g '' support z := by
    intro i hi
    by_contra hn
    apply hi
    rw [collapse_apply]
    refine sum_eq_zero fun a ha ↦ ?_
    exact by_contra fun ne ↦ hn ⟨a,ne,Set.mem_toFinset.mp ha⟩
  exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le

variable [Fintype I]

theorem Grouped.le (grp : Grouped T L s r g C) : L ≤ T := grp.sectioned.le

theorem Grouped.mark (grp : Grouped T L s r g C) (hx : x ∈ L) :
    support (marks E M x) ⊆ active L := ((grp.range _).mp ⟨x,hx,rfl⟩).1

theorem Grouped.code (grp : Grouped T L s r g C) (hx : x ∈ L) : codeMap E g x ∈ C :=
  ((grp.range _).mp ⟨x,hx,rfl⟩).2

theorem Grouped.lift (grp : Grouped T L s r g C) (sub : support z ⊆ active L) (hz : collapse g z ∈ C) :
    ∃ x ∈ L, marks E M x = z := (grp.range z).mpr ⟨sub,hz⟩

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # One extra binary direction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {I : Type} {U : Space I} {x y : Bits I} {i a b : I}

theorem mem_bump : x ∈ bump U y ↔ x ∈ U ∨ ∃ u ∈ U, x = y + u := by
  constructor
  · intro h
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl|rfl
    · exact .inl (by simpa)
    exact .inr ⟨u,hu,by rw [one_smul,add_comm]⟩
  rintro (h|⟨u,hu,rfl⟩)
  · exact (show U ≤ bump U y from le_sup_left) h
  exact Submodule.mem_sup.mpr ⟨u,hu,y,Submodule.mem_span_singleton_self _,add_comm ..⟩

theorem mem_pair : i ∈ support (pair a b) ↔ (i = a ∧ a ≠ b) ∨ (i = b ∧ a ≠ b) := by
  by_cases ab : a = b
  · subst b
    simp [mem_support,pair,show ∀ t : ZMod 2, t + t = 0 by decide]
  by_cases ia : i = a
  · subst i
    simp [mem_support,pair,ab]
  by_cases ib : i = b
  · subst i
    simp [mem_support,pair,ab,Ne.symm ab]
  simp [mem_support,pair,ia,ib]

theorem bump_mem (U : Space I) (y : Bits I) : y ∈ bump U y :=
  mem_bump.mpr (.inr ⟨0,U.zero_mem,(add_zero _).symm⟩)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Restriction to one representative in each group

The collapse map reads the representative bit on every group and
identifies the restricted relation with the entire code.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M}

namespace Representatives

omit [Fintype I] in
theorem at_rep (rep : Reps L g f) {z : Bits M} (hz : support z ⊆ Set.range f) (i : I) :
    collapse g z i = z (f i) := by
  rw [collapse_apply]
  refine sum_eq_single_of_mem (f i) (Set.mem_toFinset.mpr (rep.2 i)) ?_
  intro b hb ne
  by_contra n
  obtain ⟨k,rfl⟩ := hz n
  have eq : g (f k) = i := Set.mem_toFinset.mp hb
  exact ne (congrArg f ((rep.2 k).symm.trans eq))

theorem onto (grp : Grouped T L s r g C) (rep : Reps L g f) :
    (restricted L (Set.range f)).map (codeMap E g) = C := by
  ext c
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact grp.code (mem_restricted.mp hx).1
  intro hc
  let z : Bits M := fun a ↦ if a ∈ Set.range f then c (g a) else 0
  have sub : support z ⊆ Set.range f := by
    intro a ha
    exact by_contra fun h ↦ ha (ite_eq_right h)
  have eq : collapse g z = c := by
    funext i
    rw [at_rep rep sub i]
    simp [z,rep.2 i]
  have act : support z ⊆ active L := by
    intro a ha
    obtain ⟨i,rfl⟩ := sub ha
    exact rep.1 i
  obtain ⟨x,hx,xz⟩ := grp.lift act (eq ▸ hc)
  exact ⟨x,mem_restricted.mpr ⟨hx,by rwa [xz]⟩,(congrArg (collapse g) xz).trans eq⟩

theorem unique (grp : Grouped T L s r g C) (rep : Reps L g f) :
    Injective ((codeMap E g).domRestrict (restricted L (Set.range f))) := by
  intro x y eq
  obtain ⟨hx,sx⟩ := mem_restricted.mp x.property
  obtain ⟨hy,sy⟩ := mem_restricted.mp y.property
  apply Subtype.ext
  refine grp.inj hx hy ?_
  funext a
  by_cases ha : a ∈ Set.range f
  · obtain ⟨i,rfl⟩ := ha
    rw [← at_rep rep sx i,← at_rep rep sy i]
    exact congrFun eq i
  exact (not_not.mp (mt (@sx a) ha)).trans (not_not.mp (mt (@sy a) ha)).symm

end Representatives

theorem representatives :
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I] (T L : Rel E M)
      (s r : ℕ) (g : M → I) (C : Space I), Grouped T L s r g C →
      ∀ f : I → M, Reps L g f →
        let H := restricted L (Set.range f)
        Section T H ∧ Clean H ∧ finrank (ZMod 2) H = s ∧ active H = Set.range f ∧
        (∀ x ∈ H, ∀ i, x (.inr (f i)) = codeMap E g x i) ∧ H.map (codeMap E g) = C := by
  intro E M I _ _ _ T L s r g C grp f rep
  let H := restricted L (Set.range f)
  have read : ∀ x ∈ H, ∀ i, x (.inr (f i)) = codeMap E g x i :=
    fun _ hx i ↦ (Representatives.at_rep rep (mem_restricted.mp hx).2 i).symm
  have image := Representatives.onto grp rep
  have inj := Representatives.unique grp rep
  refine ⟨grp.sectioned.pin _,?_,?_,?_,read,image⟩
  · intro x hx nx
    have nz : codeMap E g x ≠ 0 := by
      intro h
      exact nx (congrArg Subtype.val (inj (a₁ := ⟨x,hx⟩) (a₂ := 0)
        (h.trans (map_zero (codeMap E g)).symm)))
    exact (grp.weight _ (grp.code (mem_restricted.mp hx).1) nz).trans (collapse_wt g _)
  · have rank := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_domRestrict,image,grp.rank,eq_comm] at rank
  · apply Set.Subset.antisymm
    · rintro a ⟨x,hx,ha⟩
      exact (mem_restricted.mp hx).2 ha
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc,ne⟩ := grp.full i
    rw [← image] at hc
    obtain ⟨x,hx,rfl⟩ := hc
    exact ⟨x,hx,(read x hx i).trans_ne ne⟩

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Representative sections detect every live coordinate

Choose a word witnessing activity with a minimal set of marks outside a
fixed system of representatives. A remaining such mark can be made a
representative instead. If that section misses the coordinate in question,
a word from it cancels this mark without introducing other stray marks.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem coverSupport :
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I] (T L : Rel E M)
      (s r : ℕ) (g : M → I) (C : Space I), Grouped T L s r g C →
      ∀ j ∈ live L, ∃ f : I → M, Reps L g f ∧ j ∈ live (restricted L (Set.range f)) := by
  intro E M I _ _ _ T L s r g C grouped j livej
  choose f act inv using grouped.cover
  let D (x : Bits (E ⊕ M)) := support (marks E M x) \ Set.range f
  obtain ⟨x,⟨hx,nz⟩,least⟩ := Set.exists_min_image {x | x ∈ L ∧ x j ≠ 0}
    (fun x ↦ (D x).ncard) (Set.toFinite _) livej
  by_cases sub : support (marks E M x) ⊆ Set.range f
  · exact ⟨f,⟨act,inv⟩,x,mem_restricted.mpr ⟨hx,sub⟩,nz⟩
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp sub
  let t : I → M := update f (g a) a
  have rep : Reps L g t := by
    constructor
    · intro i
      by_cases hi : i = g a
      · rw [hi,show t (g a) = a from update_self ..]
        exact ⟨x,hx,ha⟩
      rw [show t i = f i from update_of_ne hi ..]
      exact act i
    intro i
    by_cases hi : i = g a
    · simp [t,hi]
    rw [show t i = f i from update_of_ne hi ..]
    exact inv i
  refine ⟨t,rep,?_⟩
  have hit : a ∈ active (restricted L (Set.range t)) := by
    rw [(representatives T L s r g C grouped t rep).2.2.2.1]
    exact ⟨g a,update_self ..⟩
  obtain ⟨y,hy,ya⟩ := hit
  refine ⟨y,hy,?_⟩
  intro dead
  obtain ⟨mem,only⟩ := mem_restricted.mp hy
  let k := x (.inr a) / y (.inr a)
  let w := x - k • y
  have zero : w (.inr a) = 0 := by simp [w,k,div_mul_cancel₀ _ ya]
  have small : D w ⊂ D x := by
    constructor
    · rintro b ⟨hb,notin⟩
      refine ⟨?_,notin⟩
      have ne : b ≠ a := by rintro rfl; exact hb zero
      have yb : y (.inr b) = 0 := by
        by_contra hn
        obtain ⟨i,eq⟩ := only hn
        by_cases hi : i = g a
        · exact ne (eq.symm.trans (hi ▸ update_self ..))
        exact notin ⟨i,(update_of_ne hi a f).symm.trans eq⟩
      change x (.inr b) ≠ 0
      change w (.inr b) ≠ 0 at hb
      simpa [w,yb] using hb
    · exact fun h ↦ (h ⟨ha,out⟩).1 zero
  have lower := least w ⟨L.sub_mem hx (L.smul_mem k mem),by simpa [w,dead] using nz⟩
  exact (Set.ncard_lt_ncard small).not_ge lower

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Short lifts with a specified nonzero entry -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}
    {y : Bits (E ⊕ M)} {a b : M}

theorem support_pair (ne : a ≠ b) : support (pair a b) = {a,b} := by
  ext i
  rw [mem_pair,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem bits_equal {u v : Bits M} (h : support u = support v) : u = v := by
  funext i
  have e : u i ≠ 0 ↔ v i ≠ 0 := Set.ext_iff.mp h i
  exact (by decide : ∀ s t : ZMod 2, (s ≠ 0 ↔ t ≠ 0) → s = t) _ _ e

theorem OneMore.shift (h : OneMore T L y) (le : L ≤ T) (hx : x ∈ L) :
    OneMore T L (y+x) := by
  have eq : bump L (y+x) = bump L y := by
    ext w
    rw [mem_bump,mem_bump]
    apply or_congr_right
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,L.add_mem hx hu,add_assoc ..⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨_,L.sub_mem hu hx,by abel⟩
  exact ⟨T.add_mem h.1 (le hx),fun hy ↦ h.2.1 ((L.add_mem_iff_left hx).mp hy),eq ▸ h.2.2⟩

theorem light_pair [Fintype M] (even : ∑ i, z i = 0)
    (small : wt z ≤ 2) (nz : z b ≠ 0) : ∃ a, a ≠ b ∧ z = pair a b := by
  have pos : 0 < (support z).ncard := by
    have h := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr (show b ∈ support z from nz))
    rw [Set.ncard_singleton] at h
    exact h
  have two : (support z).ncard = 2 := by
    unfold wt at small
    by_contra bad
    have h : (support z).ncard = 1 := by omega
    rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq,h,Nat.cast_one] at even
    exact one_ne_zero even
  obtain ⟨i,j,ne,eq⟩ := Set.ncard_eq_two.mp two
  have hit : b = i ∨ b = j := by
    simpa only [eq,Set.mem_insert_iff,Set.mem_singleton_iff] using (show b ∈ support z from nz)
  rcases hit with rfl|rfl
  · exact ⟨j,ne.symm,bits_equal (by rw [eq,support_pair ne.symm,Set.pair_comm])⟩
  exact ⟨i,ne,bits_equal (eq.trans (support_pair ne).symm)⟩

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Elementary words off a section add exactly one direction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}

theorem live_support {U : Space I} {u : Bits I} (hu : u ∈ U) :
    support u ⊆ live U := fun _ hn ↦ ⟨u,hu,hn⟩

theorem in_section (sec : Section T L) (hx : x ∈ T) :
    x ∈ L ↔ (live L)ᶜ.indicator x = 0 := by
  constructor
  · intro hl
    funext j
    by_cases hj : j ∈ live L
    · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj) _
    rw [Set.indicator_of_mem (Set.mem_compl hj)]
    exact by_contra fun nz ↦ hj ⟨x,hl,nz⟩
  intro h
  refine sec.of_support hx fun j hj ↦ by_contra fun n ↦ hj ?_
  exact (Set.indicator_of_mem (Set.mem_compl n) x).symm.trans (congrFun h j)

theorem exterior_step {y : Bits (E ⊕ M)} (sec : Section T L) (hy : y ∈ T)
    (el : Pair.Elementary (keep T (live L)ᶜ) ((live L)ᶜ.indicator y)) :
    OneMore T L y := by
  refine ⟨hy,fun h ↦ el.2.1 ((in_section sec hy).mp h), (live L ∪ support y)ᶜ,?_⟩
  ext z
  rw [mem_bump,mem_center_iff]
  constructor
  · rintro (hl|⟨u,hu,rfl⟩)
    · exact ⟨sec.le hl,fun j hj ↦ by_contra fun n ↦ hj (.inl ⟨z,hl,n⟩)⟩
    refine ⟨T.add_mem hy (sec.le hu),fun j hj ↦ ?_⟩
    have n : u j = 0 := by_contra fun h ↦ hj (.inl ⟨u,hu,h⟩)
    have m : y j = 0 := by_contra fun h ↦ hj (.inr h)
    rw [Pi.add_apply,n,m,add_zero]
  rintro ⟨hz,hz0⟩
  by_cases zero : (live L)ᶜ.indicator z = 0
  · exact .inl ((in_section sec hz).mpr zero)
  have sub : support ((live L)ᶜ.indicator z) ⊆ support ((live L)ᶜ.indicator y) := by
    intro j hj
    by_cases h : j ∈ (live L)ᶜ
    · simp only [mem_support,Set.indicator_of_mem h] at hj ⊢
      exact fun n ↦ hj (hz0 j (fun h' ↦ h'.elim h (fun he ↦ he n)))
    exact False.elim (hj (Set.indicator_of_notMem h _))
  have eq := bits_equal (Set.Subset.antisymm sub
    (el.2.2 _ (mem_keep_iff.mpr ⟨z,hz,rfl⟩) zero sub))
  refine .inr ⟨z-y,(in_section sec (T.sub_mem hz hy)).mpr ?_,by abel⟩
  funext i
  by_cases hi : i ∈ (live L)ᶜ
  · have e := congrFun eq i
    simp only [Set.indicator_of_mem hi] at e
    rw [Set.indicator_of_mem hi,Pi.sub_apply,e,sub_self,Pi.zero_apply]
  exact Set.indicator_of_notMem hi _

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Physical coordinates and sums of marked coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}

theorem double_zero (t : ZMod 2) : t + t = 0 := (by decide : ∀ t : ZMod 2, t+t = 0) t

theorem nz_one {t : ZMod 2} (h : t ≠ 0) : t = 1 :=
  (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) t h

theorem sum_zero {u v : ZMod 2} : u + v = 0 ↔ u = v := by
  exact (by decide : ∀ u v : ZMod 2, u + v = 0 ↔ u = v) u v

theorem self_pair (a : M) : pair a a = 0 := funext fun _ ↦ double_zero _

variable [Fintype M]

theorem parity_empty (z : Bits M) : parity ∅ z = 0 := by
  simp [parity]

theorem parity_single (F : Set M) (a : M) (t : ZMod 2) :
    parity F (Pi.single a t) = if a ∈ F then t else 0 := by
  change ∑ b ∈ F.toFinset, Pi.single a t b = _
  by_cases h : a ∈ F
  · rw [ite_eq_left h,sum_eq_single_of_mem a (Set.mem_toFinset.mpr h),Pi.single_eq_same]
    exact fun _ _ ne ↦ Pi.single_eq_of_ne ne _
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun b hb ↦ Pi.single_eq_of_ne (fun eq : b = a ↦
    h (eq ▸ (show b ∈ F from Set.mem_toFinset.mp hb))) _

theorem parity_pair (F : Set M) (a b : M) :
    parity F (pair a b) = (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) := by
  rw [pair,map_add,parity_single,parity_single]

theorem parity_pair_zero : parity F (pair a b) = 0 ↔ (a ∈ F ↔ b ∈ F) := by
  rw [parity_pair,sum_zero]
  by_cases ha : a ∈ F <;> by_cases hb : b ∈ F <;> simp [ha,hb]

theorem residual_apply (d : E) (F : Set M) (x : Bits (E ⊕ M)) :
    residual d F x = x (.inl d) + parity F (marks E M x) := rfl

theorem reads_iff : Reads L d F ↔ ∀ x ∈ L, residual d F x = 0 := by
  simp only [Reads,residual_apply,sum_zero]

variable [Fintype I]

theorem Grouped.swap (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (same : g a = g b) : ∃ x, Swaps L a b x := by
  have code : collapse g (pair a b) ∈ C := by
    rw [collapse_pair,same,self_pair]
    exact C.zero_mem
  obtain ⟨x,hx,eq⟩ := grp.lift (by rw [all]; exact Set.subset_univ _) code
  exact ⟨x,hx,eq⟩

theorem Grouped.detects (grp : Grouped T L s r g C) (swap : Swaps L a b x) :
    Detects L d a b ↔ x (.inl d) ≠ 0 := by
  refine ⟨?_,fun n ↦ ⟨x,swap,n⟩⟩
  rintro ⟨y,sy,h⟩
  have eq := grp.inj sy.1 swap.1 (sy.2.trans swap.2.symm)
  rwa [← eq]

theorem Grouped.not_self (grp : Grouped T L s r g C) (a : M) (d : E) :
    ¬ Detects L d a a := by
  rw [grp.detects (show Swaps L a a 0 from ⟨L.zero_mem,by rw [map_zero,self_pair]⟩)]
  simp

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Subset parity as a function of its truth table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {M : Type} [Fintype M] {F G : Set M}

theorem add_parity {H : Set M}
    (h : ∀ a : M, a ∈ H ↔ ¬(a ∈ F ↔ a ∈ G)) (z : Bits M) :
    parity H z = parity F z + parity G z := by
  have dec : z = ∑ a, Pi.single a (z a) := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i,Pi.single_eq_same]
    · exact fun a _ ne ↦ Pi.single_eq_of_ne ne.symm _
    simp
  rw [dec,map_sum,map_sum,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [parity_single,parity_single,parity_single]
  by_cases ha : a ∈ F <;> by_cases hb : a ∈ G <;> simp [h,ha,hb,double_zero]

theorem parity_diff (h : F ⊆ G) (z : Bits M) :
    parity (G \ F) z = parity G z + parity F z := by
  refine add_parity (fun a ↦ ?_) z
  rw [Set.mem_sdiff]
  specialize @h a
  tauto

theorem parity_delta (F G : Set M) (z : Bits M) :
    parity (symmDiff F G) z = parity F z + parity G z := by
  refine add_parity (fun a ↦ ?_) z
  change (a ∈ F ∧ a ∉ G ∨ a ∈ G ∧ a ∉ F) ↔ _
  tauto

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Pinning a coordinate that detects every retained swap

A short word would be a swap in a single group and be detected. If
one detected swap is available, it can be used to impose the pin
without losing any codewords.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Single

open Finset Module Block Function Wing
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {D : Set M}

theorem clean (grp : Grouped T L s r g C) (even : EvenMarks T)
    (test : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → g a = g b → Detects L d a b) :
    Clean (center (restricted L D) {Sum.inl d}) := by
  intro x hx nx
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  obtain ⟨old,sub⟩ := mem_restricted.mp mem
  by_contra! lt
  have zero : collapse g (marks E M x) = 0 := by
    by_contra nz
    exact lt.not_ge ((grp.weight _ (grp.code old) nz).trans (collapse_wt g _))
  have nz : marks E M x ≠ 0 := fun h ↦
    nx (grp.inj old L.zero_mem (h.trans (map_zero _).symm))
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
  have small : wt (marks E M x) ≤ 2 := by
    unfold wt at lt ⊢
    rw [← Nat.card_coe_set_eq] at lt ⊢
    exact Pair.support_le_two (even _ (grp.le old)) (by omega)
  obtain ⟨a,ne,eq⟩ := light_pair (z := marks E M x) (even _ (grp.le old)) small hb
  have same : g a = g b := by
    rw [eq,collapse_pair] at zero
    by_contra h
    have hit : g a ∈ support (pair (g a) (g b)) := mem_pair.mpr (.inl ⟨rfl,h⟩)
    exact hit (congrFun zero _)
  have ha : a ∈ support (marks E M x) := by rw [eq,mem_pair]; exact .inl ⟨rfl,ne⟩
  obtain ⟨y,⟨hy,marks_eq⟩,ny⟩ := test a (sub ha) b (sub hb) ne same
  have xy := grp.inj old hy (eq.trans marks_eq.symm)
  exact ny (xy ▸ pin _ rfl)

theorem onto (grp : Grouped T L s r g C) {f : I → M} (rep : Reps L g f)
    (sub : Set.range f ⊆ D) {x : Bits (E ⊕ M)} (hx : x ∈ restricted L D)
    (nx : x (.inl d) = 1) (zero : codeMap E g x = 0) :
    C ≤ (center (restricted L D) {Sum.inl d}).map (codeMap E g) := by
  intro c hc
  rw [← Representatives.onto grp rep] at hc
  obtain ⟨y,hy,rfl⟩ := hc
  obtain ⟨mem,sy⟩ := mem_restricted.mp hy
  have hy' : y ∈ restricted L D := mem_restricted.mpr ⟨mem,sy.trans sub⟩
  refine ⟨y - y (.inl d) • x,mem_center_iff.mpr ⟨(restricted L D).sub_mem hy'
    ((restricted L D).smul_mem _ hx),?_⟩,by simp [zero]⟩
  rintro i (rfl : i = Sum.inl d)
  simp [nx]

omit [Fintype I] in
theorem strict {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [Module.Finite (ZMod 2) U]
    (H : Submodule (ZMod 2) U) (code : U →ₗ[ZMod 2] Bits I)
    (le : C ≤ H.map code) {z : U} (hz : z ∈ H) (nz : z ≠ 0)
    (zero : code z = 0) : finrank (ZMod 2) C < finrank (ZMod 2) H := by
  let F := code.domRestrict H
  let w : H := ⟨z,hz⟩
  have hw : w ∈ LinearMap.ker F := LinearMap.mem_ker.mpr zero
  have nw : w ≠ 0 := fun h ↦ nz (congrArg Subtype.val h)
  have : Nontrivial (LinearMap.ker F) :=
    ⟨⟨⟨w,hw⟩,0,fun h ↦ nw (congrArg Subtype.val h)⟩⟩
  have pos : 0 < finrank (ZMod 2) (LinearMap.ker F) := Module.finrank_pos
  have lt := (Nat.lt_add_of_pos_right pos).trans_eq F.finrank_range_add_finrank_ker
  rw [show F = code.domRestrict H from rfl,LinearMap.range_domRestrict] at lt
  exact (Submodule.finrank_mono le).trans_lt lt

end GroupOptimization.DeltaModularIP.Shared.Relations.Single

/-! # Retaining just the detected pairs and one mark per other group -/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Single

open Function
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {a b u v : M}

theorem both (det : Detects L d a b) {i j : M} (hi : i ∈ ({a,b} : Set M))
    (hj : j ∈ ({a,b} : Set M)) (ne : i ≠ j) : Detects L d i j := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst i <;> subst j
  · exact (ne rfl).elim
  · exact det
  · obtain ⟨x,⟨hx,eq⟩,nz⟩ := det
    exact ⟨x,⟨hx,eq.trans (add_comm ..)⟩,nz⟩
  exact (ne rfl).elim

variable [Fintype M] [Fintype I]

theorem select (grp : Grouped T L s r g C) (ab : g a = g b) (uv : g u = g v)
    (different : g a ≠ g u) (da : Detects L d a b) (du : Detects L d u v)
    (ha : a ∈ active L) (hu : u ∈ active L) :
    ∃ (D : Set M) (f : I → M), Reps L g f ∧ Set.range f ⊆ D ∧
      ({a,b} : Set M) ⊆ D ∧ ({u,v} : Set M) ⊆ D ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → g i = g j → Detects L d i j := by
  choose h act inv using grp.cover
  let F : I → Set M := fun i ↦
    if i = g a then {a,b} else if i = g u then {u,v} else {h i}
  let D := {m : M | m ∈ F (g m)}
  have wa : F (g a) = {a,b} := by simp [F]
  have wu : F (g u) = {u,v} := by simp [F,different.symm]
  have aw : ({a,b} : Set M) ⊆ D := by
    intro m hm
    change m ∈ F (g m)
    have eq : g m = g a := by rcases hm with rfl | (rfl : m = b); exact rfl; exact ab.symm
    rwa [eq,wa]
  have uw : ({u,v} : Set M) ⊆ D := by
    intro m hm
    change m ∈ F (g m)
    have eq : g m = g u := by rcases hm with rfl | (rfl : m = v); exact rfl; exact uv.symm
    rwa [eq,wu]
  have exists_rep (i : I) : ∃ m ∈ active L, g m = i ∧ m ∈ D := by
    by_cases ia : i = g a
    · exact ⟨a,ha,ia.symm,aw (.inl rfl)⟩
    by_cases iu : i = g u
    · exact ⟨u,hu,iu.symm,uw (.inl rfl)⟩
    exact ⟨h i,act i,inv i,by change h i ∈ F (g (h i)); simp [F,inv i,ia,iu]⟩
  choose f live right mem using exists_rep
  refine ⟨D,f,⟨live,right⟩,?_,aw,uw,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact mem i
  intro i hi j hj ne eq
  change i ∈ F (g i) at hi
  change j ∈ F (g j) at hj
  rw [eq] at hi
  by_cases ja : g j = g a
  · rw [ja,wa] at hi hj
    exact both da hi hj ne
  by_cases ju : g j = g u
  · rw [ju,wu] at hi hj
    exact both du hi hj ne
  simp [F,ja,ju] at hi hj
  exact (ne (hi.trans hj.symm)).elim

end GroupOptimization.DeltaModularIP.Shared.Relations.Single

/-! # A physical evaluation detects swaps in at most one group

If two groups are detected, pinning the evaluation leaves a clean
section surjecting onto the code. The sum of the two swaps belongs to
its kernel, contradicting maximality of the clean dimension.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Module Function Wing Block
open scoped Classical

namespace Single

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {a b : M}

theorem prepare (grp : Grouped T L s r g C) (ab : g a = g b) (det : Detects L d a b) :
    ∃ x ∈ L, x (.inl d) = 1 ∧ codeMap E g x = 0 ∧
      support (marks E M x) = {a,b} := by
  obtain ⟨x,⟨hx,eq⟩,nz⟩ := det
  have twice (z : Bits M) : z + z = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
  have ne : a ≠ b := by
    rintro rfl
    rw [pair,twice] at eq
    have zero : x = 0 := grp.inj hx L.zero_mem (eq.trans (map_zero _).symm)
    exact nz (congrFun zero _)
  refine ⟨x,hx,(by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz,?_,eq ▸ support_pair ne⟩
  change collapse g (marks E M x) = 0
  rw [eq,collapse_pair,ab,pair]
  exact funext fun _ ↦ CharTwo.add_self_eq_zero _

end Single

theorem oneGroup :
    open Finset Matrix Binary in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E)
      (a b u v : M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
      g a = g b → g u = g v → Detects L d a b → Detects L d u v → g a = g u := by
  intro E M I _ _ _ T L s r g C d a b u v even mx grp ab uv da du
  by_contra ne
  obtain ⟨x,hx,xd,cx,sx⟩ := Single.prepare grp ab da
  obtain ⟨y,hy,yd,cy,sy⟩ := Single.prepare grp uv du
  have xa : a ∈ support (marks E M x) := sx.symm ▸ Set.mem_insert ..
  have yu : u ∈ support (marks E M y) := sy.symm ▸ Set.mem_insert ..
  obtain ⟨D,f,rep,sub,left,right,test⟩ :=
    Single.select grp ab uv ne da du (grp.mark hx xa) (grp.mark hy yu)
  have rx : x ∈ restricted L D := mem_restricted.mpr ⟨hx,sx.symm ▸ left⟩
  have ry : y ∈ restricted L D := mem_restricted.mpr ⟨hy,sy.symm ▸ right⟩
  let H := center (restricted L D) {Sum.inl d}
  have sec : Section T H := (grp.sectioned.pin _).pin _
  have upper := (mx.2 H sec (Single.clean grp even test)).1
  have mem : x - y ∈ H := by
    refine mem_center_iff.mpr ⟨(restricted L D).sub_mem rx ry,?_⟩
    rintro i (rfl : i = Sum.inl d)
    simp [xd,yd]
  have nz : x - y ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,sy,Set.mem_insert_iff,Set.mem_singleton_iff] at xa
    exact ne (xa.elim (fun e ↦ congrArg g e) (fun e ↦ (congrArg g e).trans uv.symm))
  have onto := Single.onto grp rep sub rx xd cx
  have lower := Single.strict H (codeMap E g) onto mem nz (by rw [map_sub,cx,cy,sub_zero])
  exact lower.not_ge (upper.trans_eq grp.rank.symm)

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Clearing nonrepresentatives in a grouped section

Move the parity of each old group to its representative. The correction
has zero collapsed word, so it lifts to a word of the old section.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Short

open Function
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
  {g : M → I} {C : Space I} {f : I → M}

theorem clear (grp : Grouped T L s r g C) (rep : Reps L g f) (y : Bits (E ⊕ M)) :
    ∃ u ∈ L, support (marks E M (y-u)) ⊆ Set.range f ∪ (active L)ᶜ := by
  let z := (active L).indicator (marks E M y)
  let w := (Set.range f).indicator (collapse g z ∘ g)
  have sw : support w ⊆ Set.range f := Set.support_indicator_subset ..
  have eq : collapse g w = collapse g z := by
    funext i
    rw [Representatives.at_rep rep sw]
    simp [w,rep.2 i]
  have sub : support (z-w) ⊆ active L := by
    intro a ha
    by_contra dead
    have out : a ∉ Set.range f := by
      rintro ⟨i,rfl⟩
      exact dead (rep.1 i)
    exact ha (by simp [z,w,out,dead])
  have code : collapse g (z-w) ∈ C := by
    rw [map_sub,eq,sub_self]
    exact C.zero_mem
  obtain ⟨u,hu,read⟩ := grp.lift sub code
  refine ⟨u,hu,?_⟩
  intro a ha
  by_contra miss
  have out : a ∉ Set.range f := fun h ↦ miss (.inl h)
  have act : a ∈ active L := by_contra fun ne ↦ miss (.inr ne)
  apply ha
  rw [map_sub,read]
  simp [z,w,act,out]

end GroupOptimization.DeltaModularIP.Shared.Relations.Short

/-! # A short representative of the new coset

After pinning the old nonrepresentatives, the enlarged section strictly
contains a clean section of maximum dimension. A word witnessing failure
of cleanliness must belong to the new coset.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Module Function

theorem shortLift :
    open Finset Matrix Binary Block in
    open scoped Classical in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)),
      EvenMarks T → Maximum T s r → Grouped T L s r g C → OneMore T L y →
      ∃ u ∈ L, wt (marks E M (y+u)) ≤ 2 := by
  intro E M I _ _ _ T L s r g C y even maximum grp more
  choose f act inv using grp.cover
  have rep : Reps L g f := ⟨act,inv⟩
  obtain ⟨_,clean,rank,_⟩ := representatives T L s r g C grp f rep
  let S := Set.range f ∪ (active L)ᶜ
  let H := restricted L (Set.range f)
  let B := restricted (bump L y) S
  have sec : Section T B := more.2.2.pin _
  have sub : H ≤ B := by
    intro x hx
    obtain ⟨mem,supp⟩ := mem_restricted.mp hx
    exact mem_restricted.mpr ⟨mem_bump.mpr (.inl mem),supp.trans Set.subset_union_left⟩
  have bad : ¬ Clean B := by
    intro good
    have bound := (maximum.2 B sec good).1
    have eq : H = B := Submodule.eq_of_le_of_finrank_le sub (bound.trans_eq rank.symm)
    obtain ⟨u,hu,supp⟩ := Short.clear grp rep y
    have mem : y-u ∈ B := mem_restricted.mpr
      ⟨(bump L y).sub_mem (bump_mem L y) (mem_bump.mpr (.inl hu)),supp⟩
    rw [← eq] at mem
    exact more.2.1 (sub_add_cancel y u ▸ L.add_mem (mem_restricted.mp mem).1 hu)
  unfold Clean at bad
  push Not at bad
  obtain ⟨x,hx,nz,lt⟩ := bad
  have small : wt (marks E M x) ≤ 2 := by
    unfold wt at lt ⊢
    rw [← Nat.card_coe_set_eq] at lt ⊢
    exact Pair.support_le_two (even x (sec.le hx)) (by omega)
  obtain ⟨mem,supp⟩ := mem_restricted.mp hx
  rcases mem_bump.mp mem with old | ⟨u,hu,rfl⟩
  · have inside : x ∈ H := by
      refine mem_restricted.mpr ⟨old,fun a ha ↦ ?_⟩
      exact (supp ha).resolve_right fun dead ↦ dead (grp.mark old ha)
    exact (lt.not_ge (clean x inside nz)).elim
  exact ⟨u,hu,small⟩

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Collapsing after a transfer between groups

The parity of the transferred subset gives the correction coefficient
for a pair joining its old group to its new group.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Regroup

open Finset Function Block
open scoped Classical

variable {M I : Type} [Fintype M] {F : Set M} {a b : M} {g : M → I} {i : I}

theorem parity_single (F : Set M) (a : M) (t : ZMod 2) :
    parity F (Pi.single a t) = if a ∈ F then t else 0 := by
  change (∑ j ∈ F.toFinset, (Pi.single a t : Bits M) j) = _
  simp [Pi.single_apply]

theorem crosses (ha : a ∈ F) (hb : b ∉ F) : parity F (pair a b) = 1 := by
  rw [pair,map_add,parity_single,parity_single,ite_eq_left ha,ite_eq_right hb,add_zero]

theorem corrected (sub : F ⊆ fiber g i) (ha : a ∈ F) (b : M) (z : Bits M) :
    collapse (transfer g F (g b)) z = collapse g (z - parity F z • pair a b) := by
  have step (k : M) (t : ZMod 2) :
      collapse (transfer g F (g b)) (Pi.single k t) =
        collapse g (Pi.single k t) - parity F (Pi.single k t) • collapse g (pair a b) := by
    rw [collapse_single,collapse_single,parity_single,collapse_pair]
    by_cases hk : k ∈ F
    · have eq : g k = g a := (show g k = i from sub hk).trans (show g a = i from sub ha).symm
      rw [transfer,ite_eq_left hk,ite_eq_left hk,eq]
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl|rfl
      · simp
      rw [one_smul,pair,eq_sub_iff_add_eq,add_left_comm]
      have zero : (Pi.single (g b) 1 : Bits I) + Pi.single (g b) 1 = 0 :=
        funext fun _ ↦ CharTwo.add_self_eq_zero _
      rw [zero,add_zero]
    rw [transfer,ite_eq_right hk,ite_eq_right hk,zero_smul,sub_zero]
  have sum : z = ∑ k, (Pi.single k (z k) : Bits M) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [map_sub,map_smul,sum,map_sum,map_sum,map_sum,sum_smul,← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ step k _

omit [Fintype M] in
theorem onto (prop : proper g i F) (surj : Surjective g) (j : I) :
    Surjective (transfer g F j) := by
  intro k
  by_cases ki : k = i
  · obtain ⟨m,hm,out⟩ := Set.not_subset.mp prop.2.2
    exact ⟨m,(ite_eq_right out).trans ((show g m = i from hm).trans ki.symm)⟩
  obtain ⟨m,rfl⟩ := surj k
  exact ⟨m,ite_eq_right (fun h ↦ ki (prop.2.1 h))⟩

theorem all_active {E : Type} (L : Rel E M) (C : Space I) (surj : Surjective g)
    (full : ∀ i, ∃ c ∈ C, c i ≠ 0)
    (lift : ∀ z, collapse g z ∈ C → ∃ x ∈ L, marks E M x = z) :
    active L = Set.univ := by
  apply Set.eq_univ_of_forall
  intro m
  obtain ⟨c,hc,nz⟩ := full (g m)
  choose h inv using surj
  let f := update h (g m) m
  have left : LeftInverse g f := by
    intro j
    by_cases eq : j = g m
    · simp [f,eq]
    rw [show f j = h j from update_of_ne eq ..,inv]
  let z := (Set.range f).indicator (c ∘ g)
  have eq : collapse g z = c := by
    funext i
    rw [collapse_apply,sum_eq_single_of_mem (f i) (Set.mem_toFinset.mpr (left i))]
    · simp [z,left i]
    intro u hu ne
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨k,rfl⟩
    exact ne (congrArg f ((left k).symm.trans (Set.mem_toFinset.mp hu)))
  obtain ⟨x,hx,hz⟩ := lift z (eq.symm ▸ hc)
  have hit : m ∈ Set.range f := ⟨g m,update_self ..⟩
  exact ⟨x,hx,((congrFun hz m).trans (Set.indicator_of_mem hit _)).trans_ne nz⟩

end GroupOptimization.DeltaModularIP.Shared.Relations.Regroup

/-! # Regrouping the relation after a physical pivot -/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function Block Wing

namespace Regroup

variable {E M : Type} [Fintype M] {L : Rel E M} {F : Set M} {d : E}
  {x y : Bits (E ⊕ M)}

theorem old (read : Reads L d F) (res : residual d F y = 1)
    (hx : x ∈ pivot L y d) (clear : parity F (marks E M x) = 0) : x ∈ L := by
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  have zero : residual d F x = 0 := by
    change x (.inl d) + parity F (marks E M x) = 0
    rw [pin _ rfl,clear,zero_add]
  rcases mem_bump.mp mem with h|⟨u,hu,rfl⟩
  · exact h
  have hu0 : residual d F u = 0 := by
    change u (.inl d) + parity F (marks E M u) = 0
    rw [read u hu,CharTwo.add_self_eq_zero]
  rw [map_add,res,hu0,add_zero] at zero
  exact (one_ne_zero zero).elim

end Regroup

theorem regroup :
    open Finset Matrix Module Binary in
    open scoped Classical in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
      (i : I) (F : Set M), Grouped T L s r g C → active L = Set.univ →
      OneMore T L y → Literal L g d i F → residual d F y = 1 →
      ∀ x ∈ pivot L y d, x ∉ L → ∀ a ∈ F, ∀ b ∉ F, marks E M x = pair a b →
        Grouped T (pivot L y d) s r (transfer g F (g b)) C ∧
        active (pivot L y d) = Set.univ := by
  intro E M I _ _ _ T L s r g C y d i F grp all more lit res x hx _ a ha b hb pairEq
  let P := pivot L y d
  let g' := transfer g F (g b)
  let adjust (z : Bits M) := z - parity F z • pair a b
  have clear (z) : parity F (adjust z) = 0 := by
    unfold adjust
    rw [map_sub,map_smul,Regroup.crosses ha hb,smul_eq_mul,mul_one,sub_self]
  have same (z) : collapse g' z = collapse g (adjust z) :=
    Regroup.corrected lit.1.2.1 ha b z
  have lift (z) (code : collapse g' z ∈ C) : ∃ w ∈ P, marks E M w = z := by
    rw [same] at code
    obtain ⟨u,hu,eq⟩ := grp.lift (by rw [all]; exact Set.subset_univ _) code
    have pin : u ∈ P := by
      refine mem_center_iff.mpr ⟨mem_bump.mpr (.inl hu),?_⟩
      rintro _ rfl
      rw [lit.2 u hu,eq,clear]
    refine ⟨_,P.add_mem pin (P.smul_mem (parity F z) hx),?_⟩
    rw [map_add,map_smul,pairEq,eq]
    exact sub_add_cancel ..
  have surj : Surjective g' := by
    apply Regroup.onto lit.1
    intro j
    obtain ⟨m,_,h⟩ := grp.cover j
    exact ⟨m,h⟩
  have full := Regroup.all_active P C surj grp.full lift
  refine ⟨⟨more.2.2.pin _,grp.count,?_,grp.rank,grp.full,grp.weight,?_,?_⟩,full⟩
  · intro j
    obtain ⟨m,eq⟩ := surj j
    exact ⟨m,full.symm ▸ Set.mem_univ _,eq⟩
  · intro u hu v hv eq
    have zero : marks E M (u-v) = 0 := by rw [map_sub,eq,sub_self]
    have mem := Regroup.old lit.2 res (P.sub_mem hu hv) (by rw [zero,map_zero])
    exact sub_eq_zero.mp (grp.inj mem L.zero_mem (zero.trans (map_zero _).symm))
  intro z
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun _ h ↦ ⟨u,hu,h⟩,?_⟩
    let v := u - parity F (marks E M u) • x
    have mv : v ∈ P := P.sub_mem hu (P.smul_mem _ hx)
    have eq : marks E M v = adjust (marks E M u) := by
      unfold v adjust
      rw [map_sub,map_smul,pairEq]
    have old := Regroup.old lit.2 res mv (by rw [eq,clear])
    rw [same,← eq]
    exact grp.code old
  exact fun h ↦ lift z h.2

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Three retained marks in a group with crossing parity tests

Choose the representative in the intersection of the tests and one
additional mark on either side. Pinning both tests forces all three
retained marks to equal the group bit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Nesting

open Function Block Finset
open scoped Classical

variable {M I : Type} {g : M → I} {i : I} {F G : Set M}

structure Triple (g : M → I) (i : I) (F G : Set M) where
  a : M
  b : M
  f : I → M
  left : LeftInverse g f
  both : f i ∈ F ∩ G
  first : a ∈ F ∧ a ∉ G
  second : b ∈ G ∧ b ∉ F
  subF : F ⊆ fiber g i
  subG : G ⊆ fiber g i

namespace Triple

variable (p : Triple g i F G)

def kept := insert p.a (insert p.b (Set.range p.f))

theorem ga : g p.a = i := p.subF p.first.1
theorem gb : g p.b = i := p.subG p.second.1
theorem ab : p.a ≠ p.b := fun eq ↦ p.first.2 (eq.symm ▸ p.second.1)

theorem outA : p.a ∉ Set.range p.f := by
  rintro ⟨j,eq⟩
  have h : j = i := (p.left j).symm.trans ((congrArg g eq).trans p.ga)
  subst j
  exact p.first.2 (eq ▸ p.both.2)

theorem outB : p.b ∉ Set.range p.f := by
  rintro ⟨j,eq⟩
  have h : j = i := (p.left j).symm.trans ((congrArg g eq).trans p.gb)
  subst j
  exact p.second.2 (eq ▸ p.both.1)

variable [Fintype M]

theorem size [Fintype I] : Fintype.card I < p.kept.ncard := by
  have sub : insert p.b (Set.range p.f) ⊆ p.kept := Set.subset_insert _ _
  refine lt_of_lt_of_le ?_ (Set.ncard_le_ncard sub)
  rw [Set.ncard_insert_of_notMem p.outB,Set.ncard_range_of_injective p.left.injective,
    Nat.card_eq_fintype_card]
  exact Nat.lt_succ_self _

theorem test {a c : M} {S : Set M} {z : Bits M} (ha : a ∈ S) (hc : c ∈ S)
    (ne : a ≠ c) (sub : ∀ j ∈ support z, j ∈ S → j = a ∨ j = c) :
    parity S z = z a + z c := by
  have inside : ({a,c} : Finset M) ⊆ S.toFinset := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact Set.mem_toFinset.mpr ha
    exact Set.mem_toFinset.mpr hc
  change (∑ j ∈ S.toFinset, z j) = _
  rw [← sum_subset inside]
  · simp [ne]
  intro j hj out
  exact by_contra fun nz ↦ out (by simpa using sub j nz (Set.mem_toFinset.mp hj))

theorem pin {z : Bits M} (sub : support z ⊆ p.kept) :
    parity F z = 0 ∧ parity G z = 0 ↔ z p.a = z (p.f i) ∧ z p.b = z (p.f i) := by
  have eqF : parity F z = z p.a + z (p.f i) := by
    refine test p.first.1 p.both.1 (fun h ↦ p.outA ⟨i,h.symm⟩) ?_
    intro j hj h
    rcases sub hj with rfl|rfl|⟨k,rfl⟩
    · exact .inl rfl
    · exact (p.second.2 h).elim
    exact .inr (congrArg p.f ((p.left k).symm.trans (p.subF h)))
  have eqG : parity G z = z p.b + z (p.f i) := by
    refine test p.second.1 p.both.2 (fun h ↦ p.outB ⟨i,h.symm⟩) ?_
    intro j hj h
    rcases sub hj with rfl|rfl|⟨k,rfl⟩
    · exact (p.first.2 h).elim
    · exact .inl rfl
    exact .inr (congrArg p.f ((p.left k).symm.trans (p.subG h)))
  simp only [eqF,eqG,show ∀ x y : ZMod 2, x+y = 0 ↔ x = y by decide]

theorem at_rep {z : Bits M} (sub : support z ⊆ p.kept) (eq : z p.a = z p.b)
    (j : I) : collapse g z j = z (p.f j) := by
  let w : Bits M := Pi.single p.a (z p.a) + Pi.single p.b (z p.b)
  have zero : collapse g w = 0 := by
    unfold w
    rw [map_add,collapse_single,collapse_single,p.ga,p.gb,eq]
    exact funext fun _ ↦ CharTwo.add_self_eq_zero _
  have supp : support (z-w) ⊆ Set.range p.f := by
    intro a ha
    by_cases h : a ∈ p.kept
    · rcases h with rfl|rfl|h
      · exact (ha (by simp [w,p.ab])).elim
      · exact (ha (by simp [w,p.ab.symm])).elim
      exact h
    have hz : z a = 0 := by_contra fun nz ↦ h (sub nz)
    have na : a ≠ p.a := fun e ↦ h (.inl e)
    have nb : a ≠ p.b := fun e ↦ h (.inr (.inl e))
    exact (ha (by simp [hz,w,na,nb])).elim
  have h := collapse_apply g (z-w) j
  rw [sum_eq_single_of_mem (p.f j) (Set.mem_toFinset.mpr (p.left j))] at h
  · have na : p.f j ≠ p.a := fun e ↦ p.outA ⟨j,e⟩
    have nb : p.f j ≠ p.b := fun e ↦ p.outB ⟨j,e⟩
    rw [map_sub,zero,sub_zero] at h
    simpa [w,na,nb] using h
  intro a ha ne
  by_contra nz
  obtain ⟨k,rfl⟩ := supp nz
  exact ne (congrArg p.f ((p.left k).symm.trans (Set.mem_toFinset.mp ha)))

end Triple

end GroupOptimization.DeltaModularIP.Shared.Relations.Nesting

/-! # Two physical parity tests in one group cannot cross

Pin the two tests and discard all marks except the three witnesses
and one representative in each other group. This gives a clean section
realizing the entire code with more active marks than a maximum allows.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Module Function Block Wing
open scoped Classical

namespace Nesting

variable {E M I : Type} [Fintype M] [Fintype I]
    {T L : Rel E M} {s r : ℕ} {g : M → I} {C : Space I}
    {i : I} {F G : Set M} {d e : E}

theorem impossible [Fintype E] (p : Triple g i F G)
    (grp : Grouped T L s r g C) (maximum : Maximum T s r)
    (all : active L = Set.univ) (readF : Reads L d F) (readG : Reads L e G) :
    False := by
  let H := center (restricted L p.kept) {Sum.inl d,Sum.inl e}
  have sec : Section T H := (grp.sectioned.pin _).pin _
  have clean : Clean H := by
    intro x hx ne
    obtain ⟨old,pinned⟩ := mem_center_iff.mp hx
    obtain ⟨mem,sub⟩ := mem_restricted.mp old
    have eq := (p.pin sub).mp ⟨(readF x mem).symm.trans (pinned _ (.inl rfl)),
      (readG x mem).symm.trans (pinned _ (.inr rfl))⟩
    have nz : codeMap E g x ≠ 0 := by
      intro zero
      have vanish (j) : marks E M x (p.f j) = 0 :=
        (p.at_rep sub (eq.1.trans eq.2.symm) j).symm.trans (congrFun zero j)
      apply ne
      refine grp.inj mem L.zero_mem ?_
      rw [map_zero]
      funext a
      by_contra hit
      rcases sub hit with rfl|rfl|⟨j,rfl⟩
      · exact hit (eq.1.trans (vanish i))
      · exact hit (eq.2.trans (vanish i))
      exact hit (vanish j)
    exact (grp.weight _ (grp.code mem) nz).trans (collapse_wt _ _)
  have lift (c : Bits I) (hc : c ∈ C) : ∃ x ∈ H, codeMap E g x = c ∧
      ∀ a ∈ p.kept, x (.inr a) = c (g a) := by
    let z := p.kept.indicator (c ∘ g)
    have sub : support z ⊆ p.kept := Set.support_indicator_subset ..
    have read (a) (ha : a ∈ p.kept) : z a = c (g a) := Set.indicator_of_mem ha _
    have rep (j) : z (p.f j) = c j := (read _ (.inr (.inr ⟨j,rfl⟩))).trans
      (congrArg c (p.left j))
    have ha : z p.a = z (p.f i) := by rw [read _ (.inl rfl),p.ga,rep]
    have hb : z p.b = z (p.f i) := by rw [read _ (.inr (.inl rfl)),p.gb,rep]
    have eq : collapse g z = c :=
      funext fun j ↦ (p.at_rep sub (ha.trans hb.symm) j).trans (rep j)
    obtain ⟨x,hx,hz⟩ := grp.lift (sub.trans (all.symm ▸ Set.subset_univ _)) (eq.symm ▸ hc)
    refine ⟨x,mem_center_iff.mpr ⟨mem_restricted.mpr ⟨hx,by rwa [hz]⟩,?_⟩,
      (congrArg (collapse g) hz).trans eq,fun a h ↦ (congrFun hz a).trans (read a h)⟩
    obtain ⟨zeroF,zeroG⟩ := (p.pin sub).mpr ⟨ha,hb⟩
    rintro _ (rfl|rfl)
    · rw [readF _ hx,hz,zeroF]
    rw [readG _ hx,hz,zeroG]
  have onto : C ≤ H.map (codeMap E g) := by
    intro c hc
    obtain ⟨x,hx,eq,_⟩ := lift c hc
    exact ⟨x,hx,eq⟩
  have lower : s ≤ finrank (ZMod 2) H := grp.rank.symm.trans_le
    ((Submodule.finrank_mono onto).trans (Submodule.finrank_map_le _ _))
  have sub : p.kept ⊆ active H := by
    intro a ha
    obtain ⟨c,hc,nz⟩ := grp.full (g a)
    obtain ⟨x,hx,_,read⟩ := lift c hc
    exact ⟨x,hx,(read a ha).trans_ne nz⟩
  obtain ⟨upper,limit⟩ := maximum.2 H sec clean
  exact p.size.not_ge ((Set.ncard_le_ncard sub).trans
    ((limit (le_antisymm upper lower)).trans_eq grp.count.symm))

end Nesting

theorem nested :
    open Finset Matrix Binary in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d e : E)
      (i : I) (F G : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
      active L = Set.univ → Literal L g d i F → Literal L g e i G →
      F ⊆ G ∨ G ⊆ F ∨ Disjoint F G := by
  intro E M I _ _ _ T L s r g C d e i F G _ maximum grp all litF litG
  by_cases sub : F ⊆ G
  · exact .inl sub
  by_cases rev : G ⊆ F
  · exact .inr (.inl rev)
  refine .inr (.inr (Set.disjoint_left.mpr ?_))
  intro c hc hc'
  obtain ⟨a,ha,outA⟩ := Set.not_subset.mp sub
  obtain ⟨b,hb,outB⟩ := Set.not_subset.mp rev
  choose f _ inv using grp.cover
  let t := update f i c
  have left : LeftInverse g t := by
    intro j
    by_cases eq : j = i
    · subst j
      rw [show t i = c from update_self ..]
      exact litF.1.2.1 hc
    rw [show t j = f j from update_of_ne eq ..]
    exact inv j
  have both : t i ∈ F ∩ G := by rw [show t i = c from update_self ..]; exact ⟨hc,hc'⟩
  let p : Nesting.Triple g i F G :=
    ⟨a,b,t,left,both,⟨ha,outA⟩,⟨hb,outB⟩,litF.1.2.1,litG.1.2.1⟩
  exact Nesting.impossible p grp maximum all litF.2 litG.2

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Finding a partner for a proper subset

Use representatives outside the subset, plus one extra mark inside.
With the physical test pinned, the extra mark exactly records the residual.
The enlarged section strictly contains the clean representative section,
so it contains a short word with residual one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function Finset Module Wing Block
open scoped Classical

namespace Partner

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M}
    {s r : ℕ} {g : M → I} {C : Space I} {d : E} {i : I} {F : Set M}
    {f : I → M} {a : M} {y : Bits (E ⊕ M)}

theorem outside (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (prop : proper g i F) : ∃ f, Reps L g f ∧ ∀ j, f j ∉ F := by
  obtain ⟨b,hb,out⟩ := Set.not_subset.mp prop.2.2
  have pick (j : I) : ∃ m, g m = j ∧ m ∉ F := by
    by_cases eq : j = i
    · subst j
      exact ⟨b,hb,out⟩
    obtain ⟨m,_,hm⟩ := grp.cover j
    exact ⟨m,hm,fun h ↦ eq (hm.symm.trans (prop.2.1 h))⟩
  choose f inv avoid using pick
  exact ⟨f,⟨fun j ↦ all.symm ▸ Set.mem_univ _,inv⟩,avoid⟩

omit [Fintype I] in
theorem parity_eq (ha : a ∈ F) (avoid : ∀ j, f j ∉ F) {z : Bits M}
    (sub : support z ⊆ insert a (Set.range f)) : parity F z = z a := by
  change ∑ m ∈ F.toFinset, z m = z a
  apply sum_eq_single_of_mem a (Set.mem_toFinset.mpr ha)
  intro m hm ne
  by_contra nz
  obtain ⟨j,rfl⟩ := (sub nz).resolve_left ne
  exact avoid j (Set.mem_toFinset.mp hm)

omit [Fintype I] in
theorem old_zero (read : Reads L d F) {u} (hu : u ∈ L) : residual d F u = 0 := by
  change u (.inl d) + parity F (marks E M u) = 0
  rw [read _ hu,CharTwo.add_self_eq_zero]

theorem exterior (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (lit : Literal L g d i F) (res : residual d F y = 1)
    (ha : a ∈ F) (rep : Reps L g f) (avoid : ∀ j, f j ∉ F) :
    ∃ x ∈ restricted (pivot L y d) (insert a (Set.range f)), x ∉ L := by
  let D := insert a (Set.range f)
  have pair_sub : support (pair a (f i)) ⊆ D := by
    intro m hm
    rcases mem_pair.mp hm with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inl rfl
    exact .inr ⟨i,rfl⟩
  have code : collapse g (pair a (f i)) ∈ C := by
    rw [collapse_pair,show g a = i from lit.1.2.1 ha,rep.2 i,pair]
    have zero : ∀ z : Bits I, z + z = 0 := fun _ ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
    rw [zero]
    exact C.zero_mem
  obtain ⟨w,hw,mark⟩ := grp.lift (by rw [all]; exact Set.subset_univ _) code
  have test : w (.inl d) = 1 := by
    have ne : a ≠ f i := fun h ↦ avoid i (h ▸ ha)
    rw [lit.2 w hw,mark,parity_eq ha avoid pair_sub]
    simp [pair,ne]
  obtain ⟨u,hu,sub⟩ := Short.clear grp rep y
  rw [all,Set.compl_univ,Set.union_empty] at sub
  have vanish : marks E M (y-u) a = 0 := by
    by_contra nz
    obtain ⟨j,hj⟩ := sub nz
    exact avoid j (hj ▸ ha)
  have one : residual d F (y-u) = 1 := by rw [map_sub,res,old_zero lit.2 hu,sub_zero]
  have yd : (y-u) (.inl d) = 1 := by
    change (y-u) (.inl d) + parity F (marks E M (y-u)) = 1 at one
    rwa [parity_eq ha avoid (sub.trans (Set.subset_insert _ _)),vanish,add_zero] at one
  refine ⟨y-u-w,mem_restricted.mpr ⟨mem_center_iff.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · exact (bump L y).sub_mem ((bump L y).sub_mem (bump_mem L y) (mem_bump.mpr (.inl hu)))
      (mem_bump.mpr (.inl hw))
  · rintro _ rfl
    rw [Pi.sub_apply,yd,test,sub_self]
  · rw [map_sub,mark]
    intro m h
    by_contra hn
    have z₁ : marks E M (y-u) m = 0 :=
      not_ne_iff.mp fun nz ↦ hn (.inr (sub nz))
    have z₂ : pair a (f i) m = 0 := not_ne_iff.mp fun nz ↦ hn (pair_sub nz)
    exact h (sub_eq_zero.mpr (z₁.trans z₂.symm))
  intro h
  have bad := old_zero lit.2 h
  rw [map_sub,one,old_zero lit.2 hw,sub_zero] at bad
  exact one_ne_zero bad

end Partner

theorem partner :
    open Matrix Binary in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
      (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
      active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
      ∃ x ∈ pivot L y d, x ∉ L ∧ ∃ a ∈ F, ∃ b ∉ F, marks E M x = pair a b := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all more lit res
  obtain ⟨a,ha⟩ := lit.1.1
  obtain ⟨f,rep,avoid⟩ := Partner.outside grp all lit.1
  obtain ⟨_,clean,rank,_⟩ := representatives _ _ _ _ _ _ grp f rep
  let H := restricted L (Set.range f)
  let B := restricted (pivot L y d) (insert a (Set.range f))
  have sec : Section T B := (more.2.2.pin _).pin _
  have incl : H ≤ B := by
    intro x hx
    obtain ⟨old,sub⟩ := mem_restricted.mp hx
    have bound := sub.trans (Set.subset_insert a _)
    refine mem_restricted.mpr ⟨mem_center_iff.mpr ⟨mem_bump.mpr (.inl old),?_⟩,bound⟩
    rintro _ rfl
    rw [lit.2 _ old,Partner.parity_eq ha avoid bound]
    by_contra nz
    obtain ⟨j,hj⟩ := sub nz
    exact avoid j (hj ▸ ha)
  have bad : ¬ Clean B := by
    intro good
    have le := (mx.2 B sec good).1
    have eq : H = B := Submodule.eq_of_le_of_finrank_le incl (le.trans_eq rank.symm)
    obtain ⟨x,hx,out⟩ := Partner.exterior grp all lit res ha rep avoid
    exact out (mem_restricted.mp (eq.symm ▸ (show x ∈ B from hx) : x ∈ H)).1
  unfold Clean at bad
  push Not at bad
  obtain ⟨x,hx,nz,lt⟩ := bad
  obtain ⟨pin,sub⟩ := mem_restricted.mp hx
  obtain ⟨mem,test⟩ := mem_center_iff.mp pin
  have read : residual d F x = marks E M x a := by
    change x (.inl d) + parity F (marks E M x) = _
    rw [test _ rfl,zero_add,Partner.parity_eq ha avoid sub]
  have out : x ∉ L := by
    intro old
    have vanish := read.symm.trans (Partner.old_zero lit.2 old)
    have inside : x ∈ H := by
      refine mem_restricted.mpr ⟨old,fun m hm ↦ ?_⟩
      exact (sub hm).resolve_left (fun eq ↦ hm (eq.symm ▸ vanish))
    exact lt.not_ge (clean _ inside nz)
  have hit : marks E M x a ≠ 0 := by
    obtain ⟨u,hu,eq⟩ := (mem_bump.mp mem).resolve_left out
    rw [← read,eq,map_add,res,Partner.old_zero lit.2 hu,add_zero]
    exact one_ne_zero
  have evenx : ∑ j, marks E M x j = 0 := even x (sec.le hx)
  have small : wt (marks E M x) ≤ 2 := by
    unfold wt at lt ⊢
    rw [← Nat.card_coe_set_eq] at lt ⊢
    exact Pair.support_le_two evenx (by omega)
  obtain ⟨b,ne,eq⟩ := light_pair evenx small hit
  have hb : b ∈ support (marks E M x) := by rw [eq,mem_pair]; exact .inl ⟨rfl,ne⟩
  obtain ⟨j,rfl⟩ := (sub hb).resolve_left ne
  exact ⟨x,pin,out,a,ha,f j,avoid j,eq.trans (add_comm ..)⟩

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # A physical coordinate detecting one swap

Keep the representatives and the extra mark, and pin the detecting
coordinate. Clearing the extra mark gives the original representative
space. Clearing the physical coordinate gives the inverse operation.
Thus the new clean section has the same rank, so it cannot use both
marks of the swap in addition to every other representative.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Module Function Block Wing
open scoped Classical

variable {E M I : Type} [Fintype E] [Fintype M] [Fintype I] {T L : Rel E M}
    {s r : ℕ} {g : M → I} {C : Space I} {f : I → M} {d : E} {a : M}

private theorem bound_section (grp : Grouped T L s r g C) (mx : Maximum T s r)
    (rep : Reps L g f) {w : Bits (E ⊕ M)} (hw : w ∈ L)
    (ha : w (.inr a) = 1) (hd : w (.inl d) = 1) (code : codeMap E g w = 0)
    (supp : support (marks E M w) ⊆ insert a (Set.range f)) :
    let K := center (restricted L (insert a (Set.range f))) {Sum.inl d}
    (active K).ncard ≤ r ∧
    ∀ x ∈ restricted L (Set.range f), x - x (.inl d) • w ∈ K := by
  intro K
  let J := restricted L (insert a (Set.range f))
  have wj : w ∈ J := mem_restricted.mpr ⟨hw,supp⟩
  have sec : Section T K := (grp.sectioned.pin _).pin _
  have into (x) (hx : x ∈ restricted L (Set.range f)) : x - x (.inl d) • w ∈ K := by
    obtain ⟨hl,hs⟩ := mem_restricted.mp hx
    have xj : x ∈ J := mem_restricted.mpr ⟨hl,hs.trans (Set.subset_insert _ _)⟩
    refine mem_center_iff.mpr ⟨J.sub_mem xj (J.smul_mem _ wj),?_⟩
    rintro _ rfl
    simp [hd]
  have clean : Clean K := by
    intro x hx nx
    obtain ⟨xj,pin⟩ := mem_center_iff.mp hx
    have nz : codeMap E g x ≠ 0 := by
      intro zero
      let t := x (.inr a)
      have small : x - t • w ∈ restricted L (Set.range f) := by
        obtain ⟨hl,hs⟩ := mem_restricted.mp (J.sub_mem xj (J.smul_mem t wj))
        refine mem_restricted.mpr ⟨hl,fun m hm ↦ ?_⟩
        rcases hs hm with rfl|old
        · apply False.elim
          apply hm
          change (x - t • w) (.inr m) = 0
          simp [ha,t]
        exact old
      have eq : x - t • w = 0 := by
        apply congrArg Subtype.val (Representatives.unique grp rep
          (a₁ := ⟨_,small⟩) (a₂ := 0) ?_)
        change codeMap E g (x - t • w) = codeMap E g 0
        rw [map_sub,map_smul,zero,code,smul_zero,sub_zero,map_zero]
      have hxw := sub_eq_zero.mp eq
      have ht : t = 0 := by
        have h := congrFun hxw (.inl d)
        rw [pin _ rfl,Pi.smul_apply,hd,smul_eq_mul,mul_one] at h
        exact h.symm
      exact nx (hxw.trans (by rw [ht,zero_smul]))
    exact (grp.weight _ (grp.code (mem_restricted.mp xj).1) nz).trans (collapse_wt g _)
  have le : C ≤ K.map (codeMap E g) := by
    rw [← Representatives.onto grp rep]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,into x hx,by rw [map_sub,map_smul,code,smul_zero,sub_zero]⟩
  have low : s ≤ finrank (ZMod 2) K := by
    rw [← grp.rank]
    exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  obtain ⟨upper,limit⟩ := mx.2 K sec clean
  exact ⟨limit (le_antisymm upper low),into⟩

theorem testRep :
    open Finset Matrix Binary in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E)
      (f : I → M) (a : M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
      Reps L g f → Detects L d a (f (g a)) →
      (∀ x ∈ restricted L (Set.range f), x (.inl d) = 0) ∨
      (∀ x ∈ restricted L (Set.range f), x (.inl d) = codeMap E g x (g a)) := by
  intro E M I _ _ _ T L s r g C d f a _ mx grp rep det
  obtain ⟨w,⟨hw,hwmark⟩,hit⟩ := det
  have hd : w (.inl d) = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hit
  have fresh : a ∉ Set.range f := by
    rintro ⟨i,rfl⟩
    have eq : w = 0 := by
      apply grp.inj hw L.zero_mem
      rw [hwmark,rep.2 i,pair,map_zero]
      funext m
      exact CharTwo.add_self_eq_zero _
    exact hit (eq ▸ rfl)
  have ne : a ≠ f (g a) := fun h ↦ fresh ⟨_,h.symm⟩
  have val (m) : w (.inr m) = pair a (f (g a)) m := congrFun hwmark _
  have ha : w (.inr a) = 1 := by simp [val,pair,ne]
  have hb : w (.inr (f (g a))) = 1 := by simp [val,pair,ne.symm]
  have cw : codeMap E g w = 0 := by
    change collapse g (marks E M w) = 0
    rw [hwmark,collapse_pair,rep.2,pair]
    funext i
    exact CharTwo.add_self_eq_zero _
  have supp : support (marks E M w) ⊆ insert a (Set.range f) := by
    rw [hwmark]
    intro m hm
    by_cases h : m = a
    · exact Or.inl h
    by_cases h' : m = f (g a)
    · exact Or.inr ⟨_,h'.symm⟩
    exact (hm (by simp [pair,h,h'])).elim
  obtain ⟨limit,into⟩ := bound_section grp mx rep hw ha hd cw supp
  by_contra! failure
  obtain ⟨⟨x,hx,nx⟩,⟨y,hy,ny⟩⟩ := failure
  let K := center (restricted L (insert a (Set.range f))) {Sum.inl d}
  have all : insert a (Set.range f) ⊆ active K := by
    rintro m (rfl|⟨i,rfl⟩)
    · have zero : x (.inr m) = 0 :=
        not_ne_iff.mp fun h ↦ fresh ((mem_restricted.mp hx).2 h)
      refine ⟨_,into x hx,?_⟩
      simp [ha,zero,nx]
    by_cases h : i = g a
    · subst i
      refine ⟨_,into y hy,?_⟩
      have read : codeMap E g y (g a) = y (.inr (f (g a))) :=
        Representatives.at_rep rep (mem_restricted.mp hy).2 _
      rw [Pi.sub_apply,Pi.smul_apply,hb,smul_eq_mul,mul_one,← read]
      exact sub_ne_zero.mpr ny.symm
    have off : w (.inr (f i)) = 0 := by
      have h₁ : f i ≠ a := fun e ↦ fresh ⟨_,e⟩
      have h₂ := rep.inj.ne h
      simp [val,pair,h₁,h₂]
    obtain ⟨z,hz,nz⟩ := grp.full i
    rw [← Representatives.onto grp rep] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    refine ⟨_,into u hu,?_⟩
    rw [Pi.sub_apply,Pi.smul_apply,off,smul_zero,sub_zero]
    exact (Representatives.at_rep rep (mem_restricted.mp hu).2 i).symm.trans_ne nz
  have contra := (Set.ncard_le_ncard all).trans limit
  rw [Set.ncard_insert_of_notMem fresh,Set.ncard_range_of_injective rep.inj,
    Nat.card_eq_fintype_card,grp.count] at contra
  omega

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Removing nonrepresentatives while preserving a residual evaluation

For each mark test its swap with the representative of its group.
Subtracting the parity of all detected marks from the physical reading
makes it invariant under every such swap.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Reading

open Function Finset
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M}
    {s r : ℕ} {g : M → I} {C : Space I} {f : I → M} {d : E}

def tests (L : Rel E M) (g : M → I) (f : I → M) (d : E) : Set M :=
  {a | Detects L d a (f (g a))}

theorem off (grp : Grouped T L s r g C) (rep : Reps L g f) (d : E) (i : I) :
    f i ∉ tests L g f d := by
  change ¬ Detects L d (f i) (f (g (f i)))
  rw [rep.2 i]
  exact grp.not_self _ _

theorem vanishes (grp : Grouped T L s r g C) (rep : Reps L g f) (d : E)
    {a : M} {x : Bits (E ⊕ M)} (swap : Swaps L a (f (g a)) x) :
    residual d (tests L g f d) x = 0 := by
  rw [residual_apply,swap.2,parity_pair,ite_eq_right (off grp rep d _),add_zero,sum_zero]
  by_cases h : a ∈ tests L g f d
  · rw [ite_eq_left h]
    exact nz_one ((grp.detects swap).mp h)
  rw [ite_eq_right h]
  exact by_contra fun ne ↦ h ((grp.detects swap).mpr ne)

theorem clear [Fintype E] (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (rep : Reps L g f) (d : E) (x : Bits (E ⊕ M)) (hx : x ∈ L) :
    ∃ y ∈ restricted L (Set.range f), codeMap E g y = codeMap E g x ∧
      y (.inl d) = residual d (tests L g f d) x := by
  let R := residual d (tests L g f d)
  let D (z : Bits (E ⊕ M)) := support (marks E M z) \ Set.range f
  obtain ⟨y,⟨hy,cy,ry⟩,least⟩ := Set.exists_min_image
    {y | y ∈ L ∧ codeMap E g y = codeMap E g x ∧ R y = R x}
    (fun z ↦ (D z).ncard) (Set.toFinite _) ⟨x,hx,rfl,rfl⟩
  have sub : support (marks E M y) ⊆ Set.range f := by
    by_contra miss
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp miss
    have ne : a ≠ f (g a) := fun h ↦ out ⟨_,h.symm⟩
    obtain ⟨u,swap⟩ := grp.swap all (rep.2 (g a)).symm
    have cu : codeMap E g u = 0 := by
      change collapse g (marks E M u) = 0
      rw [swap.2,collapse_pair,rep.2,self_pair]
    have ru : R u = 0 := vanishes grp rep d swap
    have smaller : D (y+u) ⊂ D y := by
      constructor
      · rintro b ⟨hb,notin⟩
        refine ⟨?_,notin⟩
        by_contra zero
        have eq : marks E M y b = 0 := not_not.mp zero
        have nb : b ≠ a := fun h ↦ ha (h ▸ eq)
        have nr : b ≠ f (g a) := fun h ↦ notin ⟨_,h.symm⟩
        apply hb
        rw [map_add,Pi.add_apply,swap.2,eq]
        simp [pair,nb,nr]
      · intro back
        apply (back ⟨ha,out⟩).1
        rw [map_add,Pi.add_apply,swap.2,nz_one ha]
        simp [pair,ne,double_zero]
    have le := least (y+u) ⟨L.add_mem hy swap.1,by rw [map_add,cu,add_zero,cy],
      by rw [map_add,ru,add_zero,ry]⟩
    exact (Set.ncard_lt_ncard smaller).not_ge le
  refine ⟨y,mem_restricted.mpr ⟨hy,sub⟩,cy,?_⟩
  have zero : parity (tests L g f d) (marks E M y) = 0 := by
    apply sum_eq_zero
    intro a ha
    by_contra nz
    obtain ⟨i,rfl⟩ := sub nz
    exact off grp rep d i (Set.mem_toFinset.mp ha)
  exact (show y (.inl d) = R y by unfold R; rw [residual_apply,zero,add_zero]).trans ry

end GroupOptimization.DeltaModularIP.Shared.Relations.Reading

/-! # Physical readings on fully active grouped sections

The detected marks either form the empty set or lie in a single group.
In the latter case the representative test selects the detected subset
or its complement in that group.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Block Reading

theorem readLaws :
    open Finset Matrix Module Binary Function in
    open scoped Classical in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E),
      EvenMarks T → Maximum T s r → Grouped T L s r g C → active L = Set.univ →
      Pure L g d ∨ ∃ i F, Literal L g d i F := by
  intro E M I _ _ _ T L s r g C d even mx grp all
  choose f act inv using grp.cover
  have rep : Reps L g f := ⟨act,inv⟩
  let F := Reading.tests L g f d
  by_cases empty : F = ∅
  · left
    intro x hx zero
    obtain ⟨y,hy,cy,ry⟩ := Reading.clear grp all rep d x hx
    have zy : y = 0 := by
      apply congrArg Subtype.val (Representatives.unique grp rep (a₁ := ⟨y,hy⟩) (a₂ := 0) ?_)
      exact (cy.trans zero).trans (map_zero (codeMap E g)).symm
    change y (.inl d) = residual d F x at ry
    rw [zy,residual_apply,empty,parity_empty,add_zero] at ry
    exact ry.symm
  right
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have sub : F ⊆ fiber g (g a) := by
    intro b hb
    exact oneGroup T L s r g C d b (f (g b)) a (f (g a)) even mx grp
      (inv _).symm (inv _).symm hb ha
  have out : f (g a) ∈ fiber g (g a) \ F := ⟨inv _,off grp rep d _⟩
  rcases testRep T L s r g C d f a even mx grp rep ha with zero | bit
  · refine ⟨g a,F,⟨⟨a,ha⟩,sub,fun rev ↦ out.2 (rev out.1)⟩,reads_iff.mpr ?_⟩
    intro x hx
    obtain ⟨y,hy,_,ry⟩ := Reading.clear grp all rep d x hx
    exact ry.symm.trans (zero y hy)
  refine ⟨g a,fiber g (g a) \ F,⟨⟨_,out⟩,Set.sdiff_subset,fun rev ↦ (rev (sub ha)).2 ha⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,cy,ry⟩ := Reading.clear grp all rep d x hx
  have eq : residual d F x = parity (fiber g (g a)) (marks E M x) :=
    ry.symm.trans ((bit y hy).trans (congrFun cy _))
  rw [parity_diff sub,← eq,residual_apply,add_assoc,double_zero,add_zero]

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Uniqueness of a physical coordinate's literal reading

Swaps determine a proper reading up to complementation in its group.
A codeword nonzero on that group distinguishes the complementary readings.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function Block
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {F G : Set M}

theorem Typed.not_pure (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (h : Typed L g d F) : d ∉ pureSet L g := by
  rintro ⟨pure,live⟩
  obtain ⟨read,rfl|⟨i,⟨a,ha⟩,sub⟩⟩ := h
  · exact live (fun x hx ↦ (read x hx).trans (parity_empty _))
  obtain ⟨b,hb,out⟩ := Set.not_subset.mp sub.2
  have same : g a = g b := (show g a = i from sub.1 ha).trans (show g b = i from hb).symm
  obtain ⟨x,hx,eq⟩ := grp.swap all same
  have zero : codeMap E g x = 0 := by
    change collapse g (marks E M x) = 0
    rw [eq,collapse_pair,same,self_pair]
  have val := pure x hx zero
  rw [read x hx,eq,parity_pair_zero] at val
  exact out (val.mp ha)

private theorem typed_subset (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (h : Typed L g d F) (k : Typed L g d G) : F ⊆ G := by
  intro a ha
  by_contra out
  obtain ⟨read,empty|⟨i,_,sub⟩⟩ := h
  · simp [empty] at ha
  have ga : g a = i := sub.1 ha
  have opposite (m) (hm : m ∈ fiber g i) : m ∈ G ↔ m ∉ F := by
    obtain ⟨x,hx,eq⟩ := grp.swap all (ga.trans (show g m = i from hm).symm)
    have same := (read x hx).symm.trans (k.1 x hx)
    rw [eq] at same
    have e : (a ∈ F ↔ m ∈ F) ↔ (a ∈ G ↔ m ∈ G) := by
      rw [← parity_pair_zero,← parity_pair_zero,same]
    tauto
  obtain ⟨b,hb,miss⟩ := Set.not_subset.mp sub.2
  have bg := (opposite b hb).mpr miss
  have comp : G = fiber g i \ F := by
    obtain empty|⟨j,_,sub'⟩ := k.2
    · simp [empty] at bg
    have ij : i = j := (show g b = i from hb).symm.trans (sub'.1 bg)
    subst j
    exact Set.Subset.antisymm
      (fun m hm ↦ ⟨sub'.1 hm,(opposite m (sub'.1 hm)).mp hm⟩)
      (fun m hm ↦ (opposite m hm.1).mpr hm.2)
  choose f act inv using grp.cover
  obtain ⟨c,hc,nz⟩ := grp.full i
  rw [← Representatives.onto grp (show Reps L g f from ⟨act,inv⟩)] at hc
  obtain ⟨x,hx,rfl⟩ := hc
  have mem := (mem_restricted.mp hx).1
  have same := (k.1 x mem).symm.trans (read x mem)
  rw [comp,parity_diff sub.1] at same
  exact nz (add_right_cancel (same.trans (zero_add _).symm))

theorem unique :
    open Finset Matrix Module Binary in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E) (F G : Set M),
      Grouped T L s r g C → active L = Set.univ → Typed L g d F → Typed L g d G → F = G := by
  intro E M I _ _ _ T L s r g C d F G grp all h k
  exact Set.Subset.antisymm (typed_subset grp all h k) (typed_subset grp all k h)

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Existence of an exchange and the formula for every reading -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

theorem exchange :
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
      (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
      active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
      ∃ j, Grouped T (pivot L y d) s r (transfer g F j) C ∧
        active (pivot L y d) = Set.univ := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all more lit hit
  obtain ⟨x,hx,old,a,ha,b,hb,p⟩ := partner T L s r g C y d i F even mx grp all more lit hit
  exact ⟨g b,regroup T L s r g C y d i F grp all more lit hit x hx old a ha b hb p⟩

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}

variable [Fintype M]

theorem parity_change (G F : Set M) (t : ZMod 2) (z : Bits M) :
    parity (changeSet G F t) z = parity G z + parity F z * t := by
  by_cases h : t = 0
  · simp [changeSet,h]
  simp [changeSet,nz_one h,parity_delta]

theorem pivot_residual (read : Reads L d F) (hit : residual d F y = 1)
    (old : Reads L e G) (hx : x ∈ pivot L y d) :
    residual e G x = parity F (marks E M x) * residual e G y := by
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  have eq : residual d F x = parity F (marks E M x) := by
    rw [residual_apply,pin _ rfl,zero_add]
  rw [← eq]
  rcases mem_bump.mp mem with h | ⟨u,hu,rfl⟩
  · rw [reads_iff.mp read x h,reads_iff.mp old x h,zero_mul]
  rw [map_add,map_add,reads_iff.mp read u hu,reads_iff.mp old u hu,hit,add_zero,
    add_zero,one_mul]

theorem Reads.pivot (read : Reads L e G) (hf : Reads L d F) (hit : residual d F y = 1) :
    Reads (pivot L y d) e (changeSet G F (residual e G y)) := by
  intro z hz
  rw [parity_change,← pivot_residual hf hit read hz,residual_apply,add_left_comm,
    double_zero,add_zero]

theorem Reads.thin [Fintype E] [Fintype I] (read : Reads L d F) (even : EvenMarks T)
    (mx : Maximum T s r) (grp : Grouped T L s r g C) (all : active L = Set.univ) :
    thin g F := by
  have detects (a b : M) (ha : a ∈ F) (hb : b ∉ F) (eq : g a = g b) :
      Detects L d a b := by
    obtain ⟨u,sw⟩ := grp.swap all eq
    exact ⟨u,sw,by rw [read _ sw.1,sw.2,Regroup.crosses ha hb]; exact one_ne_zero⟩
  rintro _ _ ⟨a,ha,b,hb,rfl,h⟩ ⟨v,hv,w,hw,rfl,l⟩
  exact oneGroup T L s r g C d a b v w even mx grp h.symm l.symm
    (detects a b ha hb h.symm) (detects v w hv hw l.symm)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Literal types survive exchange away from one complementary type -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}

theorem proper.transfer_self (h : proper g i F) (onto : Surjective g) (j : I) :
    proper (transfer g F j) j F := by
  refine ⟨h.1,fun a ha ↦ show transfer g F j a = j by simp [transfer,ha],?_⟩
  have spare : ∃ b ∉ F, g b = j := by
    by_cases eq : j = i
    · subst j
      obtain ⟨b,hb,n⟩ := Set.not_subset.mp h.2.2
      exact ⟨b,n,hb⟩
    obtain ⟨b,hb⟩ := onto j
    exact ⟨b,fun n ↦ eq (hb.symm.trans (h.2.1 n)),hb⟩
  obtain ⟨b,n,hb⟩ := spare
  exact fun sub ↦ n (sub (show transfer g F j b = j by simp [transfer,n,hb]))

theorem proper.nested [Fintype E] [Fintype M] [Fintype I] (even : EvenMarks T)
    (mx : Maximum T s r) (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (hf : Literal L g d i F) (hg : Literal L g e j G) :
    F ⊆ G ∨ G ⊆ F ∨ Disjoint F G := by
  by_cases eq : i = j
  · subst j
    exact Relations.nested T L s r g C d e i F G even mx grp all hf hg
  exact .inr (.inr (Set.disjoint_left.mpr fun a ha hb ↦ eq
    ((show g a = i from hf.1.2.1 ha).symm.trans (hg.1.2.1 hb))))

theorem Grouped.onto [Fintype M] [Fintype I] (grp : Grouped T L s r g C) : Surjective g := by
  intro i
  obtain ⟨a,_,h⟩ := grp.cover i
  exact ⟨a,h⟩

theorem update :
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
      (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
      active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
      ∀ j, Grouped T (pivot L y d) s r (transfer g F j) C →
      active (pivot L y d) = Set.univ →
      ∀ e G, Typed L g e G → G ≠ fiber g i \ F →
        Typed (pivot L y d) (transfer g F j) e (changeSet G F (residual e G y)) := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all _ lit hit j grp' all' e G old diff
  have read := old.1.pivot lit.2 hit
  refine ⟨read,?_⟩
  rcases old.2 with rfl|⟨k,hk⟩
  · by_cases h : residual e ∅ y = 0
    · exact .inl (by simp [changeSet,h])
    right
    refine ⟨j,?_⟩
    have eq : changeSet (∅ : Set M) F (residual e ∅ y) = F := by
      rw [changeSet,ite_eq_right h]
      ext a
      change (a ∈ (∅ : Set M) ∧ a ∉ F ∨ a ∈ F ∧ a ∉ (∅ : Set M)) ↔ _
      simp
    rw [eq]
    exact lit.1.transfer_self grp.onto j
  exact thinTransfer g i j k F G _ grp.onto lit.1 hk
    (proper.nested even mx grp all lit (show Literal L g e k G from ⟨hk,old.1⟩))
    diff (read.thin even mx grp' all')

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Exposing a nonzero residual on a one-dimensional extension

Minimize the exterior support among pinned lifts with nonzero residual.
Every word supported inside that exterior respects the same pins there.
If its residual vanishes, subtracting it preserves the original residual
and strictly reduces the support.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function Wing
open scoped Classical

private theorem smaller {J : Type} {x z : Bits J} (nz : z ≠ 0)
    (sub : support z ⊆ support x) : support (x-z) ⊂ support x := by
  constructor
  · intro j h
    by_contra n
    have hx : x j = 0 := not_ne_iff.mp n
    have hz : z j = 0 := not_ne_iff.mp fun ne ↦ n (sub ne)
    exact h (sub_eq_zero.mpr (hx.trans hz.symm))
  intro le
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  have hit : x j ≠ 0 := sub hj
  exact le hit (sub_eq_zero.mpr ((nz_one hit).trans (nz_one hj).symm))

theorem exposeResidual :
    open Finset Matrix Module Binary Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T L : Rel E M),
      Section T L → active L = Set.univ → ∀ D ⊆ rest L,
      ∀ d F, Reads L d F → (∃ x ∈ pinned T D, residual d F x ≠ 0) →
      ∃ y ∈ pinned T D, OneMore T L y ∧ residual d F y = 1 := by
  intro E M _ _ T L sec _ D sub d F read start
  let ext := (live L)ᶜ
  let candidates := {x | x ∈ pinned T D ∧ residual d F x ≠ 0}
  obtain ⟨y,⟨hy,ny⟩,least⟩ := Set.exists_min_image candidates
    (fun x ↦ (support (ext.indicator x)).ncard) (Set.toFinite _) start
  obtain ⟨mem,pins⟩ := mem_center_iff.mp hy
  refine ⟨y,hy,exterior_step sec mem ?_,nz_one ny⟩
  refine ⟨mem_keep_iff.mpr ⟨y,mem,rfl⟩,?_,?_⟩
  · intro hz
    exact ny (reads_iff.mp read _ ((in_section sec mem).mpr hz))
  intro z hz nz inside
  obtain ⟨u,hu,rfl⟩ := mem_keep_iff.mp hz
  have pin : u ∈ pinned T D := by
    refine mem_center_iff.mpr ⟨hu,?_⟩
    rintro _ ⟨e,he,rfl⟩
    have off : Sum.inl e ∈ ext := by
      rintro ⟨x,hx,hit⟩
      exact hit (sub he x hx)
    by_contra hit
    have h : Sum.inl e ∈ support (ext.indicator u) := by
      rw [mem_support,Set.indicator_of_mem off]
      exact hit
    exact inside h ((Set.indicator_of_mem off _).trans (pins _ ⟨e,he,rfl⟩))
  by_cases zero : residual d F u = 0
  · have cand : y-u ∈ candidates := by
      refine ⟨(pinned T D).sub_mem hy pin,?_⟩
      rwa [map_sub,zero,sub_zero]
    have le := least _ cand
    have eq : ext.indicator (y-u) = ext.indicator y - ext.indicator u := by
      funext i
      by_cases h : i ∈ ext <;> simp [h]
    rw [eq] at le
    exact ((Set.ncard_lt_ncard (smaller nz inside)).not_ge le).elim
  by_contra strict
  exact (Set.ncard_lt_ncard (show support (ext.indicator u) ⊂ support (ext.indicator y)
    from ⟨inside,strict⟩)).not_ge (least u ⟨pin,zero⟩)

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Splitting the signals when one copy is released

Deleting one of two equal copies must allow a mismatch. Pinning the
exterior to the support of a mismatching lift then leaves at most one
nonzero signal. The same argument applies to its sum with the original lift.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function
open scoped Classical

namespace SignalSplit

variable {K X D J : Type} {B : Space K} {q : Bits K →ₗ[ZMod 2] Bits X}
    {h : Bits K →ₗ[ZMod 2] Bits D} {p : D → J} {v x : Bits K}
    {z t : Bits J} {d e : D}

theorem line_light {U : Space J} (gen : Generated U) (mem : z ∈ U)
    (line : ∀ t ∈ U, t = 0 ∨ t = z) : wt z ≤ 2 := by
  by_contra large
  have bot : Submodule.span (ZMod 2) (light U) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro t ⟨ht,small⟩
    exact (line t ht).resolve_right fun e ↦ large (e ▸ small)
  have zero : z = 0 := bot (gen mem)
  simp [zero,wt] at large

theorem equal (test : Testbed B q h p) (hx : x ∈ B) (hv : v ∈ B)
    (eq : q x = q v) : h x = h v := by
  have zero := test.zero _ (B.sub_mem hx hv) (by rw [map_sub,eq,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

theorem smaller (test : Testbed B q h p) (iso : Isolated B q h p v z)
    (ne : d ≠ e) (same : p d = p e) (hx : x ∈ B) (sub : support (q x) ⊆ support (q v))
    (mis : ∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) :
    ¬ support (q v) ⊆ support (q x) := by
  intro rev
  have he := equal test hx iso.mem (bits_equal (Set.Subset.antisymm sub rev))
  have eq : h x d = h x e := by rw [he,iso.read,iso.read,same]
  rw [mis,mis,same,Pi.single_eq_same,Pi.single_eq_of_ne ne.symm] at eq
  exact one_ne_zero (add_left_cancel eq)

theorem both {A : Set X} {y : Bits K} (hx : support (q x) ⊆ A)
    (hy : support (q y) ⊆ A) : support (q (x+y)) ⊆ A := by
  rw [map_add]
  exact (support_add _ _).trans (Set.union_subset hx hy)

theorem omit_copy (d : D) : {d}ᶜ ≠ (Set.univ : Set D) := by
  intro eq
  have hd : d ∈ ({d}ᶜ : Set D) := eq.symm ▸ Set.mem_univ _
  exact hd rfl

theorem classify (agree : ∀ a ∈ ({d}ᶜ : Set D), h x a = t (p a)) :
    (∀ a, h x a = t (p a)) ∨
    (∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) := by
  by_cases ok : h x d = t (p d)
  · left
    intro a
    by_cases eq : a = d
    · exact eq.symm ▸ ok
    exact agree a eq
  right
  intro a
  by_cases eq : a = d
  · subst a
    rw [Pi.single_eq_same]
    exact (by decide : ∀ u w : ZMod 2, u ≠ w → u = w + 1) _ _ ok
  rw [Pi.single_eq_of_ne eq,add_zero]
  exact agree a eq

theorem mismatch (test : Testbed B q h p) (iso : Isolated B q h p v z) (d : D) :
    ∃ x ∈ B, support (q x) ⊆ support (q v) ∧
      ∃ t : Bits J, ∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a := by
  by_contra none
  have gen := test.fewer (support (q v)) _ (omit_copy d)
  have small : wt z ≤ 2 := by
    refine line_light gen ⟨v,iso.mem,Set.Subset.refl _,fun a _ ↦ iso.read a⟩ ?_
    rintro t ⟨x,hx,sub,agree⟩
    have exact_read := (classify agree).resolve_right fun mis ↦ none ⟨x,hx,sub,t,mis⟩
    rcases iso.line _ hx sub _ exact_read with zero|eq
    · left
      funext j
      obtain ⟨a,rfl⟩ := test.onto j
      rw [← exact_read,test.zero _ hx zero]
      rfl
    right
    funext j
    obtain ⟨a,rfl⟩ := test.onto j
    rw [← exact_read,equal test hx iso.mem eq,iso.read]
  exact (Nat.not_succ_le_self 2) (iso.heavy.trans small)

end SignalSplit

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # The two light signals of a repeated copy -/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function SignalSplit
open scoped Classical

namespace SignalSplit

variable {K X D J : Type} {B : Space K} {q : Bits K →ₗ[ZMod 2] Bits X}
    {h : Bits K →ₗ[ZMod 2] Bits D} {p : D → J} {v x : Bits K}
    {z t : Bits J} {d e : D}

theorem light_of_mismatch (test : Testbed B q h p) (iso : Isolated B q h p v z)
    (ne : d ≠ e) (same : p d = p e) (hx : x ∈ B) (sub : support (q x) ⊆ support (q v))
    (mis : ∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) : wt t ≤ 2 := by
  have trivial (u) (hu : u ∈ B) (inside : support (q u) ⊆ support (q x))
      (w : Bits J) (read : ∀ a, h u a = w (p a)) : w = 0 := by
    have zero : q u = 0 := by
      refine (iso.line u hu (inside.trans sub) w read).resolve_right fun eq ↦ ?_
      exact smaller test iso ne same hx sub mis (eq ▸ inside)
    funext j
    obtain ⟨a,rfl⟩ := test.onto j
    rw [← read,test.zero _ hu zero]
    rfl
  refine line_light (test.fewer (support (q x)) _ (omit_copy d))
    ⟨x,hx,Set.Subset.refl _,?_⟩ ?_
  · intro a ha
    rw [mis,Pi.single_eq_of_ne (show a ≠ d from ha),add_zero]
  rintro w ⟨u,hu,inside,agree⟩
  rcases classify agree with full | other
  · exact .inl (trivial _ hu inside _ full)
  right
  have eq : w + t = 0 := by
    refine trivial _ (B.add_mem hu hx) (both inside (Set.Subset.refl _)) _ ?_
    intro a
    rw [map_add,Pi.add_apply,other,mis,add_add_add_comm,double_zero,add_zero,Pi.add_apply]
  exact funext fun i ↦ sum_zero.mp (congrFun eq i)

end SignalSplit

theorem splitCopy :
    open Finset Matrix Module Binary Block in
    ∀ {K X D J : Type} [Fintype K] [Fintype X] [Fintype D] [Fintype J]
      (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X) (h : Bits K →ₗ[ZMod 2] Bits D)
      (p : D → J) (v : Bits K) (z : Bits J), Testbed B q h p →
      Isolated B q h p v z → ∀ d e, d ≠ e → p d = p e →
      ∃ x ∈ B, support (q x) ⊆ support (q v) ∧ ∃ t : Bits J,
        (∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) ∧ wt t ≤ 2 ∧ wt (z+t) ≤ 2 := by
  intro K X D J _ _ _ _ B q h p v z test iso d e ne same
  obtain ⟨x,hx,sub,t,mis⟩ := mismatch test iso d
  refine ⟨x,hx,sub,t,mis,light_of_mismatch test iso ne same hx sub mis,?_⟩
  refine light_of_mismatch test iso ne same (B.add_mem iso.mem hx)
    (both (Set.Subset.refl _) sub) ?_
  intro a
  rw [map_add,Pi.add_apply,iso.read,mis,Pi.add_apply,add_assoc]

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Excluding a third nonzero residual

After exchanging a proper subset, the complementary reading is the
sum of its parity and a full code coordinate. Swaps and nesting would
force the parity alone, contradicting full support of the code.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Block Function
open scoped Classical

variable {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    {T L : Rel E M} {s r : ℕ} {g : M → I} {C : Space I}
    {i k : I} {e u : E} {F H : Set M}

private theorem impossible (even : EvenMarks T) (mx : Maximum T s r)
    (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (lit : Literal L g u k H) (ne : F.Nonempty) (sub : F ⊂ H)
    (read : ∀ x ∈ L, x (.inl e) = codeMap E g x i + parity F (marks E M x)) : False := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,out⟩ := Set.not_subset.mp sub.2
  obtain ⟨c,hc,miss⟩ := Set.not_subset.mp lit.1.2.2
  have ga : g a = k := lit.1.2.1 (sub.1 ha)
  have swaps (m) (hm : m ∈ fiber g k) :
      ∃ x ∈ L, marks E M x = pair a m ∧ codeMap E g x = 0 ∧
        x (.inl e) = parity F (pair a m) := by
    have same := ga.trans (show g m = k from hm).symm
    obtain ⟨x,hx,eq⟩ := grp.swap all same
    have zero : codeMap E g x = 0 := by
      change collapse g (marks E M x) = 0
      rw [eq,collapse_pair,same,self_pair]
    exact ⟨x,hx,eq,zero,by rw [read _ hx,zero,eq,Pi.zero_apply,zero_add]⟩
  rcases readLaws T L s r g C e even mx grp all with pure|⟨l,N,litN⟩
  · obtain ⟨x,hx,_,zero,val⟩ := swaps b (lit.1.2.1 hb)
    exact out (parity_pair_zero.mp (val.symm.trans (pure x hx zero)) |>.mp ha)
  have compare (m) (hm : m ∈ fiber g k) : (a ∈ N ↔ m ∈ N) ↔ m ∈ F := by
    obtain ⟨x,hx,eq,_,val⟩ := swaps m hm
    rw [litN.2 x hx,eq] at val
    rw [← parity_pair_zero,val,parity_pair_zero]
    simp [ha]
  have an : a ∈ N := by
    by_contra hn
    have bn : b ∈ N := by
      have h := compare b (lit.1.2.1 hb)
      tauto
    have cn : c ∈ N := by
      have h := compare c hc
      have no : c ∉ F := fun h ↦ miss (sub.1 h)
      tauto
    rcases proper.nested even mx grp all lit litN with h|h|h
    · exact hn (h (sub.1 ha))
    · exact miss (h cn)
    exact Set.disjoint_left.mp h hb bn
  have lk : l = k := (show g a = l from litN.1.2.1 an).symm.trans ga
  subst l
  have eq : N = F := Set.Subset.antisymm
    (fun m hm ↦ (compare m (litN.1.2.1 hm)).mp (iff_of_true an hm))
    (fun m hm ↦ ((compare m (lit.1.2.1 (sub.1 hm))).mpr hm).mp an)
  choose f act inv using grp.cover
  obtain ⟨w,hw,nz⟩ := grp.full i
  rw [← Representatives.onto grp (show Reps L g f from ⟨act,inv⟩)] at hw
  obtain ⟨x,hx,rfl⟩ := hw
  have mem := (mem_restricted.mp hx).1
  have both := read x mem
  rw [litN.2 x mem,eq] at both
  exact nz (add_right_cancel (both.symm.trans (zero_add _).symm))

theorem noTriple :
    open Finset Matrix Module Binary in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
      (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
      active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
      ∀ (e u : E) (k : I) (G : Set M), i ≠ k → Literal L g e i (fiber g i \ F) →
      Literal L g u k G → residual e (fiber g i \ F) y = 1 → residual u G y = 0 := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all more lit hit e u k G ne comp old eh
  by_contra uh
  obtain ⟨j,grp',all'⟩ := exchange T L s r g C y d i F even mx grp all more lit hit
  have dis : Disjoint F G := Set.disjoint_left.mpr fun m hf hg ↦
    ne ((show g m = i from lit.1.2.1 hf).symm.trans (old.1.2.1 hg))
  obtain ⟨a,ha⟩ := lit.1.1
  obtain ⟨b,hb⟩ := old.1.1
  have out : b ∉ F := Set.disjoint_right.mp dis hb
  have diff : G ≠ fiber g i \ F := by
    intro h
    have hi : b ∈ fiber g i := (show b ∈ fiber g i \ F from h ▸ hb).1
    exact ne ((show g b = i from hi).symm.trans (old.1.2.1 hb))
  have updated := update T L s r g C y d i F even mx grp all more lit hit j grp' all'
    u G ⟨old.2,.inr ⟨k,old.1⟩⟩ diff
  have union : changeSet G F (residual u G y) = G ∪ F := by
    rw [changeSet,ite_eq_right uh]
    ext m
    change (m ∈ G ∧ m ∉ F ∨ m ∈ F ∧ m ∉ G) ↔ (m ∈ G ∨ m ∈ F)
    exact ⟨fun h ↦ h.imp And.left And.left,fun h ↦ h.imp
      (fun hg ↦ ⟨hg,Set.disjoint_right.mp dis hg⟩) (fun hf ↦ ⟨hf,Set.disjoint_left.mp dis hf⟩)⟩
  rw [union] at updated
  have ha' : a ∈ G ∪ F := .inr ha
  have hb' : b ∈ G ∪ F := .inl hb
  obtain ⟨read,empty|⟨l,proper⟩⟩ := updated
  · exact (Set.nonempty_iff_ne_empty.mp ⟨a,ha'⟩) empty
  have jl : j = l := by
    have h : transfer g F j a = l := proper.2.1 ha'
    simpa [transfer,ha] using h
  have kl : k = l := by
    have h : transfer g F j b = l := proper.2.1 hb'
    simpa [transfer,out,show g b = k from old.1.2.1 hb] using h
  subst l
  subst j
  have fiber_eq : fiber (transfer g F k) i = fiber g i \ F := by
    ext m
    by_cases h : m ∈ F <;> simp [fiber,transfer,h,ne.symm]
  have changed := comp.2.pivot lit.2 hit
  refine impossible (i := i) (e := e) even mx grp' all'
    (show Literal (pivot L y d) (transfer g F k) u k (G ∪ F) from ⟨proper,read⟩)
    lit.1.1 ⟨Set.subset_union_right,fun h ↦ out (h hb')⟩ ?_
  intro x hx
  rw [changed _ hx,parity_change,eh,mul_one,← fiber_eq]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Pinning one coordinate in an extension by fresh marks

After pinning the unwanted old marks, every remaining word can be
adjusted uniquely along the new direction to vanish at the chosen
coordinate. The resulting map preserves all old mark readings.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations.FreshGraph

open Block Function Wing
open scoped Classical

variable {E M : Type} {T L : Rel E M} {y : Bits (E ⊕ M)} {j : E ⊕ M}

def adjust (y : Bits (E ⊕ M)) (j : E ⊕ M) :
    Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.id - (LinearMap.proj j).smulRight y

theorem apply (x : Bits (E ⊕ M)) (i : E ⊕ M) :
    adjust y j x i = x i - x j * y i := rfl

theorem old (van : ∀ a ∈ active L, y (.inr a) = 0)
    (x : Bits (E ⊕ M)) {a : M} (ha : a ∈ active L) :
    adjust y j x (.inr a) = x (.inr a) := by
  rw [apply,van _ ha,mul_zero,sub_zero]

theorem sectioned (more : OneMore T L y) (van : ∀ a ∈ active L, y (.inr a) = 0)
    (yj : y j = 1) (D : Set M) :
    Section T ((restricted L D).map (adjust y j)) := by
  let P : Set (E ⊕ M) := insert j (Sum.inr '' (active L \ D))
  suffices (restricted L D).map (adjust y j) = center (bump L y) P by
    rw [this]
    exact more.2.2.pin _
  ext w
  rw [mem_center_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,sub⟩ := mem_restricted.mp hx
    refine ⟨(bump L y).sub_mem (mem_bump.mpr (.inl mem))
      ((bump L y).smul_mem (x j) (bump_mem _ _)),?_⟩
    rintro i (rfl|⟨a,⟨ha,out⟩,rfl⟩)
    · simp [apply,yj]
    rw [old van _ ha]
    exact by_contra fun ne ↦ out (@sub a ne)
  rintro ⟨hw,pin⟩
  have zero := pin j (Set.mem_insert ..)
  have eq : adjust y j w = w := by ext i; simp [apply,zero]
  obtain ⟨x,hx,same⟩ : ∃ x ∈ L, adjust y j x = w := by
    rcases mem_bump.mp hw with h|⟨x,hx,rfl⟩
    · exact ⟨w,h,eq⟩
    have killed : adjust y j y = 0 := by ext i; simp [apply,yj]
    rw [map_add,killed,zero_add] at eq
    exact ⟨x,hx,eq⟩
  refine ⟨x,mem_restricted.mpr ⟨hx,?_⟩,same⟩
  intro a ha
  by_contra out
  have hit : a ∈ active L := ⟨x,hx,ha⟩
  apply ha
  exact (old (j := j) van x hit).symm.trans ((congrFun same _).trans
    (pin _ (.inr ⟨a,⟨hit,out⟩,rfl⟩)))

end GroupOptimization.DeltaModularIP.Shared.Relations.FreshGraph

end

/-! # Two new marks require a lift vanishing on the old support

A representative section detecting an old coordinate would give,
after adjusting along the lift, a clean section of unchanged rank
with a strictly larger set of active marks.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function Module
open scoped Classical

namespace FreshGraph

variable {E M : Type} [Fintype E] [Fintype M] {L H : Rel E M}
    {y : Bits (E ⊕ M)} {j : E ⊕ M}

theorem data (sub : H ≤ L) (clean : Clean H) (van : ∀ a ∈ active L, y (.inr a) = 0)
    (j : E ⊕ M) :
    Clean (H.map (adjust y j)) ∧
    finrank (ZMod 2) (H.map (adjust y j)) = finrank (ZMod 2) H := by
  have lower (x : Bits (E ⊕ M)) (hx : x ∈ H) (nx : x ≠ 0) :
      4 ≤ wt (marks E M (adjust y j x)) := by
    apply (clean x hx nx).trans
    refine Set.ncard_le_ncard ?_
    intro a ha
    change adjust y j x (.inr a) ≠ 0
    rw [old van _ (show a ∈ active L from ⟨x,sub hx,ha⟩)]
    exact ha
  constructor
  · rintro _ ⟨x,hx,rfl⟩ nz
    exact lower x hx (fun eq ↦ nz (by rw [eq,map_zero]))
  have inj : Injective ((adjust y j).domRestrict H) := by
    apply (injective_iff_map_eq_zero _).2
    intro x h
    apply Subtype.ext
    by_contra nx
    have bad := lower x.val x.property nx
    change adjust y j x.val = 0 at h
    simp [h,wt] at bad
  have rank := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_domRestrict] at rank

omit [Fintype E] [Fintype M] in
theorem larger (sub : H ≤ L) (van : ∀ a ∈ active L, y (.inr a) = 0)
    {a : M} (ha : a ∉ active L) (ya : y (.inr a) ≠ 0) (hit : j ∈ live H) :
    active H ⊂ active (H.map (adjust y j)) := by
  constructor
  · rintro b ⟨x,hx,nz⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [old van _ (show b ∈ active L from ⟨x,sub hx,nz⟩)]
    exact nz
  obtain ⟨x,hx,nz⟩ := hit
  have zero : x (.inr a) = 0 := by_contra fun ne ↦ ha ⟨x,sub hx,ne⟩
  intro back
  obtain ⟨z,hz,ne⟩ := @back a ⟨_,⟨x,hx,rfl⟩,by simp [apply,zero,nz,ya]⟩
  exact ha ⟨z,sub hz,ne⟩

end FreshGraph

theorem twoNew :
    open Finset Matrix Binary Block in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M))
      (a b : M), Maximum T s r → Grouped T L s r g C → OneMore T L y →
      a ∉ active L → b ∉ active L → a ≠ b → marks E M y = pair a b →
      ∀ j ∈ live L, y j = 0 := by
  intro E M I _ _ _ T L s r g C y a b mx grp more ha hb ab eq j hj
  by_contra nonzero
  have yj : y j = 1 := ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) _).resolve_left nonzero
  have van : ∀ i ∈ active L, y (.inr i) = 0 := by
    intro i hi
    by_contra hn
    have h : i ∈ support (marks E M y) := hn
    rw [eq,mem_pair] at h
    exact h.elim (fun e ↦ ha (e.1 ▸ hi)) (fun e ↦ hb (e.1 ▸ hi))
  have ya : a ∈ support (marks E M y) := by rw [eq,mem_pair]; exact .inl ⟨rfl,ab⟩
  obtain ⟨f,rep,hit⟩ := coverSupport T L s r g C grp j hj
  obtain ⟨_,clean,rank,active_eq,_⟩ := representatives T L s r g C grp f rep
  have sub : restricted L (Set.range f) ≤ L := fun _ h ↦ (mem_restricted.mp h).1
  obtain ⟨ok,same⟩ := FreshGraph.data sub clean van j
  have le := (mx.2 _ (FreshGraph.sectioned more van yj _) ok).2 (same.trans rank)
  have lt := Set.ncard_lt_ncard (FreshGraph.larger sub van ha ya hit)
  rw [active_eq,Set.ncard_range_of_injective rep.inj,Nat.card_eq_fintype_card,grp.count] at lt
  exact lt.not_ge le

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # Restricting the marked coordinates to a supporting set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Prune

open Module Function Finset Block Wing
open scoped Classical

variable {E M : Type} {T L : Rel E M} {D : Set M}

def name (E : Type) (D : Set M) : E ⊕ D → E ⊕ M := Sum.map id Subtype.val

def cut (E : Type) (D : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ D) :=
  LinearMap.funLeft _ _ (name E D)

def prune (T : Rel E M) (D : Set M) := T.map (cut E D)

def pad (D : Set M) : Bits D →ₗ[ZMod 2] Bits M :=
  LinearMap.pi fun m ↦ if h : m ∈ D then LinearMap.proj ⟨m,h⟩ else 0

def expand (E : Type) (D : Set M) : Bits (E ⊕ D) →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.pi (Sum.elim (fun e ↦ LinearMap.proj (.inl e))
    (fun m ↦ (LinearMap.proj m).comp ((pad D).comp (marks E D))))

theorem pad_mem (z : Bits D) (i : D) : pad D z i.val = z i := by
  change (if h : i.val ∈ D then (LinearMap.proj ⟨i.val,h⟩ : Bits D →ₗ[ZMod 2] ZMod 2)
    else 0) z = _
  rw [dite_eq_left i.property]
  rfl

theorem pad_out (z : Bits D) {m : M} (h : m ∉ D) : pad D z m = 0 := by
  change (if k : m ∈ D then (LinearMap.proj ⟨m,k⟩ : Bits D →ₗ[ZMod 2] ZMod 2)
    else 0) z = _
  rw [dite_eq_right h]
  rfl

theorem pad_support (z : Bits D) :
    support (pad D z) = Subtype.val '' support z := by
  ext m
  constructor
  · intro h
    have hm : m ∈ D := by_contra fun hn ↦ h (pad_out z hn)
    exact ⟨⟨m,hm⟩,fun e ↦ h ((pad_mem z ⟨m,hm⟩).trans e),rfl⟩
  rintro ⟨i,h,rfl⟩
  exact fun e ↦ h ((pad_mem z i).symm.trans e)

theorem pad_weight (z : Bits D) : wt (pad D z) = wt z := by
  rw [wt,pad_support,Set.ncard_image_of_injective _ Subtype.val_injective]
  rfl

theorem outside (sub : active T ⊆ D) {x} (hx : x ∈ T) {m} (hm : m ∉ D) :
    x (.inr m) = 0 := by
  by_contra ne
  exact hm (sub ⟨x,hx,ne⟩)

theorem invert (sub : active T ⊆ D) {x} (hx : x ∈ T) : expand E D (cut E D x) = x := by
  funext i
  rcases i with e|m
  · rfl
  change pad D (marks E D (cut E D x)) m = _
  by_cases hm : m ∈ D
  · exact pad_mem _ ⟨m,hm⟩
  rw [pad_out _ hm,outside sub hx hm]

theorem recover (sub : active T ⊆ D) {x} (hx : x ∈ T) :
    pad D (marks E D (cut E D x)) = marks E M x :=
  congrArg (marks E M) (invert sub hx)

theorem inj (sub : active T ⊆ D) {x y} (hx : x ∈ T) (hy : y ∈ T)
    (eq : cut E D x = cut E D y) : x = y :=
  (invert sub hx).symm.trans ((congrArg _ eq).trans (invert sub hy))

theorem reach (T : Rel E M) (D : Set M) : active (prune T D) = Subtype.val ⁻¹' active T := by
  ext i
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,h⟩
  rintro ⟨x,hx,h⟩
  exact ⟨_,⟨x,hx,rfl⟩,h⟩

theorem count (sub : active T ⊆ D) :
    (active (prune T D)).ncard = (active T).ncard := by
  rw [reach,← Set.ncard_image_of_injective ((Subtype.val : D → M) ⁻¹' active T) Subtype.val_injective,
    Set.image_preimage_eq_of_subset]
  exact fun m h ↦ ⟨⟨m,sub h⟩,rfl⟩

theorem subset (le : L ≤ T) (sub : active T ⊆ D) : active L ⊆ D := by
  rintro _ ⟨x,hx,hn⟩
  exact sub ⟨x,le hx,hn⟩

theorem rank [Fintype E] [Fintype M] (sub : active T ⊆ D) :
    finrank (ZMod 2) (prune T D) = finrank (ZMod 2) T := by
  have f : Injective ((cut E D).comp T.subtype) :=
    fun x y h ↦ Subtype.ext (inj sub x.property y.property h)
  have h := LinearMap.finrank_range_of_inj f
  rwa [LinearMap.range_comp,Submodule.range_subtype] at h

end GroupOptimization.DeltaModularIP.Shared.Relations.Prune

end

/-! # Transport of sections and their maximum ranks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations.Prune

open Module Function Finset Block Wing
open scoped Classical

variable {E M : Type} {T L : Rel E M} {D : Set M}

theorem center_eq (sub : active T ⊆ D) (S : Set (E ⊕ M)) :
    prune (center T S) D = center (prune T D) (name E D ⁻¹' S) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ht,pin⟩ := mem_center_iff.mp hx
    exact mem_center_iff.mpr ⟨⟨x,ht,rfl⟩,fun i hi ↦ pin (name E D i) hi⟩
  intro hz
  obtain ⟨⟨x,hx,rfl⟩,pin⟩ := mem_center_iff.mp hz
  refine ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩
  rintro (e|m) hi
  · exact pin (.inl e) hi
  by_cases hm : m ∈ D
  · exact pin (.inr ⟨m,hm⟩) hi
  exact outside sub hx hm

theorem sectioned (sub : active T ⊆ D) (sec : Section T L) :
    Section (prune T D) (prune L D) := by
  obtain ⟨S,rfl⟩ := sec
  exact ⟨_,center_eq sub S⟩

theorem section_preimage (sub : active T ⊆ D) {U} (sec : Section (prune T D) U) :
    ∃ L, Section T L ∧ prune L D = U := by
  obtain ⟨S,rfl⟩ := sec
  have hin : Injective (name E D) := by
    rintro (a|a) (b|b) <;> simp [name,Subtype.ext_iff]
  exact ⟨_,⟨name E D '' S,rfl⟩,by rw [center_eq sub,Set.preimage_image_eq _ hin]⟩

theorem clean (sub : active T ⊆ D) : Clean (prune T D) ↔ Clean T := by
  constructor
  · intro h x hx nz
    have ne : cut E D x ≠ 0 := by
      intro eq
      exact nz (inj sub hx T.zero_mem (eq.trans (map_zero _).symm))
    rw [← recover sub hx,pad_weight]
    exact h _ ⟨x,hx,rfl⟩ ne
  rintro h _ ⟨x,hx,rfl⟩ nz
  have ne : x ≠ 0 := fun eq ↦ nz (by rw [eq,map_zero])
  rw [← pad_weight,recover sub hx]
  exact h x hx ne

theorem maximum [Fintype E] [Fintype M] {s r : ℕ} (sub : active T ⊆ D) (h : Maximum T s r) :
    Maximum (prune T D) s r := by
  obtain ⟨L,sec,cl,hr,ha⟩ := h.1
  have inL := subset sec.le sub
  refine ⟨⟨_,sectioned sub sec,(clean inL).mpr cl,(rank inL).trans hr,
    (Prune.count inL).trans ha⟩,?_⟩
  intro U secU clU
  obtain ⟨V,secV,rfl⟩ := section_preimage sub secU
  have inV := subset secV.le sub
  rw [rank inV,Prune.count inV]
  exact h.2 V secV ((clean inV).mp clU)

end GroupOptimization.DeltaModularIP.Shared.Relations.Prune

end

/-! # Maximizing clean sections by rank and then by active marks -/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Block Module
open scoped Classical

theorem maximum {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) :
    ∃ s r, Maximum T s r := by
  let F := univ.filter fun S : Set (E ⊕ M) ↦ Clean (center T S)
  have ne : F.Nonempty := by
    refine ⟨Set.univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x hx nonzero
    exact (nonzero (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Set.mem_univ _⟩)).elim
  let rank := fun S ↦ finrank (ZMod 2) (center T S)
  obtain ⟨I,hI,top⟩ := F.exists_max_image rank ne
  let G := F.filter fun S ↦ rank S = rank I
  have gne : G.Nonempty := ⟨I,mem_filter.mpr ⟨hI,rfl⟩⟩
  obtain ⟨J,hJ,best⟩ := G.exists_max_image (fun S ↦ (active (center T S)).ncard) gne
  obtain ⟨mem,eq⟩ := mem_filter.mp hJ
  refine ⟨rank I,_,⟨center T J,⟨J,rfl⟩,(mem_filter.mp mem).2,eq,rfl⟩,?_⟩
  rintro _ ⟨S,rfl⟩ clean
  have hs : S ∈ F := mem_filter.mpr ⟨mem_univ _,clean⟩
  exact ⟨top S hs,fun h ↦ best S (mem_filter.mpr ⟨hs,h⟩)⟩

end GroupOptimization.DeltaModularIP.Shared.Relations
