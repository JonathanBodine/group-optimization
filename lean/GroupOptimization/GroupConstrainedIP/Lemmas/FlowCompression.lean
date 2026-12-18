import GroupOptimization.GroupConstrainedIP.Lemmas.FlowTest

/-!
# Compressing a packing at one table

Paper II, Lemma 9.4. There is no digon or triangle case split.
Distinct tails and distinct heads imply that the zero trace is
coordinatewise between the next transfer and the sum of all
earlier ones. Interpolation at zero then absorbs the transfer,
preserving its label sum modulo the reserved subgroup.
-/

namespace GroupOptimization.GroupConstrainedIP.Decoding

open Graphic Finset Ports ResiduePatterns

structure Turn (G : Type*) where
  src : Fin 3
  dst : Fin 3
  h : G
  c : ℚ

namespace Turn

variable {G ι : Type}

def q (x : Turn G) : Triple := unitNet x.src x.dst

def blank [Zero G] : Turn G := ⟨0,0,0,0⟩

variable {f : ι → Turn G} {S : Finset ι} {b : ι}

theorem between (hs : ∀ i ∈ S, (f i).src ≠ (f b).src)
    (ht : ∀ i ∈ S, (f i).dst ≠ (f b).dst) :
    Between (f b).q (∑ i ∈ S, (f i).q) 0 := by
  intro v
  simp only [Finset.sum_apply,Pi.zero_apply]
  constructor
  · by_cases h : (f b).src = v
    · subst v
      apply min_le_of_right_le
      refine sum_nonpos fun i hi ↦ ?_
      simp [q,unitNet,hs i hi]
      split <;> omega
    · apply min_le_of_left_le
      simp [q,unitNet,h]
      split <;> omega
  · by_cases h : (f b).dst = v
    · subst v
      apply le_max_of_le_right
      refine sum_nonneg fun i hi ↦ ?_
      simp [q,unitNet,ht i hi]
      split <;> omega
    · apply le_max_of_le_left
      simp [q,unitNet,h]
      split <;> omega

theorem bound {a : ℚ} (ha : 0 < a) (hc : ∀ i ∈ S, (f i).c < a)
    (hs : Set.InjOn (fun i ↦ (f i).src) (S : Set ι)) :
    ∑ i ∈ S, (f i).c < 3*a := by
  have he : S.card ≤ 3 := by
    rw [← card_image_of_injOn hs]
    simpa using card_le_univ (S.image fun i ↦ (f i).src)
  rcases S.eq_empty_or_nonempty with h | h
  · simp only [h,sum_empty]
    positivity
  refine (sum_lt_sum_of_nonempty h hc).trans_le ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) ha.le

variable [AddCommGroup G] {T : Table G} {H : AddSubgroup G} {a : ℚ}

theorem compress [Fintype G] (hp : Table.Splitting T) (hz : T.offers 0 0 0)
    (hn : ∀ ⦃q h c⦄, T.offers q h c → 0 ≤ c)
    (hm : ∀ ⦃h c⦄, T.offers 0 h c → c < 3*a → h ∈ H)
    (ha : 0 < a) (hr : ∀ i ∈ S, T.offers (f i).q (f i).h (f i).c)
    (hc : ∀ i ∈ S, (f i).c < a)
    (hs : Set.InjOn (fun i ↦ (f i).src) (S : Set ι))
    (ht : Set.InjOn (fun i ↦ (f i).dst) (S : Set ι)) :
    ∃ h c, T.offers (∑ i ∈ S, (f i).q) h c ∧
      (∑ i ∈ S, (f i).h) - h ∈ H ∧ c ≤ ∑ i ∈ S, (f i).c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simpa,by simp,by simp⟩
  | @insert b S hb ih =>
    have he := bound ha hc hs
    have sub : (S : Set ι) ⊆ (↑(insert b S) : Set ι) := subset_insert ..

    obtain ⟨h,c,hu,hh,hc'⟩ := ih (fun i hi ↦ hr i (sub hi)) (fun i hi ↦ hc i (sub hi))
      (hs.mono sub) (ht.mono sub)
    have hq : Between (f b).q (∑ i ∈ S, (f i).q) 0 := by
      apply between
      · exact fun i hi h ↦ hb ((hs (sub hi) (mem_insert_self b S) h) ▸ hi)
      · exact fun i hi h ↦ hb ((ht (sub hi) (mem_insert_self b S) h) ▸ hi)
    obtain ⟨v,w,p,t,heq,hv,hw,hle⟩ := ((splittingAndInterpolation T).2 hp).2.1
      _ _ _ _ _ _ (hr b (mem_insert_self ..)) hu 0 (T.lattice hz.mem)
      (fun i ↦ (hq i).1) (fun i ↦ (hq i).2)
    rw [sub_zero] at hw
    simp only [sum_insert hb] at he ⊢
    have lp := hn hv
    have lt := hn hw
    refine ⟨w,t,hw,?_,by linarith⟩
    have hm' := hm hv (by linarith)
    have hsum : (f b).h + (∑ i ∈ S, (f i).h) - w = v + ((∑ i ∈ S, (f i).h) - h) := by
      rw [show v = (f b).h + h - w from eq_sub_of_add_eq heq]
      abel
    rw [hsum]
    exact H.add_mem hm' hh

end Turn
end GroupOptimization.GroupConstrainedIP.Decoding

/-!
# Arc accounting in a vertex-disjoint packing

Represent the unrolled arc list by a set. Distinct vertices imply
distinct tails and heads, including any padded loops. This keeps
parallel arcs distinct throughout the accounting.
-/

namespace GroupOptimization.GroupConstrainedIP.Decoding.Packed

open Graphic GainGraphs Finset Toll FlowCycles

variable {V E G : Type} {D : GainMultidigraph V E G}

private theorem distinct (Z : CyclePacking D) (f : E → V)
    (h : ∀ C : SimpleCycle D, (C.arcs.map D.src).Perm (C.arcs.map f)) :
    ((uses Z).map f).Nodup := by
  classical
  rw [uses,List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun C _ ↦ (h C).nodup_iff.mp C.nodupVerts,?_⟩
  apply Z.disjoint.imp
  intro C C' hd v hv hv'
  apply disjoint_left.mp hd
  · exact List.mem_toFinset.mpr ((h C).mem_iff.mpr hv)
  · exact List.mem_toFinset.mpr ((h C').mem_iff.mpr hv')

variable [DecidableEq E] (Z : CyclePacking D)

def selected := (uses Z).toFinset

theorem tails : Set.InjOn D.src (selected Z : Set E) :=
  fun _ ha _ hb ↦ List.inj_on_of_nodup_map (distinct Z _ fun _ ↦ .refl _)
    (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

theorem heads : Set.InjOn D.dst (selected Z : Set E) :=
  fun _ ha _ hb ↦ List.inj_on_of_nodup_map (distinct Z _ ends_perm)
    (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

variable [AddCommGroup G]

omit [AddCommGroup G] in
theorem unroll {A : Type*} [AddCommMonoid A] (f : E → A) :
    ∑ i ∈ selected Z, f i = ((uses Z).map f).sum :=
  List.sum_toFinset f (List.Nodup.of_map _ (distinct Z D.src fun _ ↦ .refl _))

omit [AddCommGroup G] in
theorem balance [DecidableEq V] : ∑ i ∈ selected Z, unitArc D i = 0 := by
  rw [unroll,uses]
  induction Z.cycles with
  | nil => rfl
  | cons C cs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,cycle_net,ih,zero_add]

theorem labels : ∑ i ∈ selected Z, D.gain i = Z.totalGain := by
  rw [unroll,uses,CyclePacking.totalGain]
  induction Z.cycles with
  | nil => rfl
  | cons C cs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    rfl

end GroupOptimization.GroupConstrainedIP.Decoding.Packed
