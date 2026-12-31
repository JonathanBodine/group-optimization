import GeneralDeltaChallenges.RelationSignals
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Isolating a heavy signal on minimal exterior support

If a consistent word uses a proper nonempty part of this support, its
binary difference with the chosen word also uses a proper part. Both
signals would lie in the span of light words, contradicting the choice.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function
open scoped Classical

namespace SignalLine

variable {K X D J : Type} {B : Space K} {q : Bits K →ₗ[ZMod 2] Bits X}
    {h : Bits K →ₗ[ZMod 2] Bits D} {p : D → J} {v : Bits K} {z : Bits J}

theorem smaller {u w : Bits X} (sub : support w ⊆ support u) (nz : w ≠ 0) :
    support (u-w) ⊂ support u := by
  constructor
  · intro i hi zero
    have off : w i = 0 := by_contra fun hw ↦ sub hw zero
    exact hi (sub_eq_zero.mpr (zero.trans off.symm))
  intro rev
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have hu : u i ≠ 0 := sub hi
  exact rev hu (sub_eq_zero.mpr ((nz_one hu).trans (nz_one hi).symm))

theorem elementary (test : Testbed B q h p) (iso : Isolated B q h p v z)
    (inj : Injective p) : Pair.Elementary (B.map q) (q v) := by
  refine ⟨⟨v,iso.mem,rfl⟩,?_,?_⟩
  · intro zero
    have hz : z = 0 := by
      funext j
      obtain ⟨d,rfl⟩ := test.onto j
      exact (iso.read d).symm.trans (congrFun (test.zero v iso.mem zero) d)
    have heavy := iso.heavy
    simp [wt,hz] at heavy
  rintro _ ⟨x,hx,rfl⟩ nz sub
  have eq := iso.line x hx sub (extend p (h x) 0)
    (fun d ↦ (inj.extend_apply _ _ d).symm)
  rw [eq.resolve_left nz]

end SignalLine

theorem isolate : Isolate := by
  intro K X D J _ _ _ _ B q h p _ fail
  let U := signals B q h p Set.univ Set.univ
  let W := Submodule.span (ZMod 2) (light U)
  let bad := {v : Bits K | v ∈ B ∧ ∃ z : Bits J, (∀ d, h v d = z (p d)) ∧ z ∉ W}
  have start : bad.Nonempty := by
    by_contra empty
    apply fail
    rintro z ⟨v,hv,_,read⟩
    exact by_contra fun nz ↦ empty ⟨v,hv,z,fun d ↦ read d (Set.mem_univ _),nz⟩
  obtain ⟨v,⟨hv,z,read,notmem⟩,least⟩ :=
    Set.exists_min_image bad (fun u ↦ wt (q u)) (Set.toFinite _) start
  have good (x) (hx : x ∈ B) (t : Bits J) (eq : ∀ d, h x d = t (p d))
      (strict : support (q x) ⊂ support (q v)) : t ∈ W := by
    by_contra nt
    exact (Set.ncard_lt_ncard strict).not_ge (least x ⟨hx,t,eq,nt⟩)
  refine ⟨v,z,hv,read,?_,?_⟩
  · by_contra! small
    have mem : z ∈ U := ⟨v,hv,Set.subset_univ _,fun d _ ↦ read d⟩
    exact notmem (Submodule.subset_span ⟨mem,by omega⟩)
  intro x hx sub t eq
  by_cases zero : q x = 0
  · exact .inl zero
  right
  by_contra ne
  have ht := good x hx t eq ⟨sub,fun rev ↦ ne (bits_equal (Set.Subset.antisymm sub rev))⟩
  have ht' := good (v-x) (B.sub_mem hv hx) (z-t)
    (fun d ↦ by rw [map_sub,Pi.sub_apply,read,eq]; rfl)
    (by rw [map_sub]; exact SignalLine.smaller sub zero)
  exact notmem (sub_add_cancel z t ▸ W.add_mem ht' ht)

theorem obstruction_of_single (single : SingleCopies) : ListObstruction := by
  intro K X D J _ _ _ _ B q h p test even fail
  obtain ⟨v,z,iso⟩ := isolate B q h p test fail
  obtain ⟨inj,all⟩ := single B q h p v z test iso even
  refine ⟨?_,v,iso.mem,SignalLine.elementary test iso inj,fun d ↦
    (iso.read d).trans (nz_one (all _))⟩
  have large := iso.heavy.trans (Set.ncard_le_ncard (Set.subset_univ (support z)))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at large
  obtain ⟨m,hm⟩ := even
  omega

end GroupOptimization.GeneralDeltaIP.Relations
