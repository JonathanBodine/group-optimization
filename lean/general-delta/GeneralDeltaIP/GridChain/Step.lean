import GeneralDeltaChallenges.GridPrefix
import GeneralDeltaIP.TangleClosure.Cut

/-! # Extending a tight cut by a single element

Take a smallest proper tight extension. Intersect a paired cut with
this extension and take the union with the starting cut. Both resulting
cuts are tight. By minimality they must be the two ends of the interval.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Chain

open Binary Relations
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T A B : Set E} {k : ℕ}

theorem uncross (con : Connects U S T k) (ha : Tight U S T k A) (hb : Tight U S T k B) :
    Tight U S T k (A ∪ B) ∧ Tight U S T k (A ∩ B) := by
  have su := ha.1.trans (Set.subset_union_left (t := B))
  have si := Set.subset_inter ha.1 hb.1
  have du : Disjoint (A ∪ B) T := Set.disjoint_union_left.mpr ⟨ha.2.1,hb.2.1⟩
  have di : Disjoint (A ∩ B) T := ha.2.1.mono_left Set.inter_subset_left
  have low := con _ su du
  have low' := con _ si di
  have sum := cutOrder_submodular U A B
  rw [ha.2.2,hb.2.2] at sum
  exact ⟨⟨su,du,by omega⟩,⟨si,di,by omega⟩⟩

theorem start (con : Connects U S T k) (ne : (S ∪ T)ᶜ.Nonempty)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) : Tight U S T k S := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨X,_,tight,_⟩ := pairs x hx
  let F := {B | Tight U S T k B}
  obtain ⟨A,ha,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,tight⟩
  change Tight U S T k A at ha
  have sub : A ⊆ S := by
    intro e he
    by_contra no
    have out : e ∉ S ∪ T := fun h ↦ h.elim no (Set.disjoint_left.mp ha.2.1 he)
    obtain ⟨B,miss,hb,_⟩ := pairs e out
    have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least (A ∩ B) (uncross con ha hb).2)
    exact miss (eq.symm.subset he).2
  exact Set.Subset.antisymm sub ha.1 ▸ ha

theorem advance (con : Connects U S T k) (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e)
    (ha : Tight U S T k A) (ne : (A ∪ T)ᶜ.Nonempty) :
    ∃ e ∉ A ∪ T, Tight U S T k (insert e A) := by
  have out (e) (he : e ∉ A ∪ T) : e ∉ S ∪ T :=
    fun h ↦ he (h.imp_left (fun hx ↦ ha.1 hx))
  let F := {B : Set E | Tight U S T k B ∧ A ⊆ B ∧ ¬ B ⊆ A}
  have some : F.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨X,_,_,endX⟩ := pairs x (out x hx)
    exact ⟨_,(uncross con ha endX).1,Set.subset_union_left,
      fun sub ↦ hx (.inl (sub (.inr (Set.mem_insert _ _))))⟩
  obtain ⟨B,⟨hb,ab,strict⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite some
  obtain ⟨e,eb,ea⟩ := Set.not_subset.mp strict
  have ext : e ∉ A ∪ T := fun h ↦ h.elim ea (Set.disjoint_left.mp hb.2.1 eb)
  obtain ⟨C,off,hc,plus⟩ := pairs e (out e ext)
  have before : B ∩ C ⊆ A := by
    by_contra no
    have mem : A ∪ (B ∩ C) ∈ F :=
      ⟨(uncross con ha (uncross con hb hc).2).1,Set.subset_union_left,
        fun sub ↦ no (Set.subset_union_right.trans sub)⟩
    have eq := Set.eq_of_subset_of_ncard_le
      (Set.union_subset ab Set.inter_subset_left) (least _ mem)
    exact off (((eq.symm.subset eb).resolve_left ea).2)
  have after : A ∪ (B ∩ insert e C) = insert e A := by
    apply Set.Subset.antisymm
    · rintro x (xa|⟨xb,hx|xc⟩)
      · exact .inr xa
      · exact .inl hx
      exact .inr (before ⟨xb,xc⟩)
    exact Set.insert_subset (.inr ⟨eb,.inl rfl⟩) Set.subset_union_left
  exact ⟨e,ext,after ▸ (uncross con ha (uncross con hb plus).2).1⟩

end GroupOptimization.GeneralDeltaIP.Grid.Chain
