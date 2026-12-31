import GeneralDeltaIP.GroupExchange.Update

/-! # Excluding a third nonzero residual

After exchanging a proper subset, the complementary reading is the
sum of its parity and a full code coordinate. Swaps and nesting would
force the parity alone, contradicting full support of the code.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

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

theorem noTriple : NoTriple := by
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

end GroupOptimization.GeneralDeltaIP.Relations
