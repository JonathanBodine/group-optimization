import GeneralDeltaChallenges.CliquePoleWires
import GeneralDeltaIP.CliqueInner.Basic
import GeneralDeltaIP.CliqueArmPattern.Edges

/-! # Contracting the centers of a full star model -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Signed

namespace PoleWires

open ArmPattern (base)

variable {M E V : Type} {T : E → Set M} {L : V → Set (M ⊕ E)}
    {r : V → M} {b : E → M}

theorem unique {G : Net (M ⊕ E)} (full : Full G L)
    {j k : V} {x : M ⊕ E} (hx : x ∈ L j) (hy : x ∈ L k) : j = k := by
  by_contra ne
  exact Set.disjoint_left.mp (full.2.1 ne) hx hy

theorem roots [Nonempty M] (full : Full (stars T) L)
    (root : ∀ j, Sum.inl (r j) ∈ L j) (i : E) :
    ∃ v, ((T i).Nonempty → v ∈ T i) ∧ ∀ j, Sum.inr i ∈ L j → Sum.inl v ∈ L j := by
  by_cases used : ∃ j, Sum.inr i ∈ L j
  · obtain ⟨j,hit⟩ := used
    obtain ⟨_,_,sub,path⟩ := full.2.2.1 j _ hit _ (root j)
    obtain ⟨v,hv,mem⟩ := Interior.contact path Sum.inr_ne_inl
    exact ⟨v,fun _ ↦ hv,fun _ h ↦ unique full hit h ▸ sub mem⟩
  have vac (v : M) : ∀ j, Sum.inr i ∈ L j → Sum.inl v ∈ L j :=
    fun j h ↦ (used ⟨j,h⟩).elim
  by_cases live : (T i).Nonempty
  · exact ⟨live.choose,fun _ ↦ live.choose_spec,vac _⟩
  exact ⟨Classical.arbitrary M,fun h ↦ (live h).elim,vac _⟩

def Internal (T : E → Set M) (b : E → M) (L : V → Set (M ⊕ E)) :=
  {z : Wire T b | ∃ j, Sum.inl z.source ∈ L j ∧ Sum.inl z.target ∈ L j}

theorem wire {x y : M ⊕ E} {a : ZMod 2} (adj : (stars T).adj x y a)
    (ne : base b x ≠ base b y) :
    ∃ z : Wire T b, (z.source = base b x ∧ z.target = base b y) ∨
      (z.target = base b x ∧ z.source = base b y) := by
  rcases x with v|i <;> rcases y with w|j
  · exact False.elim adj
  · exact ⟨⟨(j,v),adj.1,ne⟩,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(i,w),adj.1,ne.symm⟩,.inl ⟨rfl,rfl⟩⟩
  exact False.elim adj

theorem along (inside : ∀ j, ∀ x ∈ L j, Sum.inl (base b x) ∈ L j)
    {p : Bits M} (same : ∀ z ∈ Internal T b L, p z.source = p z.target)
    {j : V} {x y : M ⊕ E} {a : ZMod 2} {S : Set (M ⊕ E)}
    {d : ℕ} {c : Cost (M ⊕ E)}
    (path : Trip (stars T) c x y a S d) (sub : S ⊆ L j) : p (base b x) = p (base b y) := by
  induction path with
  | nil => rfl
  | @step x u y _ _ _ _ adj _ tail ih =>
    obtain ⟨hx,rest⟩ := Set.insert_subset_iff.mp sub
    refine Eq.trans ?_ (ih rest)
    by_cases eq : base b x = base b u
    · rw [eq]
    have ax := inside j x hx
    have au := inside j u (rest tail.left)
    obtain ⟨z,⟨l,r⟩|⟨l,r⟩⟩ := wire adj eq
    · have h := same z ⟨j,l.symm ▸ ax,r.symm ▸ au⟩
      rwa [l,r] at h
    have h := same z ⟨j,r.symm ▸ au,l.symm ▸ ax⟩
    rw [l,r] at h
    exact h.symm

theorem crossing (full : Full (stars T) L)
    (inside : ∀ j, ∀ x ∈ L j, Sum.inl (base b x) ∈ L j) (e : Arc V) :
    ∃ z : Wire T b, Between Wire.source Wire.target
      (Sum.inl ⁻¹' L e.val.1) (Sum.inl ⁻¹' L e.val.2) z := by
  obtain ⟨_,x,hx,y,hy,adj⟩ := full.2.2.2 _ _ e.property
  have ax := inside _ x hx
  have ay := inside _ y hy
  have ne : base b x ≠ base b y := by
    intro eq
    rw [eq] at ax
    exact e.property (unique full ax ay)
  obtain ⟨z,⟨l,r⟩|⟨l,r⟩⟩ := wire adj ne
  · exact ⟨z,.inl ⟨l.symm ▸ ax,r.symm ▸ ay⟩⟩
  exact ⟨z,.inr ⟨l.symm ▸ ax,r.symm ▸ ay⟩⟩

end PoleWires

open PoleWires in
theorem modelWires : ModelWires := by
  intro M E V _ T L r full root
  choose b spec using roots full root
  have inside : ∀ j, ∀ x ∈ L j, Sum.inl (ArmPattern.base b x) ∈ L j := by
    rintro j (v|i) mem
    · exact mem
    exact (spec i).2 j mem
  choose c cross using crossing full inside
  have constant (p : Bits M) (same : ∀ z ∈ Internal T b L, p z.source = p z.target)
      (j : V) (x : M) (hx : Sum.inl x ∈ L j) : p x = p (r j) := by
    obtain ⟨_,_,sub,path⟩ := full.2.2.1 j _ hx _ (root j)
    exact along inside same path sub
  refine ⟨b,fun i ↦ (spec i).1,Internal T b L,c,fun p ↦ ⟨constant p,?_⟩,?_⟩
  · rintro h z ⟨j,hx,hy⟩
    exact (h j _ hx).trans (h j _ hy).symm
  intro p same e
  have eq := constant p same
  rcases cross e with ⟨l,r⟩|⟨l,r⟩
  · exact congrArg₂ (· + ·) (eq _ _ l) (eq _ _ r)
  rw [add_comm]
  exact congrArg₂ (· + ·) (eq _ _ l) (eq _ _ r)

end GroupOptimization.GeneralDeltaIP.Clique
