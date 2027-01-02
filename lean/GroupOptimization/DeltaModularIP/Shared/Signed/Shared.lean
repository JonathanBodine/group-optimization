import GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoice
import GroupOptimization.DeltaModularIP.Shared.Signed.Normalize

/-! # The signed path alternative for all terminal sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

theorem packing :
    ∀ {V : Type} [Fintype V] (G : Net V) (T : Set V) (k : ℕ),
      (∃ S : Fin k → Set V, (∀ i, Odd G T (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j))) ∨
      ∃ H : Set V, H.ncard < 2*k ∧ ∀ S, Odd G T S → ¬ Disjoint S H := packing_of_ports Flow.oddPathPacking

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # A second application of odd path packing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem clearToExtra :
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (B : I → Set V)
      (r : I → V) (k : ℕ), Rooted G B r →
      ∀ (S : Fin (4*k) → Set V) (F : Set I),
      (∀ i, Odd G (Set.range r) (S i)) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      2*k+2 ≤ F.ncard → (∀ i, ∀ j ∈ F, Disjoint (S i) (B j)) → Extra G k := by
  intro V I _ _ G C r k root S F odd apart many avoid
  obtain ⟨π,snap,conn⟩ := root.snap F
  let J := G.image π
  let T := r '' F
  rcases packing J T k with pack|⟨H,small,hit⟩
  · refine liftExtra G π k conn (matched J T k ?_ pack)
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
    exact root.complete snap hi hj (fun eq ↦ ne (congrArg r eq))
  have quiet (A) (sub : A ⊆ Hᶜ) : ¬ Odd J (T ∩ Hᶜ) A := by
    rintro ⟨x,hx,y,hy,path⟩
    exact hit A ⟨x,hx.1,y,hy.1,path⟩ (Set.disjoint_left.mpr fun _ h ↦ sub h)
  obtain ⟨B,bd,p,col,clos,bal⟩ := balancedPart J Hᶜ (T ∩ Hᶜ) Set.inter_subset_right quiet
  have size : 1 < (T ∩ Hᶜ).ncard := by
    have eq : T.ncard = F.ncard := Set.ncard_image_of_injective F root.inj
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T H
    have cost := Set.ncard_le_ncard (show T ∩ H ⊆ H from Set.inter_subset_right)
    change 1 < (T \ H).ncard
    omega
  obtain ⟨Z,inc,num⟩ := Set.exists_subset_card_eq (show 2 ≤ (T ∩ Hᶜ).ncard from size)
  obtain ⟨a,b,diff,rfl⟩ := Set.ncard_eq_two.mp num
  have atA := inc (Set.mem_insert a {b})
  have atB := inc (Set.mem_insert_of_mem a (Set.mem_singleton b))
  obtain ⟨j,hj,rfl⟩ := atA.1
  obtain ⟨l,hl,rfl⟩ := atB.1
  have ne : j ≠ l := fun eq ↦ diff (congrArg r eq)
  obtain ⟨i,x,y,path,free,dx,dy⟩ := root.intact S odd apart H small
  have off : S i ⊆ beyond C F :=
    fun _ m t ht ↦ Set.disjoint_left.mp (avoid i t ht) m
  have good (t : I) (mt : r t ∈ S i) (dis : Disjoint (C t) H) :=
    root.zero snap clos bal (show t ∉ F from fun f ↦ off mt t f (root.root t)) dis
      hj hl ne (col.1 atA) (col.1 atB) bd (col.2.1 _ atA)
  obtain ⟨xb,x0⟩ := good x path.left dx
  obtain ⟨yb,y0⟩ := good y path.right dy
  have pth := snap.path path off
  have val := bal.value pth (clos _ xb _ yb _ _ pth (fun _ m ↦ Set.disjoint_left.mp free m))
  rw [x0,y0,zero_add] at val
  exact (one_ne_zero val).elim

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # The signed clique alternative with a prescribed set of roots -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

/-- The roots that remain after a small deletion lie in a set closed
under all simple paths of the remaining signed graph. -/
theorem alternative :
    ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V)
      (C : I → Set V) (r : I → V) (k : ℕ), Rooted G C r →
      10*k + 2 ≤ Fintype.card I → Extra G k ∨
      ∃ H : Set V, H.ncard < 8*k ∧ ∃ B ⊆ Hᶜ, ∃ p, Closed G Hᶜ B ∧ Balanced G B p ∧
        ∀ i, r i ∉ H → r i ∈ B := by
  intro V I _ _ G C r k root enough
  rcases packing G (Set.range r) (4*k) with pack|⟨H,cost,hit⟩
  · obtain ⟨S,F,odd,apart,many,clear⟩ := clearBranches G C r (4*k) root.toModel root.root pack
    exact .inl (clearToExtra G C r k root S F odd apart (by omega) clear)
  right
  have quiet (S) (sub : S ⊆ Hᶜ) : ¬ Odd G (Set.range r ∩ Hᶜ) S := by
    rintro ⟨x,hx,y,hy,path⟩
    exact hit S ⟨x,hx.1,y,hy.1,path⟩ (Set.disjoint_left.mpr fun _ h ↦ sub h)
  obtain ⟨B,bd,p,col,clos,bal⟩ := balancedPart G Hᶜ _ Set.inter_subset_right quiet
  exact ⟨H,by omega,B,bd,p,clos,bal,fun i avoid ↦ col.1 ⟨⟨i,rfl⟩,avoid⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

end

/-! # A common balanced part of all scalar networks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

theorem union_cost [Fintype V] [Fintype I] (X : I → Set V) (d : ℕ)
    (small : ∀ i, (X i).ncard ≤ d) : (⋃ i, X i).ncard ≤ Fintype.card I * d := by
  have count (J : Set I) : (⋃ i ∈ J, X i).ncard ≤ J.ncard * d := by
    induction J, Set.toFinite J using Set.Finite.induction_on with
    | empty => simp
    | @insert i J fresh _ ih =>
      rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm (J.ncard * _)]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small i) ih)
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using count Set.univ

theorem shared :
    ∀ a k m : ℕ, 1 ≤ a → ∃ n : ℕ, ∀ {V : Type} [Fintype V]
      (G : Net V) (H : Fin a → Net V) (C : Fin n → Set V),
      (∀ β, Parallel G (H β)) → Full G C → (∀ β, ¬ Extra (H β) k) →
      ∃ X : Set V, X.ncard ≤ a*(8*k) ∧ ∃ B ⊆ Xᶜ, Closed G Xᶜ B ∧
        (∀ β, ∃ p, Balanced (H β) B p) ∧ m ≤ {i | (C i ∩ B).Nonempty}.ncard := by
  intro a k m ha
  let s := 10*k + 2 + (m + a*(8*k))
  obtain ⟨n,norm⟩ := normalize a s
  refine ⟨n,?_⟩
  intro V _ G H C par full no
  obtain ⟨D,r,p,h,rep⟩ := norm G H C par full
  choose X size B inside q clos bal roots using fun β ↦
    (alternative _ _ _ k (h β) (by rw [Fintype.card_fin]; unfold s; omega)).resolve_left
      (fun e ↦ no β e.unshift)
  let Y := ⋃ β, X β
  let J := ⋂ β, B β
  have cost : Y.ncard ≤ a * (8*k) := by
    simpa using union_cost X (8*k) fun β ↦ (size β).le
  have sub (β) : J ⊆ B β := Set.iInter_subset B β
  have outside : J ⊆ Yᶜ := by
    intro v hv hit
    obtain ⟨β,t⟩ := Set.mem_iUnion.mp hit
    exact inside β (sub β hv) t
  refine ⟨Y,cost,J,outside,?_,?_,?_⟩
  · intro x hx y hy b S path avoid
    apply Set.subset_iInter
    intro β
    have pa := (par β).trans ((H β).parallel_shift (p β))
    exact parallelClosure _ _ pa.symm _ _ (clos β) x (sub β hx) y (sub β hy) _ _ path
      (fun _ mem u ↦ avoid mem (Set.mem_iUnion.mpr ⟨β,u⟩))
  · exact fun β ↦ ⟨_,fun _ u _ v ↦ (bal β).unshift _ (sub β u) _ (sub β v)⟩
  choose i mem part using rep
  have inj : Injective i := by
    intro j l eq
    by_contra ne
    exact Set.disjoint_left.mp ((h ⟨0,ha⟩).apart ne) (part j (mem j)) (part l (eq ▸ mem j))
  have off : (r ⁻¹' Y).ncard ≤ Y.ncard :=
    Set.ncard_le_ncard_of_injOn r (fun _ t ↦ t) (h ⟨0,ha⟩).inj.injOn
  have num := Set.ncard_add_ncard_compl (r ⁻¹' Y)
  rw [Nat.card_fin] at num
  have many : m ≤ (r ⁻¹' Y)ᶜ.ncard := by unfold s at num; omega
  refine many.trans (Set.ncard_le_ncard_of_injOn i ?_ inj.injOn)
  intro j hj
  exact ⟨r j,mem j,Set.mem_iInter.mpr (fun β ↦ roots β _ (fun t ↦ hj (Set.mem_iUnion.mpr ⟨β,t⟩)))⟩

end GroupOptimization.DeltaModularIP.Shared.Signed

end
