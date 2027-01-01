import GeneralDeltaIP.AstraRegular.GClear
import GeneralDeltaIP.AstraRegular.GMark

/-! Group-labelled version of the signed path construction. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

def Net.image (G : Net Γ V) (π : V → I) : Net Γ I where
  adj i j b := i ≠ j ∧ ∃ x y, π x = i ∧ π y = j ∧ G.adj x y b
  ne := fun _ _ _ h ↦ h.1
  symm := by
    rintro i j b ⟨ne,x,y,h,g,k⟩
    exact ⟨ne.symm,y,x,g,h,G.symm k⟩

def Snap (B : I → Set V) (r : I → V) (F : Set I) (π : V → V) : Prop :=
  (∀ i ∈ F, ∀ x ∈ B i, π x = r i) ∧
  (∀ x, (∀ i ∈ F, x ∉ B i) → π x = x)

def Extra (G : Net Γ V) (B : I → Set V) (r : I → V) (k : ℕ) :=
  ∃ (F : Set I) (π : V → V), Snap B r F π ∧
    ∃ S : Fin k → Set V, (∀ i, Odd (G.image π) (r '' F) (S i)) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j))

def ClearToExtra : Prop :=
  ∀ {Γ V I : Type} [AddCommGroup Γ] [Fintype V] [Fintype I] (G : Net Γ V) (B : I → Set V)
    (r : I → V) (k : ℕ), Rooted G B r →
    ∀ (S : Fin (4*k) → Set V) (F : Set I),
    (∀ i, Odd G (Set.range r) (S i)) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
    2*k+2 ≤ F.ncard → (∀ i, ∀ j ∈ F, Disjoint (S i) (B j)) → Extra G B r k

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

def beyond (C : I → Set V) (F : Set I) := {x | ∀ i ∈ F, x ∉ C i}

theorem Rooted.inj (h : Rooted G C r) : Injective r := by
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (h.apart ne) (h.root i) (eq.symm ▸ h.root j)

theorem Rooted.out (h : Rooted G C r) (off : i ∉ F) : C i ⊆ beyond C F :=
  fun _ m j f ↦ Set.disjoint_left.mp (h.apart (show i ≠ j from fun eq ↦ off (eq.symm ▸ f))) m

theorem Rooted.snap (h : Rooted G C r) (F : Set I) :
    ∃ π, Snap C r F π ∧ ∀ v, Connected G.clean (π ⁻¹' {v}) := by
  have one (x : V) : ∃ y, (∀ i ∈ F, x ∈ C i → y = r i) ∧ (x ∈ beyond C F → y = x) := by
    by_cases ex : ∃ i ∈ F, x ∈ C i
    · obtain ⟨i,f,m⟩ := ex
      refine ⟨r i,?_,fun out ↦ (out i f m).elim⟩
      intro j _ n
      by_cases eq : i = j
      · rw [eq]
      exact (Set.disjoint_left.mp (h.apart eq) m n).elim
    exact ⟨x,fun j f m ↦ (ex ⟨j,f,m⟩).elim,fun _ ↦ rfl⟩
  choose π pin stay using one
  refine ⟨π,⟨fun i f x m ↦ pin x i f m,stay⟩,?_⟩
  intro v
  by_cases ex : ∃ i ∈ F, r i = v
  · obtain ⟨i,f,rfl⟩ := ex
    have eq : π ⁻¹' {r i} = C i := by
      apply Set.Subset.antisymm _ (fun x m ↦ pin x i f m)
      intro x hx
      change π x = r i at hx
      by_contra out
      have off : x ∈ beyond C F := by
        intro j u m
        exact out ((h.inj ((pin x j u m).symm.trans hx)) ▸ m)
      rw [stay x off] at hx
      exact out (hx.symm ▸ h.root i)
    rw [eq]
    exact h.tree i
  have unique (x) (m : x ∈ π ⁻¹' {v}) : x = v := by
    have off : x ∈ beyond C F := fun j f t ↦ ex ⟨j,f,(pin x j f t).symm.trans m⟩
    exact (stay x off).symm.trans m
  intro x hx y hy
  rw [← (unique x hx).trans (unique y hy).symm]
  exact Joined.refl hx

theorem Snap.path (snap : Snap C r F π) (p : Path G x y b S) (off : S ⊆ beyond C F) :
    Path (G.image π) x y b S :=
  p.transfer fun _ h _ k _ edge ↦ ⟨G.ne edge,_,_,snap.2 _ (off h),snap.2 _ (off k),edge⟩

theorem Rooted.complete (h : Rooted G C r) (snap : Snap C r F π)
    (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j) : (G.image π).adj (r i) (r j) 0 := by
  obtain ⟨x,hx,y,hy,e⟩ := h.link _ _ ne
  exact ⟨h.inj.ne ne,x,y,snap.1 i hi x hx,snap.1 j hj y hy,e⟩

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem Rooted.through (h : Rooted G C r) (snap : Snap C r F π)
    (hi : i ∉ F) (hj : j ∈ F) (hl : l ∈ F) (ne : j ≠ l) :
    ∃ S ⊆ C i, r i ∈ S ∧ (∃ x ∈ S, (G.image π).adj (r j) x 0) ∧
      Path (G.image π) (r j) (r l) 0 (insert (r j) (insert (r l) S)) := by
  have ij : i ≠ j := fun eq ↦ hi (eq.symm ▸ hj)
  have il : i ≠ l := fun eq ↦ hi (eq.symm ▸ hl)
  obtain ⟨x,y,S,path,sub,hit,⟨a,ha,incoming⟩,b,hb,outgoing⟩ := h.cross i j l ij il ne
  have off := sub.trans (h.out hi)
  have out (t) (ht : t ∈ F) : r t ∉ S := fun m ↦ off m t ht (h.root t)
  have start : (G.image π).adj (r j) x 0 :=
    ⟨fun eq ↦ out j hj (eq.symm ▸ path.left),a,x,snap.1 _ hj _ ha,snap.2 x (off path.left),incoming⟩
  have endEdge : (G.image π).adj y (r l) 0 :=
    ⟨fun eq ↦ out l hl (eq ▸ path.right),y,b,snap.2 y (off path.right),snap.1 _ hl _ hb,outgoing⟩
  have middle := snap.path path off
  have last := (Path.step ((G.image π).symm endEdge) (out l hl) middle.reverse).reverse
  have dis : r j ∉ insert (r l) S := fun m ↦ m.elim (h.inj.ne ne) (out _ hj)
  exact ⟨S,sub,hit,⟨x,path.left,start⟩,by simpa using Path.step start dis last⟩

theorem Balanced.value {p : V → Γ} (bal : Balanced G B p)
    (path : Path G x y b S) (sub : S ⊆ B) : b = p y - p x :=
  (show Path (G.fixed p) x y b S from path.transfer
    fun _ a _ c _ edge ↦ ⟨edge,bal _ (sub a) _ (sub c) _ edge⟩).fixed

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem Rooted.zero {H : Set V} {p : V → Γ}
    (h : Rooted G C r) (snap : Snap C r F π)
    (clos : Closed (G.image π) Hᶜ B) (bal : Balanced (G.image π) B p)
    (hi : i ∉ F) (dis : Disjoint (C i) H) (hj : j ∈ F) (hl : l ∈ F)
    (ne : j ≠ l) (jb : r j ∈ B) (lb : r l ∈ B)
    (bd : B ⊆ Hᶜ) (nz : p (r j) = 0) : r i ∈ B ∧ p (r i) = 0 := by
  have sub : C i ⊆ Hᶜ := fun _ m ↦ Set.disjoint_left.mp dis m
  obtain ⟨S,sc,hit,⟨x,hx,start⟩,way⟩ := h.through snap hi hj hl ne
  have ss : S ⊆ B := (Set.subset_insert _ _).trans <| (Set.subset_insert _ _).trans <|
    clos _ jb _ lb _ _ way (Set.insert_subset (bd jb) (Set.insert_subset (bd lb) (sc.trans sub)))
  have ib := ss hit
  have xb := ss hx
  have px := bal _ jb _ xb _ start
  rw [nz,sub_zero] at px
  obtain ⟨a,R,rc,path⟩ := h.tree i _ (sc hx) _ (h.root i)
  have moved := snap.path (path.sub (H := G) (fun _ _ _ edge ↦ edge.1)) (rc.trans (h.out hi))
  have value := bal.value moved (clos _ xb _ ib _ _ moved (rc.trans sub))
  rw [path.clean_gain,← px,sub_zero] at value
  exact ⟨ib,value.symm⟩

open scoped Classical

variable {I V : Type}

theorem touched [Fintype I] [Fintype V] (C : I → Set V)
    (apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (H : Set V) :
    {i | ¬ Disjoint (C i) H}.ncard ≤ H.ncard := by
  let T := {i | ¬ Disjoint (C i) H}
  have hit (i : T) : ∃ v : H, v.val ∈ C i.val := by
    obtain ⟨v,hv,mem⟩ := Set.not_disjoint_iff.mp i.property
    exact ⟨⟨v,mem⟩,hv⟩
  choose f inside using hit
  have inj : Function.Injective f := by
    intro i j same
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (inside i) (same.symm ▸ inside j)
  simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using
    Fintype.card_le_of_injective f inj

theorem Rooted.intact {C : I → Set V} {r : I → V} [Fintype V] {G : Net Γ V} {k : ℕ}
    (h : Rooted G C r) (S : Fin (4*k) → Set V)
    (odd : ∀ i, Odd G (Set.range r) (S i))
    (apart : Pairwise (fun i j ↦ Disjoint (S i) (S j))) (H : Set V) (few : H.ncard < 2*k) :
    ∃ i x y b, b ≠ 0 ∧ Path G (r x) (r y) b (S i) ∧ Disjoint (S i) H ∧
      Disjoint (C x) H ∧ Disjoint (C y) H := by
  have ends (i) : ∃ x y b, b ≠ 0 ∧ Path G (r x) (r y) b (S i) := by
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,p⟩ := odd i
    exact ⟨x,y,p⟩
  choose x y d ne path using ends
  let B (i) := C (x i) ∪ C (y i)
  have separate : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j ne
    have dis (u v) (hu : r u ∈ S i) (hv : r v ∈ S j) : Disjoint (C u) (C v) :=
      h.apart fun eq ↦ Set.disjoint_left.mp (apart ne) hu (eq.symm ▸ hv)
    have left := dis _ _ (path i).left (path j).left
    have right := dis _ _ (path i).right (path j).right
    exact Disjoint.sup_left (Disjoint.sup_right left (dis _ _ (path i).left (path j).right))
      (Disjoint.sup_right (dis _ _ (path i).right (path j).left) right)
  have good : ∃ i, Disjoint (S i) H ∧ Disjoint (B i) H := by
    by_contra none
    have cover : (Set.univ : Set (Fin (4*k))) ⊆
        {i | ¬ Disjoint (S i) H} ∪ {i | ¬ Disjoint (B i) H} := by
      intro i _
      by_cases clean : Disjoint (S i) H
      · exact .inr fun clear ↦ none ⟨i,clean,clear⟩
      exact .inl clean
    have bound := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (touched S apart H) (touched B separate H)))
    rw [Set.ncard_univ,Nat.card_fin] at bound
    omega
  obtain ⟨i,clean,clear⟩ := good
  exact ⟨i,x i,y i,d i,ne i,path i,clean,clear.mono_left Set.subset_union_left,
    clear.mono_left Set.subset_union_right⟩

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

variable {C : I → Set V} {r : I → V} {F : Set I} {π : V → V} {i j l : I}

theorem clearToExtra : ClearToExtra := by
  intro Γ V I _ _ _ G C r k root S F odd apart many avoid
  obtain ⟨π,snap,conn⟩ := root.snap F
  let J := G.image π
  let T := r '' F
  rcases packing J T k with pack|⟨H,small,hit⟩
  · exact ⟨F,π,snap,pack⟩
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
  obtain ⟨i,x,y,b,nonzero,path,free,dx,dy⟩ := root.intact S odd apart H small
  have off : S i ⊆ beyond C F :=
    fun _ m t ht ↦ Set.disjoint_left.mp (avoid i t ht) m
  have good (t : I) (mt : r t ∈ S i) (dis : Disjoint (C t) H) :=
    root.zero snap clos bal (show t ∉ F from fun f ↦ off mt t f (root.root t)) dis
      hj hl ne (col.1 atA) (col.1 atB) bd (col.2.1 _ atA)
  obtain ⟨xb,x0⟩ := good x path.left dx
  obtain ⟨yb,y0⟩ := good y path.right dy
  have pth := snap.path path off
  have val := bal.value pth (clos _ xb _ yb _ _ pth (fun _ m ↦ Set.disjoint_left.mp free m))
  rw [x0,y0,sub_zero] at val
  exact (nonzero val).elim

open Finset Function
open scoped Classical

open Finset Function
open scoped Classical

variable {Γ V I : Type} [AddCommGroup Γ] {G H : Net Γ V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : Γ} {w : Cost Γ V} {d e k n : ℕ}

/-- The roots that remain after a small deletion lie in a set closed
under all simple paths of the remaining group-labelled graph. -/
def Alternative : Prop :=
  ∀ {Γ V I : Type} [AddCommGroup Γ] [Fintype V] [Fintype I] (G : Net Γ V)
    (C : I → Set V) (r : I → V) (k : ℕ), Rooted G C r →
    10*k + 2 ≤ Fintype.card I → Extra G C r k ∨
    ∃ H : Set V, H.ncard < 8*k ∧ ∃ B ⊆ Hᶜ, ∃ p, Closed G Hᶜ B ∧ Balanced G B p ∧
      ∀ i, r i ∉ H → r i ∈ B

theorem alternative : Alternative := by
  intro Γ V I _ _ _ G C r k root enough
  rcases packing G (Set.range r) (4*k) with pack|⟨H,cost,hit⟩
  · obtain ⟨S,F,odd,apart,many,clear⟩ := clearBranches G C r (4*k) root.toModel root.root pack
    exact .inl (clearToExtra G C r k root S F odd apart (by omega) clear)
  right
  have quiet (S) (sub : S ⊆ Hᶜ) : ¬ Odd G (Set.range r ∩ Hᶜ) S := by
    rintro ⟨x,hx,y,hy,path⟩
    exact hit S ⟨x,hx.1,y,hy.1,path⟩ (Set.disjoint_left.mpr fun _ h ↦ sub h)
  obtain ⟨B,bd,p,col,clos,bal⟩ := balancedPart G Hᶜ _ Set.inter_subset_right quiet
  exact ⟨H,by omega,B,bd,p,clos,bal,fun i avoid ↦ col.1 ⟨⟨i,rfl⟩,avoid⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
