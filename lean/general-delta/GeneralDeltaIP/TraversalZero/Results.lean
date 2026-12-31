import GeneralDeltaChallenges.TraversalWidth

/-! # A carrier cannot cross an edge at two consecutive cuts of order zero -/

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Relations
open scoped Classical

variable {E V : Type} {a b : E → V} {L P : Set (Set V)} {X : Set E} {e : E}
    {A B : Set V}

/-- A potential distinguishing two levels must change across the new edge. -/
private theorem changes (cmp : CompareOn) (mesh : Mesh a b L P)
    (left : carrier a b (insert e X) L ∅) (right : carrier a b Xᶜ L ∅)
    (ha : A ∈ L) (hb : B ∈ L)
    (w : Bits V) (one : ∀ v ∈ A, w v = 1) (zero : ∀ v ∈ B, w v = 0)
    (old : resolves a b X Xᶜ ∅) (fresh : e ∉ X) : w (a e) ≠ w (b e) := by
  intro same
  obtain ⟨x,hx,y,hy,sum⟩ := old w
  have eq (v : V) : x v + y v = w v := sum v (Set.notMem_empty _)
  have xe : x (a e) = x (b e) := by
    rw [← eq,← eq,hy e fresh] at same
    exact add_right_cancel same
  have full : x ∈ resting a b (insert e X) := by
    rintro f (rfl | hf)
    · exact xe
    exact hx f hf
  obtain ⟨u,cu⟩ := left
  obtain ⟨v,cv⟩ := right
  have value (S : Set V) (hs : S ∈ L) (r : ZMod 2) (hr : ∀ i ∈ S, w i = r) :
      x u + y v = r := by
    obtain ⟨i,hi,ti⟩ := cu S hs (Set.disjoint_empty _)
    obtain ⟨j,hj,tj⟩ := cv S hs (Set.disjoint_empty _)
    have agree := cmp a b X Xᶜ S (Set.union_compl_self X) (mesh.across S hs)
      x hx y hy 0 (fun _ _ ↦ rfl) (fun _ ↦ r) (fun _ _ ↦ rfl)
      (fun k hk ↦ (eq k).trans ((hr k hk).trans (zero_add r).symm)) i hi j hj
    have ij : x i = x j := by simpa using agree
    rw [ti x full,tj y hy,ij,eq,hr j hj]
  exact one_ne_zero ((value A ha 1 one).symm.trans (value B hb 0 zero))

private theorem const_off (h : Bits V) (same : ∀ f, f ≠ e → h (a f) = h (b f))
    (tied : whole a b A) (off : a e ∈ A → b e ∈ A → False) :
    ∀ i ∈ A, ∀ j ∈ A, h i = h j := by
  apply tied h
  rintro i hi j hj ⟨f,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact same f (by rintro rfl; exact off hi hj)
  exact (same f (by rintro rfl; exact off hj hi)).symm

theorem zeroStep_of_compare (pick : CleanTwo) (cmp : CompareOn) : ZeroStep := by
  intro E V _ a b L P X e mesh nl np fresh old new right left
  obtain ⟨A,ha,B,hb,_,_,ab⟩ := pick L ∅ mesh.left (by simpa)
  have dis := mesh.left ha hb ab
  have crosses (S T : Set V) (hs : S ∈ L) (ht : T ∈ L) (apart : Disjoint S T) :
      (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S) := by
    have diff := changes cmp mesh left right hs ht (S.indicator 1)
      (fun i hi ↦ Set.indicator_of_mem hi _)
      (fun i hi ↦ Set.indicator_of_notMem (Set.disjoint_right.mp apart hi) _) old fresh
    by_cases l : a e ∈ S <;> by_cases r : b e ∈ S <;> simp [l,r] at diff ⊢
  have ca := crosses A B ha hb dis
  have cb := crosses B A hb ha dis.symm
  obtain ⟨C,hc,D,hd,_,_,cd⟩ := pick P ∅ mesh.right (by simpa)
  obtain ⟨K,hk,miss⟩ : ∃ K ∈ P, a e ∉ K := by
    by_cases h : a e ∈ C
    · exact ⟨D,hd,Set.disjoint_left.mp (mesh.right hc hd cd) h⟩
    exact ⟨C,hc,h⟩
  let w : Bits V := A.indicator 1
  have diff := changes cmp mesh left right ha hb w
    (fun i hi ↦ Set.indicator_of_mem hi _)
    (fun i hi ↦ Set.indicator_of_notMem (Set.disjoint_right.mp dis hi) _) old fresh
  obtain ⟨x,hx,y,hy,xy⟩ := old w
  obtain ⟨x',hx',y',hy',xy'⟩ := new w
  let h := x - x'
  have alt (i : V) : h i = y' i - y i := by
    exact sub_eq_sub_iff_add_eq_add.mpr ((xy i (Set.notMem_empty _)).trans
      ((xy' i (Set.notMem_empty _)).symm.trans (add_comm _ _)))
  have same (f : E) (ne : f ≠ e) : h (a f) = h (b f) := by
    by_cases hf : f ∈ X
    · exact congrArg₂ (· - ·) (hx f hf) (hx' f (Set.mem_insert_of_mem e hf))
    have out : f ∉ insert e X := by simp [ne,hf]
    rw [alt,alt,hy' f out,hy f hf]
  obtain ⟨i,ia,ik⟩ := mesh.cross A ha K hk
  obtain ⟨j,jb,jk⟩ := mesh.cross B hb K hk
  have meet := const_off h same (mesh.along K hk) (fun hit _ ↦ miss hit) i ik j jk
  have la := const_off h same (mesh.across A ha) (by tauto) i ia
  have lb := const_off h same (mesh.across B hb) (by tauto) j jb
  have together : h (a e) = h (b e) := by
    rcases ca with ⟨aA,bA⟩ | ⟨bA,aA⟩
    · have bB := cb.resolve_left fun t ↦ Set.disjoint_left.mp dis aA t.1
      exact (la _ aA).symm.trans (meet.trans (lb _ bB.1))
    have aB := cb.resolve_right fun t ↦ Set.disjoint_left.mp dis bA t.1
    exact (lb _ aB.1).symm.trans (meet.symm.trans (la _ bA))
  change x (a e) - x' (a e) = x (b e) - x' (b e) at together
  rw [hx' e (Set.mem_insert e X)] at together
  apply diff
  rw [← xy _ (Set.notMem_empty _),← xy _ (Set.notMem_empty _),
    sub_left_inj.mp together,hy e fresh]

end GroupOptimization.GeneralDeltaIP.Traversal
