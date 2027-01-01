import GeneralDeltaIP.Paper3.KpGainBase
import GeneralDeltaIP.SignedAlt.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical


variable {V I : Type} {A G : Net V} {C : I → Set V} {r : I → V}

def Packed (A G : Net V) (C : I → Set V) (r : I → V) (k : ℕ) : Prop :=
  ∃ F π, Snap C r F π ∧ (∀ x, Signed.Connected A.clean (π ⁻¹' {x})) ∧
    ∃ S : Fin k → Set V, (∀ i, Odd (G.image π) (r '' F) (S i)) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j))

def Hit (G : Net V) (r : I → V) (cost : ℕ) : Prop :=
  ∃ H : Set V, H.ncard < cost ∧ ∃ B ⊆ Hᶜ, ∃ p, Closed G Hᶜ B ∧ Balanced G B p ∧
    ∀ i, r i ∉ H → r i ∈ B

/-- Keep the contracted paths before lifting. The contraction is clean in
the smaller network A, where all coordinates vanish simultaneously. -/
theorem contract [Fintype V] [Fintype I] (base : Rooted A C r) (sub : A.Sub G)
    (k : ℕ) (enough : 10*k + 2 ≤ Fintype.card I) : Packed A G C r k ∨ Hit G r (8*k) := by
  have root := base.sub sub
  rcases packing G (Set.range r) (4*k) with pack|⟨H,cost,hit⟩
  · obtain ⟨S,F,odd,apart,many,clear⟩ := clearBranches G C r (4*k) root.toModel root.root pack
    have many' : 2*k+2 ≤ F.ncard := by omega
    left
    obtain ⟨π,snap,conn⟩ := base.snap F
    let J := G.image π
    let T := r '' F
    rcases packing J T k with pack|⟨H,small,hit⟩
    · exact ⟨F,π,snap,conn,pack⟩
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
      fun _ m t ht ↦ Set.disjoint_left.mp (clear i t ht) m
    have good (t : I) (mt : r t ∈ S i) (dis : Disjoint (C t) H) :=
      root.zero snap clos bal (show t ∉ F from fun f ↦ off mt t f (root.root t)) dis
        hj hl ne (col.1 atA) (col.1 atB) bd (col.2.1 _ atA)
    obtain ⟨xb,x0⟩ := good x path.left dx
    obtain ⟨yb,y0⟩ := good y path.right dy
    have pth := snap.path path off
    have val := bal.value pth (clos _ xb _ yb _ _ pth (fun _ m ↦ Set.disjoint_left.mp free m))
    rw [x0,y0,zero_add] at val
    exact (one_ne_zero val).elim
  right
  have quiet (S) (sub : S ⊆ Hᶜ) : ¬ Odd G (Set.range r ∩ Hᶜ) S := by
    rintro ⟨x,hx,y,hy,path⟩
    exact hit S ⟨x,hx.1,y,hy.1,path⟩ (Set.disjoint_left.mpr fun _ h ↦ sub h)
  obtain ⟨B,bd,p,col,clos,bal⟩ := balancedPart G Hᶜ _ Set.inter_subset_right quiet
  exact ⟨H,by omega,B,bd,p,clos,bal,fun i avoid ↦ col.1 ⟨⟨i,rfl⟩,avoid⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
