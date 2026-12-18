import GroupOptimization.BorderRank.Corner
import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Descent
import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Decode
import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Fill
import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Project
import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Trim
import GroupOptimization.GroupConstrainedIP.Lemmas.CharacterSums

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

/-- Claim 7.A (Bordered relation). Fix a missing gain ρ in the proof of Theorem 7.1.
For every pair of terminal lists, allowing repetitions, and every character-independent
C, the character-weighted sum of the bordered determinants in (7.1) vanishes. -/
theorem borderedRelation :
    ∀ (D : GainMultidigraph V E G) (A B : Finset V) (ρ : G), 2 ≤ Fintype.card G →
      Wall.Missing D A B ρ → ∀ k ≤ Fintype.card G - 1, ∀ (I : Fin k → A) (J : Fin k → B)
        (C : Mat (FunctionFieldOfGraph V E) k k),
        (∑ χ : AddChar G ℂ, algebraMap ℂ (FunctionFieldOfGraph V E) (χ (-ρ)) *
          (Ψ D χ).det * (C - (linkageMatrix D A B χ).submatrix I J).det) = 0 := by
  intro D A B ρ _ h
  exact Borders.relation D A B ρ h

/-- Claim 7.B (Rank bound). With ρ missing as in the proof of Theorem 7.1, some
nontrivial character gives rank at most d − 2. -/
theorem rankBound :
    ∀ (D : GainMultidigraph V E G) (A B : Finset V) (ρ : G), 2 ≤ Fintype.card G →
      Wall.Missing D A B ρ → ∃ χ : AddChar G ℂ, χ ≠ 1 ∧
        (linkageMatrix D A B 1 - linkageMatrix D A B χ).rank ≤ Fintype.card G - 2 := by
  intro D A B ρ hd h
  obtain ⟨χ,hχ,hr⟩ := Wall.BorderRank.rank_of_corner (linkageMatrix D A B)
    (fun χ ↦ algebraMap ℂ (FunctionFieldOfGraph V E) (χ (-ρ)) * (Ψ D χ).det)
    (mul_ne_zero (by simp) (Borders.nonsingular D 1))
    (borderedRelation D A B ρ hd h _ le_rfl)
  exact ⟨χ,hχ,by omega⟩

/-- Section 7.2. Reach in both directions while avoiding X. -/
def SameComponent (D : GainMultidigraph V E Unit) (X : Finset V) (u v : V) :=
  ∀ a b, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
    ∃ W : Walk D, W.start = a ∧ W.finish = b ∧ W.Avoids X

/-- Section 7.2. The intersecting bramble and order threshold of Theorem 7.2. -/
def Bramble (D : GainMultidigraph V E Unit) (B : Finset (Finset V)) (s : ℕ) :=
  BrambleWall.IsIntersectingBramble D B ∧ BrambleWall.HittingNumberGe B s

/-- Lemma 7.3 (Location). Use the threshold wc supplied by Theorem 7.2 for this width
and length. There is a cycle for which, after every deletion of fewer than N vertices X,
each cluster has an input in Comp(X), the component containing the surviving bramble. -/
theorem location :
    ∀ (N w l wc : ℕ), 1 ≤ N → 3*N ≤ w → 2 ≤ l →
      (∀ (V E : Type) [Fintype V] [Fintype E] (D : GainMultidigraph V E Unit) B,
        Bramble D B wc → HasCycle D (whole V E) w l) →
      ∀ (D : GainMultidigraph V E Unit) B, Bramble D B (N*wc) →
        ∃ C : WellLinkedCycle D w l, C.Trimmed ∧
          ∀ X : Finset V, X.card < N → ∀ i, ∃ v ∈ (C.cluster i).I,
            ∃ U ∈ B, Disjoint U X ∧ ∃ u ∈ U, SameComponent D X u v := by
  intro N w l wc hn hw hl construct D B hB
  have hk : 1 ≤ wc := by
    by_contra! he
    let Z : GainMultidigraph Empty Empty Unit := ⟨⟨Empty.elim,Empty.elim⟩,fun _ ↦ ()⟩
    obtain ⟨C,_⟩ := construct Empty Empty Z ∅ ⟨by simp [BrambleWall.IsIntersectingBramble],
      fun X _ ↦ by omega⟩
    have size := (C.cluster ⟨0,C.pos⟩).size.1
    have := Finset.card_le_univ (C.cluster ⟨0,C.pos⟩).I
    rw [Fintype.card_empty] at this
    omega
  obtain ⟨Q,P,F,hq,hp,hf,ht⟩ := Location.parts (Location.bramble_to hB.1) (s := N) (k := wc) hB.2 hn hk
  letI : DecidableEq ↥P := fun a b ↦ Classical.propDecidable (a=b)
  let H := (RootedWall.quotientDigraph D.digraph P).val
  have br : Bramble (Location.named H) F wc := by
    refine ⟨Location.bramble_from ?_,?_⟩
    · rw [Location.recoverGraph]
      convert hf using 1
    · change BrambleWall.SimpleHittingNumberGe F wc
      convert ht using 1
  obtain ⟨C,_⟩ := construct P (Location.Arcs H) _ F br
  obtain ⟨π,hπ,mem⟩ := Location.presentation hp
  obtain ⟨T,hT⟩ := Location.expandCycle hπ C hl
  obtain ⟨R,trim,hR⟩ := Location.trim T
  refine ⟨R,trim,?_⟩
  intro X hx i
  have bound := Location.hitSize (X := X) hp.2.1
  obtain ⟨a,ha,U,hU,hc,hm⟩ := Location.survivor C (X := RootedWall.hitParts P X) hl (by omega) i
  rw [Location.recoverGraph] at hU
  have sub := hp.2.2.2 X U hx hU hc
  rw [← hT] at ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  have hv' : v ∈ Q X := sub (Finset.mem_biUnion.mpr ⟨π v,hm,mem v⟩)
  have free : ∃ A ∈ B, Disjoint A X := by
    by_contra! miss
    have hit := hB.2 X (fun A hA ↦ Finset.not_disjoint_iff_nonempty_inter.mp (miss A hA))
    exact hx.not_ge ((Nat.le_mul_of_pos_right _ hk).trans hit)
  obtain ⟨A,hA,hd⟩ := free
  obtain ⟨u,hu⟩ := (hB.1.1 _ hA).1
  have hu' := (hq X hx).2 A hA hd hu
  refine ⟨v,by rw [hR]; exact hv,A,hA,hd,u,hu,?_⟩
  rintro x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Location.returnWalk (Location.same (hq X hx).1 hu' hv')
  · exact Location.returnWalk (Location.same (hq X hx).1 hv' hu')

open Routing

/-- Lemma 7.4 (Slots with linkages of every gain in K), parts (i)–(iii).
After switching, find an interval labelled in K and 24m² disjoint slots [a,b) within it.
In the middle interval [c,d), each pair of prescribed terminal subsets of equal size
between one and w − 1 admits every gain in K. -/
theorem slotsWithLinkages :
    ∀ (m w : ℕ), 2 ≤ m → 2 ≤ w → Fintype.card G ≤ m →
      let l := (24*m^2*(m*2^w+2))^m
      ∀ (D : GainMultidigraph V E G) (C : WellLinkedCycle D w l), C.Trimmed →
        ∃ (φ : V → G) (K : AddSubgroup G) (i : Fin l) (r : ℕ)
          (a b c d : Fin (24*m^2) → ℕ), r ≤ l ∧
          (∀ e ∈ (intervalRegion C i 0 r).edges, switched D φ e ∈ K) ∧
          Pairwise (fun j k ↦ Disjoint (Set.Ico (a j) (b j)) (Set.Ico (a k) (b k))) ∧
          ∀ j, a j < c j ∧ c j < d j ∧ d j < b j ∧ b j ≤ r ∧
            -- The middle interval [c,d) runs from the inputs at c to the outputs at d−1.
            ∀ (A B : Finset V), A ⊆ (C.cluster (atOffset i (c j))).I →
              B ⊆ (C.cluster (atOffset i (d j-1))).O →
              A.card = B.card → 1 ≤ A.card → A.card < w →
              ∀ g ∈ K, Routed D (intervalRegion C i (c j) (d j)) φ A B g := by
  intro m w hm hw card l D C hc
  let s := m*2^w+2
  let M := 24*m^2
  have hs : 0 < s := by unfold s;omega
  have hM : 0 < M := by unfold M;positivity
  obtain ⟨φ,K,u,t,ht,hb,sub,hard⟩ :=
    descent C (show 0 < M*s by positivity) (show l = (M*s)^m from rfl) card
  let a := fun j : Fin M ↦ j.val * (s*t)
  let b := fun j : Fin M ↦ (j.val+1) * (s*t)
  let c := fun j ↦ a j+t
  let d := fun j ↦ c j+(2*m+1)*t
  let r := M*s*t
  have le : Fintype.card K ≤ m :=
    (Fintype.card_le_of_injective (fun x : K ↦ x.val) Subtype.val_injective).trans card
  have low : 4 ≤ 2^w :=
    (show 4 = 2^2 by rfl).le.trans (Nat.pow_le_pow_right (by omega) hw)
  have small : 2*m+2 < s := by
    unfold s
    have := Nat.mul_le_mul_left m low
    omega
  have ord (j : Fin M) : a j < c j ∧ c j < d j ∧ d j < b j ∧ b j ≤ r := by
    have he : b j = a j+s*t := Nat.succ_mul _ _
    have e := Nat.mul_lt_mul_of_pos_right small ht
    have e' : (2*m+2)*t = (2*m+1)*t+t := by ring
    have ht' : 0 < (2*m+1)*t := by positivity
    have ub : b j ≤ r := by
      unfold b r
      rw [mul_assoc M]
      exact Nat.mul_le_mul_right _ j.isLt
    unfold d c
    omega
  refine ⟨φ,K,idx C u,r,a,b,c,d,by dsimp [r]; omega,?_,?_,?_⟩
  · rw [shiftInterval C _ _ _ (by unfold r; positivity),Nat.add_zero]
    exact sub
  · intro j k h
    have dis (i j : Fin M) (hh : i.val < j.val) :
        Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j)) := by
      have hh' : b i ≤ a j := Nat.mul_le_mul_right _ hh
      exact Set.disjoint_left.mpr fun v hv hw ↦ (hv.2.trans_le (hh'.trans hw.1)).false
    rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun e ↦ h (Fin.ext e)) with e|e
    · exact dis j k e
    exact (dis k j e).symm
  intro j
  obtain ⟨ac,cd,db,br⟩ := ord j
  refine ⟨ac,cd,db,br,?_⟩
  intro A B hA hB eq ta tw x hx
  rw [shiftIndex] at hA hB
  rw [shiftInterval _ _ _ _ (by omega)]
  have inA : A ⊆ entry C (u+c j) := hA
  have inB : B ⊆ exitSet C (u+d j) := by
    unfold exitSet
    rw [show u+d j-1 = u+(d j-1) by omega]
    exact hB
  change u+r ≤ l at hb
  have ub : u+d j ≤ l := by omega
  have band := intervalBand hc (show u+c j < u+d j by omega) ub
  apply decode φ band.valid (band.disj.mono inA inB) eq
  apply full hc ht ub (K := K) _ _ inA inB eq ta tw le _ x hx
  · exact fun _ h ↦ sub _ (edgeSub (by omega) (show u+d j ≤ u+r by omega) h)
  · exact fun y hy hh ↦ hard y (by omega) (show y+t ≤ u+r by omega)
  · unfold d;omega

end GroupOptimization.GroupConstrainedIP
