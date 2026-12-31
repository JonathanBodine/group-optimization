import GeneralDeltaChallenges.PacketSelect
import GeneralDeltaIP.PacketPosition.Results
import GeneralDeltaIP.PacketBracket.Results
import GeneralDeltaIP.PacketTurns.Results

/-! # Selecting distinct links around a simple return -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Track Border Function

theorem indices : Indices := by
  intro m k bound b
  unfold count at bound
  cases b
  · let r (i : Fin (m+1)) : Fin k := ⟨m+i.val,by omega⟩
    refine ⟨r,?_,?_,?_⟩
    · intro i j eq
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
    · intro i
      simp only [live,r]
      omega
    intro i
    change m + i.val < m + (i.val+1)
    omega
  let r (i : Fin (m+1)) : Fin k := ⟨2*m-i.val,by omega⟩
  refine ⟨r,?_,?_,?_⟩
  · intro i j eq
    have h : 2*m-i.val = 2*m-j.val := congrArg Fin.val eq
    omega
  · intro i
    simp only [live,r]
    omega
  intro i
  change 2*m - (i.val+1) < 2*m - i.val
  omega

theorem outer : Outer := by
  intro R C S T K n k t m A L p X b loop fam sep i j
  let f (v : Fin (n+1)) := (v.val : ℤ)
  have mono : StrictMono f := fun _ _ lt ↦ Int.ofNat_lt.mpr lt
  have endEq (u : Fin t) :
      L.gap (p 0) (X u j (Fin.last m)) = finish L p (X u) j := by
    rw [loop.1]
    rfl
  refine ⟨?_,f,.inl mono,?_,?_⟩
  · intro u
    refine ⟨((fam u).visit 0 i).1,?_⟩
    rw [loop.1]
    exact ((fam u).visit (Fin.last m) j).2
  · intro u v uv
    simp only [comp_apply,endEq,max_lt_iff,lt_min_iff]
    have order := sep u v uv
    simp only [max_lt_iff,lt_min_iff] at order
    exact ⟨⟨mono (order i i).1.1,mono (order j i).1.2⟩,
      mono (order i j).2.1,mono (order j j).2.2⟩
  intro u
  rw [endEq]
  have cross := (fam u).cross i j
  cases b <;> exact mono cross

private theorem distinct {R C S T K : Type} {A : Chart R C S T} {n t : ℕ}
    {L : Plan A K n} {a : K} {x y : Fin t → C} {b : Bool}
    (br : brackets L a x y b) : Injective x := by
  obtain ⟨_,f,_,sep,_⟩ := br
  have mono : StrictMono (fun u ↦ f (L.gap a (x u))) :=
    fun i j lt ↦ (le_max_left _ _).trans_lt ((sep i j lt).trans_le (min_le_left _ _))
  exact fun _ _ eq ↦ mono.injective (congrArg (fun c ↦ f (L.gap a c)) eq)

theorem selectLinks : Select := by
  intro R C S T K n k t m A L p X b loop comp fam sep inc bound
  obtain ⟨r,inj,alive,order⟩ := indices m k bound b
  let q := picked X r
  have br (i : Fin (m+1)) : brackets L (p i.castSucc) (fun u ↦ q u i)
      (fun u ↦ q u ((finRotate (m+1)).symm i)) b := by
    cases i using Fin.cases with
    | zero =>
      have prev : (finRotate (m+1)).symm 0 = Fin.last m := by
        apply (finRotate (m+1)).symm_apply_eq.mpr
        simp
      simp only [prev]
      exact outer L p X b loop fam sep (r 0) (r (Fin.last m))
    | succ i =>
      have prev : (finRotate (m+1)).symm i.succ = i.castSucc := by
        apply (finRotate (m+1)).symm_apply_eq.mpr
        simp
      simp only [prev]
      have liveAt (j) : live (r j) (i.val+1) := by
        have h := alive j
        unfold live at *
        omega
      exact inner L p X b comp fam sep inc i _ _ (liveAt i.castSucc) (liveAt i.succ) (order i)
  refine ⟨q,⟨?_,fun i ↦ distinct (br i)⟩,br⟩
  intro u i j eq
  exact by_contra fun ne ↦ (fam u).separate (r i) (r j) (fun h ↦ ne (inj h)) i j eq

theorem noSequence : NoSequence := by
  intro h m
  obtain ⟨t,limit⟩ := noTurns (I := Fin (m+1)) h
  refine ⟨t,?_⟩
  intro R C S T K _ _ n k A L p X b good hs ht tightL comp loop bound fam inc sep
  obtain ⟨q,cq,br⟩ := selectLinks L p X b loop comp fam sep inc bound
  obtain ⟨rows,cr,cycle⟩ := turnSamples L (fun i : Fin (m+1) ↦ p i.castSucc)
    q (finRotate (m+1)) b tightL loop.2 br
  exact limit hs ht A rows q _ b good cr cq cycle

end GroupOptimization.GeneralDeltaIP.Packet
