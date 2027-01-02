import GroupOptimization.DeltaModularIP.Shared.Packet.Bracket
import GroupOptimization.DeltaModularIP.Shared.Track.Lists

/-! # Alternating flips contradict the acyclic order of repeated blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Border Track Finset

theorem direction :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T I J : Type} {t : ℕ} (A : Chart R C S T) (B : Band I J S T)
      (p : Fin t → I → R) (q : Fin t → J → C), 2 ≤ t → recurring A B p q →
      ∀ i j b, flips A (fun u ↦ p u i) (fun u ↦ q u j) b →
        (if b then rise B i j else fall B i j) = 1 := by
  intro R C S T I J t A B p q size same i j b flip
  let x : Fin t := ⟨0,by omega⟩
  let y : Fin t := ⟨1,by omega⟩
  have lt : x < y := by exact Nat.zero_lt_one
  have read (u v : Fin t) : A.entry (p u i) (q v j) =
      if u < v then B.upper i j else if v < u then B.lower i j else B.middle.entry i j :=
    congrArg (fun Z ↦ Z.entry (u,i) (v,j)) same
  have bit : ∀ a d : ZMod 2, a ≠ d → d + a = 1 := by decide
  cases b
  · have ne := flip y x lt
    rw [read,read,ite_eq_right lt.not_gt,ite_eq_left lt,ite_eq_right (lt_irrefl x),
      ite_eq_right (lt_irrefl x)] at ne
    exact bit _ _ ne
  have ne := flip x y lt
  rw [read,read,ite_eq_left lt,ite_eq_right (lt_irrefl y),ite_eq_right (lt_irrefl y)] at ne
  exact bit _ _ ne

private theorem restrict_flips {R C S T : Type} {n t : ℕ} {A : Chart R C S T}
    {p : Fin n → R} {q : Fin n → C} {b : Bool} (e : Fin t ↪o Fin n)
    (flip : flips A p q b) : flips A (p ∘ e) (q ∘ e) b := by
  intro i j lt
  exact flip (e i) (e j) (by simpa using lt)

theorem noTurns :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {I : Type} [Fintype I] [Nonempty I] (h : ℕ), ∃ n : ℕ,
      ∀ {R C S T : Type} [Fintype S] [Fintype T], Fintype.card S ≤ h → Fintype.card T ≤ h →
      ∀ (A : Chart R C S T) (p : Fin n → I → R) (q : Fin n → I → C) (f : I → I) (b : Bool),
      valid A → clean p → clean q → ¬ turns A p q f b := by
  intro I _ _ h
  let t := 3 + 2 * Fintype.card I
  obtain ⟨n,extract⟩ := sample (I := I) (J := I) h 1 t (by unfold t; omega)
  refine ⟨n,?_⟩
  intro R C S T _ _ hs ht A p q f b validA cp cq cycle
  obtain ⟨e,B,recurs,good,_⟩ := extract hs ht (by decide : Fintype.card Unit ≤ 1)
    le_rfl A p q (fun _ _ ↦ ()) validA cp cq
  obtain ⟨ord,_,up,down⟩ := acyclic B t (by unfold t; omega) good
  have arc (i : I) := direction A B _ _ (by unfold t; omega) recurs i i b
    (restrict_flips e (cycle i).1)
  have back (i : I) := direction A B _ _ (by unfold t; omega) recurs (f i) i (!b)
    (restrict_flips e (cycle i).2)
  cases b
  · obtain ⟨i,_,low⟩ := univ.exists_min_image (fun i : I ↦ ord (.inl i)) univ_nonempty
    exact (low (f i) (mem_univ _)).not_gt ((up _ _ (back i)).trans (down _ _ (arc i)))
  obtain ⟨i,_,high⟩ := univ.exists_max_image (fun i : I ↦ ord (.inl i)) univ_nonempty
  exact (high (f i) (mem_univ _)).not_gt ((up _ _ (arc i)).trans (down _ _ (back i)))

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # Selecting distinct links around a simple return -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Track Border Function

theorem indices :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ m k : ℕ, count m ≤ k → ∀ b : Bool, ∃ r : Fin (m+1) → Fin k,
      Injective r ∧ (∀ i, live (r i) m) ∧
        ∀ i : Fin m, if b then r i.succ < r i.castSucc else r i.castSucc < r i.succ := by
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

theorem outer :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
      simple p → (∀ u, Family L p (X u) b) → along L p X →
      ∀ i j, brackets L (p 0) (fun u ↦ X u i 0) (fun u ↦ X u j (Fin.last m)) b := by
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

theorem selectLinks :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
      simple p → compatible L → (∀ u, Family L p (X u) b) → along L p X →
      (∀ u, StrictMono (start L p (X u))) → count m ≤ k →
      ∃ q : Fin t → Fin (m+1) → C, clean q ∧ ∀ i : Fin (m+1),
        brackets L (p i.castSucc) (fun u ↦ q u i) (fun u ↦ q u ((finRotate (m+1)).symm i)) b := by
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

theorem noSequence :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ h m : ℕ, ∃ t : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
      (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
      simple p → count m ≤ k → (∀ u, Family L p (X u) b) →
      (∀ u, StrictMono (start L p (X u))) → ¬ along L p X := by
  intro h m
  obtain ⟨t,limit⟩ := noTurns (I := Fin (m+1)) h
  refine ⟨t,?_⟩
  intro R C S T K _ _ n k A L p X b good hs ht tightL comp loop bound fam inc sep
  obtain ⟨q,cq,br⟩ := selectLinks L p X b loop comp fam sep inc bound
  obtain ⟨rows,cr,cycle⟩ := turnSamples L (fun i : Fin (m+1) ↦ p i.castSucc)
    q (finRotate (m+1)) b tightL loop.2 br
  exact limit hs ht A rows q _ b good cr cq cycle

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # A bounded set of cuts for every itinerary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem barrier :
    open Relations Border Track in
    ∀ h m : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
      simple p → ∃ H : Set (Fin (n+1)), H.ncard ≤ r ∧
        ∀ {k : ℕ} (x : Fin k → Fin (m+1) → C) (b : Bool),
          Family L p x b → count m ≤ k → blocked H (start L p x) (finish L p x) := barrier_of_sequence noSequence reindex endpointHits

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Refining all simple itineraries of one length at a time -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Track Border
open scoped Classical

theorem simultaneous :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ h s : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T] [Fintype K]
      {n : ℕ} {A : Chart R C S T} (L : Plan A K n),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
      ∃ H : K → Set (Fin (n+1)), (∀ a, (H a).ncard ≤ Fintype.card K ^ (s+2) * r) ∧ shield L s H := by
  intro h s
  obtain ⟨r,one⟩ := barrier h s
  refine ⟨r,?_⟩
  intro R C S T K _ _ _ n A L good hs ht tightL compat
  let paths := {p : Fin (s+2) → K | simple p}
  choose! F size hit using fun p hp ↦ one L p good hs ht tightL compat hp
  let cuts := ⋃ p ∈ paths, F p
  refine ⟨fun _ ↦ cuts,?_,?_⟩
  · intro a
    have count : paths.ncard ≤ Fintype.card K ^ (s+2) := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using
        Set.ncard_le_card paths
    exact (Interpolation.unionBound paths F r size).trans (Nat.mul_le_mul_right r count)
  intro p hp k x b fam bound
  obtain ⟨c,hc,low,high⟩ := hit p hp x b fam bound
  exact ⟨c,Set.mem_iUnion₂.mpr ⟨p,hp,hc⟩,low,high⟩

theorem advance :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n s : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      restrained L s → shield L s H → restrained M (s+1) := by
  intro R C S T K J A n s L M g H ref earlier guard m k small p x b loop fam
  by_cases simpleOld : simple (g ∘ p)
  · have old := project L M g H ref p x b fam
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ small) with lt | rfl
    · exact earlier lt _ _ _ simpleOld old
    exact lt_of_not_ge (fun large ↦ survive L M g H ref p x b loop fam
      (guard _ simpleOld x b old large))
  obtain ⟨r,lt,a,y,e,cycle,sub⟩ := collapse L M g H ref p x b loop fam simpleOld
  have bound := earlier (lt.trans_le (Nat.le_of_lt_succ small)) a y e cycle sub
  unfold count at *
  omega

theorem stages :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ h s : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
      ∃ (K : Type) (_ : Fintype K) (n : ℕ) (L : Plan A K n),
        Fintype.card K ≤ k ∧ tight L ∧ compatible L ∧ restrained L s := by
  intro h s
  induction s with
  | zero =>
    obtain ⟨k,base⟩ := prepare h
    refine ⟨k,?_⟩
    intro R C S T _ _ _ _ hs ht A good
    obtain ⟨K,inst,n,L,size,tightL,compat⟩ := base hs ht A good
    exact ⟨K,inst,n,L,size,tightL,compat,fun {_ _} lt ↦ (Nat.not_lt_zero _ lt).elim⟩
  | succ s ih =>
    obtain ⟨k,base⟩ := ih
    obtain ⟨r,cut⟩ := simultaneous h s
    refine ⟨k * 2^(k^(s+2) * r),?_⟩
    intro R C S T _ _ _ _ hs ht A good
    obtain ⟨K,inst,n,L,size,tightL,compat,earlier⟩ := base hs ht A good
    obtain ⟨H,few,guard⟩ := cut L good hs ht tightL compat
    obtain ⟨J,inst',M,g,bound,ref⟩ := refineLists L H _ few
    obtain ⟨_,tightM,compatM⟩ := retain L M g H ref
    refine ⟨J,inst',n,M,?_,tightM tightL,compatM compat,advance L M g H ref earlier guard⟩
    exact bound.trans (Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _))))

end GroupOptimization.DeltaModularIP.Shared.Packet
