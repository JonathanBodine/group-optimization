import GeneralDeltaChallenges.AstraWalksBlocks
import GeneralDeltaIP.AstraWalks.Costs
import GeneralDeltaIP.Paper5.TensorMany
import GeneralDeltaIP.PolynomialHits.Return

/-! # Appendix P.5. From independent single-block estimates to joint removals. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

variable {V K G : Type} [DecidableEq V] [AddCommGroup K] [AddCommGroup G]
  {L : Finset (Finset V)} {F : Finset V → ℝ} {M : ℝ}

theorem pricedReward (h : RealReward L F) (cap : ∀ X ∈ L, F X ≤ M) (C : ℕ) :
    ∃ (u : Finset V → ℚ) (v : ℚ), Reward L u ∧ (∀ X ∈ L, u X ≤ v) ∧
      (∀ X ∈ L, 0 < F X ↔ 0 < u X) ∧
      ∀ X ∈ L, -(C:ℚ)*v ≤ u X → -(C:ℝ)*M ≤ F X := by
  let S := insert 0 (insert M (insert (-(C:ℝ)*M) (L.image F)))
  obtain ⟨φ,_,add,le,_⟩ := sumProjection S
  have mem (X) (hx : X ∈ L) : F X ∈ S :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hx)))
  refine ⟨fun X ↦ φ (F X),φ M,⟨h.empty,h.union,h.inter,by rw [h.zero,map_zero],?_⟩,
    fun X hx ↦ (le _ (mem X hx) M (by simp [S])).mpr (cap X hx),?_,?_⟩
  · intro X Y hx hy
    exact add _ (mem X hx) _ (mem Y hy) _ (mem _ (h.inter hx hy))
      _ (mem _ (h.union hx hy)) (h.sup hx hy)
  · intro X hx
    simpa only [map_zero,not_le] using not_congr (le _ (mem X hx) 0 (by simp [S])).symm
  intro X hx bd
  apply (le _ (by simp [S]) _ (mem X hx)).mp
  rw [neg_mul,← nsmul_eq_mul,map_neg,map_nsmul,nsmul_eq_mul,← neg_mul]
  exact bd

omit [DecidableEq V] in
theorem projectLarge {u : Finset V → ℚ} {e : ℕ}
    (same : ∀ X ∈ L, 0 < F X ↔ 0 < u X) (big : AtLeast L F e) : Large L u e := by
  intro Q hq
  obtain ⟨X,hx,miss,pos⟩ := big Q hq
  exact ⟨X,hx,miss,(same X hx).mp pos⟩

theorem obtainSupply [Fintype K] [Fintype G] (d D m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Supply K G d D m := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨n,test⟩ := returnAll (K × G) (max d D)
    have esc : Escape K G d D := by
      refine ⟨n,?_⟩
      intro V _ _ L F f g a r df dg rule big
      obtain ⟨X,hx,pos,same⟩ := test r
        ((df.weaken (le_max_left d D)).pair (dg.weaken (le_max_right d D))) big
      exact rule.diff ((congrArg Prod.fst same).symm.trans
        (rule.rule X hx pos (congrArg Prod.snd same)))
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : m = 0
      · subst m
        exact firstBlock esc
      exact moreBlocks (firstBlock esc) (ih (by omega))

theorem manyBlocks : ManyBlocks := by
  intro d D m p r q hd hm hp prime
  let : Fact p.Prime := ⟨hp⟩
  let : ∀ i, NeZero (q i) := fun i ↦ ⟨(prime i).ne_zero⟩
  let H := (i : Fin r) → ZMod (q i)
  obtain ⟨e,C,pos,law⟩ := obtainSupply (K := ZMod p) (G := H) d D m hd hm
  let Q := C + m*(C+1)
  refine ⟨e,Q,pos,?_⟩
  intro V _ _ L F M a g h df dg cap big
  obtain ⟨u,v,reward,upper,same,back⟩ := pricedReward h.1 cap Q
  have large := projectLarge same big
  obtain ⟨X,hx,_,px⟩ := large ∅ (by simpa using pos)
  have rule : FixedOn L u a (fun X i ↦ g i X) 1 := by
    refine ⟨by rw [h.2.1]; exact zero_ne_one,?_⟩
    intro Y hy positive equal
    exact h.2.2.2 Y hy ((same Y hy).mpr positive)
      (fun i ↦ (congrFun equal i).trans_ne (h.2.2.1 i))
  obtain ⟨B,t,stock⟩ := law reward (px.trans_le (upper X hx)) upper df
    (multiDegree dg) rule large
  refine ⟨B,t,stock.primary.trans h.2.1,
    fun i ↦ (congrFun stock.second i).trans_ne (h.2.2.1 i),
    stock.mem,stock.split,stock.good,?_⟩
  intro Y legal
  have each (i) : B \ Y i ∈ L ∧ v-u (B \ Y i) ≤ ((C:ℚ)+1)*v := by
    rcases legal i with z | ⟨J,j⟩
    · rw [z,sdiff_empty]
      exact ⟨stock.mem,by linarith only [stock.value]⟩
    rw [j]
    exact ⟨(stock.offers i J).1,by linarith only [(stock.offers i J).2]⟩
  obtain ⟨mem,price⟩ := removalUnion univ Y (fun _ ↦ ((C:ℚ)+1)*v) reward upper stock.mem
    (fun i _ ↦ each i)
  refine ⟨mem,back _ mem ?_⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at price
  simp only [Q,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  linarith only [stock.value,price]

end GroupOptimization.GeneralDeltaIP.AstraWalks
