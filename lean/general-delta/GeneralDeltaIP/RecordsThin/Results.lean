import GeneralDeltaChallenges.RecordsThin
import GeneralDeltaIP.TrackRamsey.Results

/-! # Simultaneous thinning of two ordered lists of records -/

namespace GroupOptimization.GeneralDeltaIP.Records

theorem thin : Thin := by
  intro C _ k
  obtain ⟨m,pick⟩ := Track.thin (k+1) (Fintype.card (C × C))
  refine ⟨m,?_⟩
  intro c
  obtain ⟨e,eq⟩ := pick (m := m) le_rfl (I := C × C) le_rfl (fun i j ↦ (c i i,c i j))
  let start : Fin k ↪o Fin (k+1) :=
    OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ lt ↦ Fin.castSucc_lt_castSucc_iff.mpr lt)
  refine ⟨start.trans e,?_,?_⟩
  · intro i j
    exact congrArg Prod.fst (eq _ _ _ _ (Fin.castSucc_lt_last i) (Fin.castSucc_lt_last j))
  · intro i j a b ij ab
    exact congrArg Prod.snd (eq _ _ _ _ (start.strictMono ij) (start.strictMono ab))

theorem thinBoth : ThinBoth := by
  intro A B C _ _ _ k l pos
  obtain ⟨m,left⟩ := thin (A × C) k
  obtain ⟨n,right⟩ := thin (B × (Fin m → C)) l
  refine ⟨m,n,?_⟩
  intro a b c
  obtain ⟨v,diagV,upperV⟩ := right (fun i j ↦ (b i j,fun x ↦ c x i))
  let z : Fin l := ⟨0,pos⟩
  obtain ⟨u,diagU,upperU⟩ := left (fun i j ↦ (a i j,c i (v z)))
  refine ⟨u,v,⟨fun i j ↦ congrArg Prod.fst (diagU i j),?_⟩,
    ⟨fun i j ↦ congrArg Prod.fst (diagV i j),?_⟩,?_⟩
  · exact fun i j x y ij xy ↦ congrArg Prod.fst (upperU i j x y ij xy)
  · exact fun i j x y ij xy ↦ congrArg Prod.fst (upperV i j x y ij xy)
  · intro i j i' j'
    have col (x : Fin m) (s t : Fin l) : c x (v s) = c x (v t) :=
      congrFun (congrArg Prod.snd (diagV s t)) x
    exact (col _ j z).trans ((congrArg Prod.snd (diagU i i')).trans (col _ z j'))

end GroupOptimization.GeneralDeltaIP.Records
