import GeneralDeltaIP.SignedNormalize.Branches
import GeneralDeltaIP.SignedLineUp.Results

/-! # Common roots for a family of parallel networks -/

namespace GroupOptimization.GeneralDeltaIP.Signed

theorem normalize_of_line (line : LineUp) : Normalize := by
  intro a m
  obtain ⟨n,select⟩ := Normalizing.select (Fin a → ZMod 2) (Fin m × Bool)
  refine ⟨n,?_⟩
  intro V _ G H C parallel full
  obtain ⟨J,p,sub,conn,zero⟩ := line G H C parallel full
  obtain ⟨color,edges⟩ := Normalizing.paint H p parallel full
  obtain ⟨l,r,c,ne,same⟩ := select color
  obtain ⟨q,model⟩ := Normalizing.branches full sub conn zero l r ne c (by
    intro i j
    rw [← same i j]
    exact edges _ _ (ne i j))
  obtain ⟨root,rooted⟩ := twinBranches _ _ model
  refine ⟨_,root,q,fun β ↦ rooted.sub (fun _ _ _ edge ↦ edge.2.2 β),?_⟩
  intro j
  rcases rooted.root j with (hx|hx)|(hx|hx)
  · exact ⟨l (j,false),hx,fun _ h ↦ .inl (.inl h)⟩
  · exact ⟨r (j,false),hx,fun _ h ↦ .inl (.inr h)⟩
  · exact ⟨l (j,true),hx,fun _ h ↦ .inr (.inl h)⟩
  · exact ⟨r (j,true),hx,fun _ h ↦ .inr (.inr h)⟩

theorem normalize : Normalize := normalize_of_line lineUp

end GroupOptimization.GeneralDeltaIP.Signed
