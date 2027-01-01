import GeneralDeltaIP.AstraRegular.GRectangle

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

/-- Theorem 7.6, both alternatives with the specified constants and
edge identities. The quantitative proof follows Geelen and Gerards
(JCTB 99, doi:10.1016/j.jctb.2008.07.003), using paired branches
to choose the roots, as in the binary special case. -/
theorem gainClique : GainClique := by
  intro Γ _ _ n hn
  refine ⟨?_,monochromatic Γ n⟩
  intro V E _ _ G L R clique
  let k := n*(Fintype.card Γ)^2
  rw [mul_assoc] at clique
  change Clique G L (32*k) R at clique
  obtain ⟨p,C,br,link,size⟩ := clique
  have card : Fintype.card (Fin (16*k) × Bool) ≤ Fintype.card (Fin (32*k)) := by simp; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  have base := br.reindex f
  have links := link.reindex f
  obtain ⟨r,root,joined⟩ := base.twins links
  have pos : 0 < k := Nat.mul_pos hn (pow_pos Fintype.card_pos _)
  rcases alternative _ _ _ k (root.map (QuotientAddGroup.mk' L))
      (by rw [Fintype.card_fin]; omega) with extra|⟨X,few,W,_,q,clos,bal,live⟩
  · exact .inr (larger hn root joined extra)
  exact .inl ⟨X,by rw [mul_assoc]; exact few,small base links size root few clos bal live⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
