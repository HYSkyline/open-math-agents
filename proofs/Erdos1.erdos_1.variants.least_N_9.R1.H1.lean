import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1.H1 := by
  let A : Finset ℕ := {77, 117, 137, 148, 154, 157, 159, 160, 161}
  have h : Set.InjOn (fun S : Finset ℕ => S.sum id) ↑A.powerset :=
    Finset.card_image_iff.mp (by dsimp [A]; decide +kernel)
  exact ⟨A, ⟨by dsimp [A]; decide, fun S T e => Subtype.ext (h S.2 T.2 e)⟩,
    by dsimp [A]; decide⟩