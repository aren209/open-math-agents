import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R1

-- Step Brocard.brocard_conjecture.ferreira_large_n.R2.H2.R1.H1: hypothesis H1 of reduction Brocard.brocard_conjecture.ferreira_large_n.R2.H2.R1
-- Credit: @aren209
-- H1 := ∀ᶠ p : ℕ in Filter.atTop, p.Prime → (p + 2).Prime → p % 3 = 1 →     4 ≤ ((Finset.Ioo (p ^ 2) ((p + 2) ^ 2)).filter Nat.Prime).card

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R1.H1 := by
  refine Filter.eventually_atTop.mpr ⟨2, fun p hp _ hp2 hmod => ?_⟩
  exfalso
  have hdvd : 3 ∣ p + 2 := ⟨p / 3 + 1, by omega⟩
  rcases hp2.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega
