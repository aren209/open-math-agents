import OMAReductions.R_arxiv_2410_19186_R1_H2_R1

-- Step arxiv-2410.19186.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2410.19186.R1.H2.R1
-- Credit: @aren209

open Polynomial

private lemma dvd_denom_of_quotient_rule (N D P₁ Q₁ : ℂ[X])
    (hN : N ≠ 0) (hQ₁ : Q₁ ≠ 0) (hcop : IsCoprime P₁ Q₁)
    (hpoly : (P₁.derivative * Q₁ - P₁ * Q₁.derivative) * D = N * Q₁ ^ 2) :
    Q₁ ∣ D := by
  classical
  have hND0 : (P₁.derivative * Q₁ - P₁ * Q₁.derivative) * D ≠ 0 := by
    rw [hpoly]
    exact mul_ne_zero hN (pow_ne_zero 2 hQ₁)
  have hder0 : P₁.derivative * Q₁ - P₁ * Q₁.derivative ≠ 0 := left_ne_zero_of_mul hND0
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits Q₁) hQ₁ ?_
  rw [Multiset.le_iff_count]
  intro r
  rw [count_roots, count_roots]
  set m := Q₁.rootMultiplicity r
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hQr : Q₁.IsRoot r := (rootMultiplicity_pos hQ₁).mp hm
  have hPr : ¬ P₁.IsRoot r := by
    intro hPr
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (eval r) huv
    simp only [eval_add, eval_mul, eval_one, hPr.eq_zero, hQr.eq_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hP₁0 : P₁ ≠ 0 := fun h => hPr (by simp [h])
  have hPmult : P₁.rootMultiplicity r = 0 := rootMultiplicity_eq_zero hPr
  have hQdeg : Q₁.natDegree ≠ 0 := by
    intro h0
    have hC := eq_C_of_natDegree_eq_zero h0
    have hr0 : Q₁.coeff 0 ≠ 0 := by
      intro hc
      apply hQ₁
      rw [hC, hc, C_0]
    rw [IsRoot, hC, eval_C] at hQr
    exact (hr0 hQr).elim
  have hQd0 : Q₁.derivative ≠ 0 := derivative_ne_zero.mpr hQdeg
  have hQdmult : Q₁.derivative.rootMultiplicity r = m - 1 :=
    derivative_rootMultiplicity_of_root hQr
  have hPQd0 : P₁ * Q₁.derivative ≠ 0 := mul_ne_zero hP₁0 hQd0
  have hPQdmult : (P₁ * Q₁.derivative).rootMultiplicity r = m - 1 := by
    rw [rootMultiplicity_mul hPQd0, hPmult, hQdmult, zero_add]
  by_contra hlt
  have hdvd_rhs : (X - C r) ^ (2 * m) ∣ N * Q₁ ^ 2 := by
    have hq : (X - C r) ^ m ∣ Q₁ := pow_rootMultiplicity_dvd Q₁ r
    have hq2 : (X - C r) ^ (2 * m) ∣ Q₁ ^ 2 := by
      rw [two_mul, pow_add, pow_two]
      exact mul_dvd_mul hq hq
    exact dvd_mul_of_dvd_right hq2 N
  have hmult_prod : 2 * m ≤ ((P₁.derivative * Q₁ - P₁ * Q₁.derivative) * D).rootMultiplicity r := by
    rw [hpoly]
    exact (le_rootMultiplicity_iff (mul_ne_zero hN (pow_ne_zero 2 hQ₁))).mpr hdvd_rhs
  rw [rootMultiplicity_mul hND0] at hmult_prod
  have hmult_der : m ≤ (P₁.derivative * Q₁ - P₁ * Q₁.derivative).rootMultiplicity r := by omega
  have hdvd_der : (X - C r) ^ m ∣ P₁.derivative * Q₁ - P₁ * Q₁.derivative :=
    (le_rootMultiplicity_iff hder0).mp hmult_der
  have hdvd_left : (X - C r) ^ m ∣ P₁.derivative * Q₁ :=
    dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd Q₁ r) _
  have hdvd_PQd : (X - C r) ^ m ∣ P₁ * Q₁.derivative := by
    have hsub := dvd_sub hdvd_left hdvd_der
    simpa using hsub
  have hmult_PQd : m ≤ (P₁ * Q₁.derivative).rootMultiplicity r :=
    (le_rootMultiplicity_iff hPQd0).mpr hdvd_PQd
  omega

private lemma natDegree_le_of_wronskian (A D N : ℂ[X]) (hD : D ≠ 0) (hN : N ≠ 0)
    (heq : A.derivative * D - A * D.derivative = N * D) :
    A.natDegree ≤ max D.natDegree (N.natDegree + 1) := by
  by_cases hA0 : A = 0
  · simp [hA0]
  by_contra hgt
  have hlt : max D.natDegree (N.natDegree + 1) < A.natDegree := lt_of_not_ge hgt
  have hDA : D.natDegree < A.natDegree := lt_of_le_of_lt (le_max_left _ _) hlt
  have hNA : N.natDegree + 1 < A.natDegree := lt_of_le_of_lt (le_max_right _ _) hlt
  have hAdeg : A.natDegree ≠ 0 := by omega
  have hAd0 : A.derivative ≠ 0 := derivative_ne_zero.mpr hAdeg
  set k := A.natDegree + D.natDegree - 1
  have hAdD_deg : (A.derivative * D).natDegree = k := by
    rw [natDegree_mul hAd0 hD, natDegree_derivative]
    omega
  have hcoeff1 : (A.derivative * D).coeff k =
      (A.natDegree : ℂ) * A.leadingCoeff * D.leadingCoeff := by
    rw [← hAdD_deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_derivative]
    ring
  have hcoeff2 : (A * D.derivative).coeff k =
      (D.natDegree : ℂ) * A.leadingCoeff * D.leadingCoeff := by
    by_cases hDdeg : D.natDegree = 0
    · have hDd0 : D.derivative = 0 := derivative_of_natDegree_zero hDdeg
      simp [hDdeg, hDd0]
    · have hDd0 : D.derivative ≠ 0 := derivative_ne_zero.mpr hDdeg
      have hADd_deg : (A * D.derivative).natDegree = k := by
        rw [natDegree_mul hA0 hDd0, natDegree_derivative]
        omega
      rw [← hADd_deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_derivative]
      ring
  have hcoeff_lhs : (A.derivative * D - A * D.derivative).coeff k ≠ 0 := by
    rw [coeff_sub, hcoeff1, hcoeff2]
    have hdiff : ((A.natDegree : ℂ) * A.leadingCoeff * D.leadingCoeff -
        (D.natDegree : ℂ) * A.leadingCoeff * D.leadingCoeff) =
        ((A.natDegree : ℂ) - (D.natDegree : ℂ)) * A.leadingCoeff * D.leadingCoeff := by ring
    rw [hdiff]
    refine mul_ne_zero (mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr hA0)) (leadingCoeff_ne_zero.mpr hD)
    intro hsub
    have hcast : (A.natDegree : ℂ) = (D.natDegree : ℂ) := sub_eq_zero.mp hsub
    have hnat : A.natDegree = D.natDegree := Nat.cast_injective hcast
    omega
  have hND_deg : (N * D).natDegree < k := by
    rw [natDegree_mul hN hD]
    omega
  have hcoeff_rhs : (N * D).coeff k = 0 := coeff_eq_zero_of_natDegree_lt hND_deg
  rw [heq] at hcoeff_lhs
  exact hcoeff_lhs hcoeff_rhs

private lemma cancel_gcd_poly (N D P Q g P₁ Q₁ : ℂ[X]) (hg0 : g ≠ 0)
    (hP : P = g * P₁) (hQ : Q = g * Q₁)
    (hfull : (P.derivative * Q - P * Q.derivative) * D = N * Q ^ 2) :
    (P₁.derivative * Q₁ - P₁ * Q₁.derivative) * D = N * Q₁ ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
  calc g ^ 2 * ((P₁.derivative * Q₁ - P₁ * Q₁.derivative) * D)
      = (P.derivative * Q - P * Q.derivative) * D := by
          rw [hP, hQ, derivative_mul, derivative_mul]
          ring
    _ = N * Q ^ 2 := hfull
    _ = g ^ 2 * (N * Q₁ ^ 2) := by rw [hQ]; ring

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1_H2_R1.H1 := by
  intro f P Q hQ hder
  by_cases hN0 : f.num = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp [hN0]
  obtain ⟨P₁, hP⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q₁, hQ'⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hg0 : EuclideanDomain.gcd P Q ≠ 0 := by
    intro hg
    rw [hg, zero_mul] at hQ'
    exact hQ hQ'
  have hQ₁0 : Q₁ ≠ 0 := by
    intro hq1
    rw [hq1, mul_zero] at hQ'
    exact hQ hQ'
  have hcop : IsCoprime P₁ Q₁ := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab P Q
    apply mul_left_cancel₀ hg0
    calc EuclideanDomain.gcd P Q * (EuclideanDomain.gcdA P Q * P₁ + EuclideanDomain.gcdB P Q * Q₁)
        = (EuclideanDomain.gcd P Q * P₁) * EuclideanDomain.gcdA P Q +
            (EuclideanDomain.gcd P Q * Q₁) * EuclideanDomain.gcdB P Q := by ring
      _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by
            conv_lhs => rw [← hP, ← hQ']
      _ = EuclideanDomain.gcd P Q := hab.symm
      _ = EuclideanDomain.gcd P Q * 1 := (mul_one _).symm
  have hD0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hfull : (P.derivative * Q - P * Q.derivative) * f.denom = f.num * Q ^ 2 := by
    have hinj := FaithfulSMul.algebraMap_injective ℂ[X] (RatFunc ℂ)
    have hDrat : algebraMap ℂ[X] (RatFunc ℂ) f.denom ≠ 0 := by
      intro h0
      exact hD0 (hinj (by simpa using h0))
    have hf_mul : f * algebraMap ℂ[X] (RatFunc ℂ) f.denom =
        algebraMap ℂ[X] (RatFunc ℂ) f.num := by
      have hnd := RatFunc.num_div_denom f
      nth_rw 1 [← hnd]
      exact div_mul_cancel₀ _ hDrat
    apply hinj
    rw [map_mul, hder, map_mul, mul_right_comm, hf_mul]
  have hpoly : (P₁.derivative * Q₁ - P₁ * Q₁.derivative) * f.denom = f.num * Q₁ ^ 2 :=
    cancel_gcd_poly f.num f.denom P Q (EuclideanDomain.gcd P Q) P₁ Q₁ hg0 hP hQ' hfull
  obtain ⟨H, hD⟩ := dvd_denom_of_quotient_rule f.num f.denom P₁ Q₁ hN0 hQ₁0 hcop hpoly
  have hwronskian : (P₁ * H).derivative * f.denom - (P₁ * H) * f.denom.derivative =
      f.num * f.denom := by
    apply mul_right_cancel₀ hD0
    calc ((P₁ * H).derivative * f.denom - (P₁ * H) * f.denom.derivative) * f.denom
        = H ^ 2 * ((P₁.derivative * Q₁ - P₁ * Q₁.derivative) * f.denom) := by
            rw [hD, derivative_mul, derivative_mul]
            ring
      _ = H ^ 2 * (f.num * Q₁ ^ 2) := by rw [hpoly]
      _ = (f.num * f.denom) * f.denom := by rw [hD]; ring
  exact ⟨P₁ * H, natDegree_le_of_wronskian (P₁ * H) f.denom f.num hD0 hN0 hwronskian, hwronskian⟩
