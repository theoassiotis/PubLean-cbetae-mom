import CBetaE
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

open CBetaE CBetaE.Continuous MeasureTheory Filter
open scoped ENNReal Topology

namespace StatementAudit

-- Compare to the weighted expectation of equations (1)–(4).
noncomputable def ensemble (N : ℕ) (β : ℝ) (hβ : 0 < β) : Measure (Fin N → Angle) :=
  (torusMeasure N).withDensity (fun θ => ENNReal.ofReal (cbetaDensity β hβ θ))

theorem ensemble_probability (N : ℕ) (β : ℝ) (hβ : 0 < β) :
    IsProbabilityMeasure (ensemble N β hβ) := by
  constructor
  have hfi : Integrable (cbetaDensity (N := N) β hβ) (torusMeasure N) :=
    (continuous_cbetaDensity hβ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ensemble, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfi
      (Eventually.of_forall (cbetaDensity_nonneg hβ)),
    integral_cbetaDensity N hβ, ENNReal.ofReal_one]

theorem expectation_eq_moment (N k q : ℕ) (β : ℝ) (hβ : 0 < β) :
    (∫ θ, partitionFunction θ q ^ k ∂ensemble N β hβ) = cbetaMoment N k q β hβ := by
  rw [ensemble, integral_withDensity_eq_integral_toReal_smul
    (continuous_cbetaDensity hβ).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (cbetaDensity_nonneg hβ _), smul_eq_mul, cbetaMoment]

theorem unitPoint_turn (s : ℝ) :
    unitPoint (s : Angle) = Complex.exp (2 * Real.pi * Complex.I * s) := by
  rw [unitPoint, fourier_coe_apply]
  simp

theorem angleIntegral_turn (f : Angle → ℝ) :
    (∫ t, f t ∂angleMeasure) = ∫ x in (0 : ℝ)..1, f (x : Angle) := by
  rw [angleMeasure, AddCircle.integral_haarAddCircle]
  simpa using (AddCircle.intervalIntegral_preimage 1 0 f).symm

-- (5), written using division and subtraction in ℝ as printed.
private noncomputable def printedScaling (k q : ℕ) (β : ℝ) (hβ : 0 < β) (N : ℕ) : ℝ :=
  cbetaMoment N k q β hβ / (N : ℝ) ^ (2 / β * ((k : ℝ) * q) ^ 2 - ((k : ℝ) - 1))

theorem printed_limit (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (β : ℝ)
    (hβ : β ∈ admissible k q) :
    Tendsto (printedScaling k q β hβ.choose) atTop
      (𝓝 (leadingCoefficient k q β hβ.choose).toReal) := by
  apply (proposition_1_2_unconditional k q hk hq β hβ).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNreal : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp only [printedScaling, Nat.cast_mul, Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one,
    Real.rpow_neg hNreal, div_eq_mul_inv]
  exact mul_comm _ _

-- In the β=2 case the density is one and the coefficient is the coordinate volume.
example (k q : ℕ) :
    0 < leadingCoefficient k q 2 (by norm_num) ∧ leadingCoefficient k q 2 (by norm_num) < ⊤ :=
  ⟨leadingCoefficient_two_pos k q, leadingCoefficient_two_lt_top k q⟩

-- The critical endpoint is included in the divergence result.
example (q : ℕ) (hq : 0 < q) : (4 * (q : ℝ) ^ 2) ∉ admissible 2 q := by
  rw [lemma_3_6 hq]
  exact fun h => (lt_irrefl _ h.2)

#print axioms ensemble_probability
#print axioms expectation_eq_moment
#print axioms unitPoint_turn
#print axioms angleIntegral_turn
#print axioms printed_limit

end StatementAudit

#check @CBetaE.integral_cbetaDensity
#print axioms CBetaE.integral_cbetaDensity
#check @CBetaE.cbetaDensity_nonneg
#print axioms CBetaE.cbetaDensity_nonneg
#check @CBetaE.integrable_cbetaMoment
#print axioms CBetaE.integrable_cbetaMoment
#check @CBetaE.moment_eq_integral_mixedMoment
#print axioms CBetaE.moment_eq_integral_mixedMoment
#check @CBetaE.integral_fourier_mode
#print axioms CBetaE.integral_fourier_mode
#check @CBetaE.momentPatternEquiv
#print axioms CBetaE.momentPatternEquiv
#check @CBetaE.momentPatternEquiv_left
#print axioms CBetaE.momentPatternEquiv_left
#check @CBetaE.momentPatternEquiv_right
#print axioms CBetaE.momentPatternEquiv_right
#check @CBetaE.moment_weight_identity
#print axioms CBetaE.moment_weight_identity
#check @CBetaE.interlaces_edgeExtension
#print axioms CBetaE.interlaces_edgeExtension
#check @CBetaE.branchingProduct_pos
#print axioms CBetaE.branchingProduct_pos
#check @CBetaE.branchingProduct_one
#print axioms CBetaE.branchingProduct_one
#check @CBetaE.rising_eq_prod
#print axioms CBetaE.rising_eq_prod
#check @CBetaE.rising_eq_gamma_ratio
#print axioms CBetaE.rising_eq_gamma_ratio
#check @CBetaE.branchingProduct_eq_gammaGap
#print axioms CBetaE.branchingProduct_eq_gammaGap
#check @CBetaE.tendsto_gamma_ratio
#print axioms CBetaE.tendsto_gamma_ratio
#check @CBetaE.tendsto_branchingDensity
#print axioms CBetaE.tendsto_branchingDensity
#check @CBetaE.eval₂_jackPolynomial
#print axioms CBetaE.eval₂_jackPolynomial
#check @CBetaE.isSymmetric_jackPolynomial
#print axioms CBetaE.isSymmetric_jackPolynomial
#check @CBetaE.circularJackRectangleIntegral_normalized_projection
#print axioms CBetaE.circularJackRectangleIntegral_normalized_projection
#check @CBetaE.integral_dualCauchy_circular
#print axioms CBetaE.integral_dualCauchy_circular
#check @CBetaE.matsumoto_identity
#print axioms CBetaE.matsumoto_identity
#check @CBetaE.proposition_2_4
#print axioms CBetaE.proposition_2_4
#check @CBetaE.proposition_2_4_unconditional
#print axioms CBetaE.proposition_2_4_unconditional
#check @CBetaE.proposition_2_8
#print axioms CBetaE.proposition_2_8
#check @CBetaE.proposition_2_8_unconditional
#print axioms CBetaE.proposition_2_8_unconditional
#check @CBetaE.moment_eq_paired
#print axioms CBetaE.moment_eq_paired
#check @CBetaE.antitoneOn_Gamma_product
#print axioms CBetaE.antitoneOn_Gamma_product
#check @CBetaE.arrayReductionConstant_eq_prod
#print axioms CBetaE.arrayReductionConstant_eq_prod
#check @CBetaE.selbergKernel_eq_source_integrand
#print axioms CBetaE.selbergKernel_eq_source_integrand
#check @CBetaE.orbitalArrayIntegral_eq
#print axioms CBetaE.orbitalArrayIntegral_eq
#check @CBetaE.rightOrbitalArrayIntegral_eq
#print axioms CBetaE.rightOrbitalArrayIntegral_eq
#check @CBetaE.iteratedArrayIntegral_left
#print axioms CBetaE.iteratedArrayIntegral_left
#check @CBetaE.iteratedArrayIntegral_right
#print axioms CBetaE.iteratedArrayIntegral_right
#check @CBetaE.lintegral_dixon_anderson
#print axioms CBetaE.lintegral_dixon_anderson
#check @CBetaE.orderedSelbergIntegral_eq
#print axioms CBetaE.orderedSelbergIntegral_eq
#check @CBetaE.branchingDensity_toReal_eq_limit
#print axioms CBetaE.branchingDensity_toReal_eq_limit
#check @CBetaE.Continuous.theorem_1_1
#print axioms CBetaE.Continuous.theorem_1_1
#check @CBetaE.Continuous.theorem_1_1_unconditional
#print axioms CBetaE.Continuous.theorem_1_1_unconditional
#check @CBetaE.Continuous.proposition_1_2
#print axioms CBetaE.Continuous.proposition_1_2
#check @CBetaE.Continuous.proposition_1_2_unconditional
#print axioms CBetaE.Continuous.proposition_1_2_unconditional
#check @CBetaE.Continuous.proposition_1_3
#print axioms CBetaE.Continuous.proposition_1_3
#check @CBetaE.Continuous.moment_two_eq_card_unconditional
#print axioms CBetaE.Continuous.moment_two_eq_card_unconditional
#check @CBetaE.Continuous.moment_limit_beta_two_unconditional
#print axioms CBetaE.Continuous.moment_limit_beta_two_unconditional
#check @CBetaE.Continuous.moment_limit_one_unconditional
#print axioms CBetaE.Continuous.moment_limit_one_unconditional
#check @CBetaE.Continuous.moment_limit_two_unconditional
#print axioms CBetaE.Continuous.moment_limit_two_unconditional
#check @CBetaE.Continuous.moment_limit_of_le_two_unconditional
#print axioms CBetaE.Continuous.moment_limit_of_le_two_unconditional
#check @CBetaE.Continuous.moment_eq_grid_sum_unconditional
#print axioms CBetaE.Continuous.moment_eq_grid_sum_unconditional
#check @CBetaE.Continuous.diagonalConstraints_iff_rowConstraints
#print axioms CBetaE.Continuous.diagonalConstraints_iff_rowConstraints
#check @CBetaE.Continuous.sourceDomain_iff
#print axioms CBetaE.Continuous.sourceDomain_iff
#check @CBetaE.Continuous.constrainedCoordinatesEquiv
#print axioms CBetaE.Continuous.constrainedCoordinatesEquiv
#check @CBetaE.Continuous.card_freeIndex
#print axioms CBetaE.Continuous.card_freeIndex
#check @CBetaE.Continuous.patternGridEquiv
#print axioms CBetaE.Continuous.patternGridEquiv
#check @CBetaE.Continuous.leadingCoefficient_two
#print axioms CBetaE.Continuous.leadingCoefficient_two
#check @CBetaE.Continuous.leadingCoefficient_pos
#print axioms CBetaE.Continuous.leadingCoefficient_pos
#check @CBetaE.Continuous.volume_region_sdiff_strictRegion
#print axioms CBetaE.Continuous.volume_region_sdiff_strictRegion
#check @CBetaE.Continuous.tendsto_pattern_weight_interior
#print axioms CBetaE.Continuous.tendsto_pattern_weight_interior
#check @CBetaE.Continuous.pattern_boundary_tightness
#print axioms CBetaE.Continuous.pattern_boundary_tightness
#check @CBetaE.Continuous.tendsto_pattern_mass
#print axioms CBetaE.Continuous.tendsto_pattern_mass
#check @CBetaE.Continuous.branchingDensity_parameter_comparison_strict_ennreal
#print axioms CBetaE.Continuous.branchingDensity_parameter_comparison_strict_ennreal
#check @CBetaE.Continuous.branchingDensity_le_gamma_inv
#print axioms CBetaE.Continuous.branchingDensity_le_gamma_inv
#check @CBetaE.Continuous.collapsed_branchingDensity_comparison_fails
#print axioms CBetaE.Continuous.collapsed_branchingDensity_comparison_fails
#check @CBetaE.Continuous.arrayDensity_parameter_comparison_ae
#print axioms CBetaE.Continuous.arrayDensity_parameter_comparison_ae
#check @CBetaE.Continuous.leadingCoefficient_comparison
#print axioms CBetaE.Continuous.leadingCoefficient_comparison
#check @CBetaE.Continuous.leadingCoefficient_le_gamma_volume
#print axioms CBetaE.Continuous.leadingCoefficient_le_gamma_volume
#check @CBetaE.Continuous.leadingCoefficient_one_integral
#print axioms CBetaE.Continuous.leadingCoefficient_one_integral
#check @CBetaE.Continuous.leadingCoefficient_two_integral
#print axioms CBetaE.Continuous.leadingCoefficient_two_integral
#check @CBetaE.Continuous.lemma_3_5
#print axioms CBetaE.Continuous.lemma_3_5
#check @CBetaE.Continuous.lemma_3_6
#print axioms CBetaE.Continuous.lemma_3_6
#check @CBetaE.Continuous.lemma_3_7
#print axioms CBetaE.Continuous.lemma_3_7
#check @CBetaE.Continuous.leadingCoefficient_eq_top_of_large_beta
#print axioms CBetaE.Continuous.leadingCoefficient_eq_top_of_large_beta
#print CBetaE.angleMeasure
#print CBetaE.torusMeasure
#print CBetaE.cbetaNormalization
#print CBetaE.cbetaDensity
#print CBetaE.characteristicPolynomial
#print CBetaE.partitionFunction
#print CBetaE.cbetaMoment
#print CBetaE.mixedMoment
#print CBetaE.jackMomentIntegrand
#print CBetaE.repeatedPoints
#print CBetaE.JPattern
#print CBetaE.IPattern
#print CBetaE.Signature
#print CBetaE.FixedTopPattern
#print CBetaE.Continuous.branchingDensity
#print CBetaE.Continuous.arrayDensity
#print CBetaE.Continuous.leadingCoefficient
#print CBetaE.Continuous.admissible
#print CBetaE.Continuous.region
#print CBetaE.Continuous.restore
#print CBetaE.Continuous.balancedMiddleRow

#synth IsProbabilityMeasure CBetaE.angleMeasure
#synth IsProbabilityMeasure (CBetaE.torusMeasure 0)
#synth Fintype (CBetaE.JPattern 1 1 1)
#synth Fintype (CBetaE.IPattern 1 1 1)

#check @fourier_coe_apply
#check @AddCircle.integral_haarAddCircle
#check @AddCircle.intervalIntegral_preimage
#check @Real.GammaSeq_tendsto_Gamma
#check @integral_withDensity_eq_integral_toReal_smul
