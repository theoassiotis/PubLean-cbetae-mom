module

public import ComparatorDefinitions
import CBetaE.UnconditionalPaperTheorems
import CBetaE.Proposition13
import CBetaE.Lemma35
import CBetaE.BranchingDensityBound
import CBetaE.GammaProductMonotonicity

public section

open CBetaE CBetaE.Continuous MeasureTheory Filter Set
open scoped ENNReal Topology Classical

namespace CBetaEComparator

theorem theorem11 (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (h₂ : k = 2 → beta < 4 * (q : ℝ) ^ 2) (h₃ : 3 ≤ k → beta ≤ 2) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        cbetaMoment N k q beta hb) atTop (𝓝 (leadingCoefficient k q beta hb).toReal) ∧
      0 < leadingCoefficient k q beta hb ∧ leadingCoefficient k q beta hb < ⊤ := by
  exact theorem_1_1_unconditional k q hk hq beta hb h₂ h₃

theorem proposition12 (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ)
    (hbeta : beta ∈ admissible k q) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        cbetaMoment N k q beta hbeta.choose)
      atTop (𝓝 (leadingCoefficient k q beta hbeta.choose).toReal) := by
  exact proposition_1_2_unconditional k q hk hq beta hbeta

theorem proposition13 {q : ℕ} (hq : 0 < q) :
    admissible 1 q = Ioi 0 ∧
    admissible 2 q = Ioo 0 (4 * (q : ℝ) ^ 2) ∧
    ∀ k : ℕ, 3 ≤ k → Ioc (0 : ℝ) 2 ⊆ admissible k q ∧
      Ici (2 * (k : ℝ) * (q : ℝ) ^ 2) ∩ admissible k q = ∅ := by
  exact proposition_1_3 hq

theorem ensemble_mass_one (n : ℕ) {beta : ℝ} (hb : 0 < beta) :
    (∫ theta : Fin n → Angle, cbetaDensity beta hb theta ∂torusMeasure n) = 1 := by
  exact integral_cbetaDensity n hb

theorem beta_two_volume (k q : ℕ) : leadingCoefficient k q 2 twoPositive = volume (region k q) := by
  exact leadingCoefficient_two k q

theorem proposition23 (N k q : ℕ) {beta : ℝ} (hb : 0 < beta) (t : Fin k → Angle) :
    (mixedMoment (N := N) q beta hb t : ℂ) =
      jackEvaluation (2 / beta) (div_pos twoPositive hb)
        (rectangularSignature N (k * q)) (repeated q t) /
        ∏ j, unitPoint (t j) ^ (N * q) := by
  exact matsumoto_identity N k q hb t

theorem proposition24 (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q)
    {beta : ℝ} (hb : 0 < beta) :
    cbetaMoment N k q beta hb = ∑ a : JPattern N k q, a.val.toGTPattern.weight (2 / beta) := by
  exact proposition_2_4_unconditional N k q hN hk hq hb

theorem lemmas26_27 (N k q : ℕ) :
    ∃ S : JPattern N k q ≃ IPattern N k q,
      (∀ (a : JPattern N k q) (r : ℕ) (hr : r ≤ k * q) (j : Fin r),
        (S a).val.left.row r hr j = a.val.row r (leftRowBound hr) j) ∧
      (∀ (a : JPattern N k q) (r : ℕ) (hr : r ≤ k * q) (j : Fin r),
        (S a).val.right.row r hr j =
          a.val.entry (2 * (k * q) - r) (j.val + (k * q - r))
            (rightRowBound (k * q) r) (rightColumnBound hr j)) ∧
      (∀ (a : JPattern N k q) (beta : ℝ), 0 < beta → ∀ (i : ℕ) (hi : i < k * q),
        branchingProduct (2 / beta) (a.val.row (2 * (k * q) - i - 1) (upperEdgeLowerBound (k * q) i))
          (a.val.row (2 * (k * q) - i - 1 + 1) (upperEdgeUpperBound hi)) =
        branchingProduct (2 / beta) ((S a).val.right.row (i + 1) hi)
          (Fin.cons N (Fin.snoc ((S a).val.right.row i (Nat.le_of_lt hi)) 0))) := by
  refine ⟨momentPatternEquiv N k q, momentPatternEquiv_left, momentPatternEquiv_right, ?_⟩
  intro a beta hb i hi
  exact moment_weight_identity a hb i hi

theorem proposition28 (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q)
    {beta : ℝ} (hb : 0 < beta) :
    cbetaMoment N k q beta hb = ∑ b : IPattern N k q, b.val.weight (2 / beta) := by
  exact proposition_2_8_unconditional N k q hN hk hq hb

theorem lemma32_strict {n : ℕ} {delta delta' : ℝ}
    (hd : 0 < delta) (hd' : 0 < delta') (hdd : delta' ≤ delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hy1 : ∀ i, y i ≤ 1) (hz0 : ∀ i, 0 ≤ z i) :
    ENNReal.ofReal (Real.Gamma delta ^ n) * branchingDensity delta hd y z ≤
      ENNReal.ofReal (Real.Gamma delta' ^ n) * branchingDensity delta' hd' y z := by
  exact branchingDensity_parameter_comparison_strict_ennreal hd hd' hdd hi hy1 hz0

theorem lemma32_bound {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (hd1 : 1 ≤ delta) {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : CBetaE.Continuous.Interlaces y z) (hy1 : ∀ i, y i ≤ 1) (hz0 : ∀ i, 0 ≤ z i) :
    branchingDensity delta hd y z ≤ ENNReal.ofReal ((Real.Gamma delta ^ n)⁻¹) := by
  exact branchingDensity_le_gamma_inv hd hd1 hi hy1 hz0

theorem corollary33_comparison (k q : ℕ) {beta beta' : ℝ}
    (hb : 0 < beta) (hb' : 0 < beta') (hbb : beta ≤ beta') :
    leadingCoefficient k q beta hb ≤
      ENNReal.ofReal ((Real.Gamma (2 / beta') / Real.Gamma (2 / beta)) ^ ((k * q) ^ 2)) *
        leadingCoefficient k q beta' hb' := by
  exact leadingCoefficient_comparison k q hb hb' hbb

theorem corollary33_volume (k q : ℕ) {beta : ℝ}
    (hb : 0 < beta) (hb2 : beta ≤ 2) :
    leadingCoefficient k q beta hb ≤
      ENNReal.ofReal ((Real.Gamma (2 / beta) ^ ((k * q) ^ 2))⁻¹) * volume (region k q) ∧
    ENNReal.ofReal ((Real.Gamma (2 / beta) ^ ((k * q) ^ 2))⁻¹) * volume (region k q) < ⊤ := by
  exact ⟨leadingCoefficient_le_gamma_volume k q hb hb2,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_region_lt_top k q)⟩


theorem remark34 (q : ℕ) :
    AntitoneOn (fun t : ℝ => Real.Gamma t ^ (q ^ 2) *
      ∏ i : Fin q, Real.Gamma (t * ((i.val : ℝ) + 1)) /
        Real.Gamma (t * ((q : ℝ) + i.val + 1))) (Ioi 0) := by
  exact antitoneOn_Gamma_product q

theorem lemma35 {q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta) :
    (leadingCoefficient 1 q beta hb =
      ENNReal.ofReal (chamberConstant (2 / beta) q) *
        ∫⁻ z in chamber q, chamberWeight (2 / beta) z) ∧
    (leadingCoefficient 1 q beta hb = ENNReal.ofReal
      (∏ i : Fin q, Real.Gamma (((i.val : ℝ) + 1) * (2 / beta)) /
        Real.Gamma (((q : ℝ) + i.val + 1) * (2 / beta)))) ∧
    (leadingCoefficient 2 q beta hb =
      ENNReal.ofReal (chamberConstant (2 / beta) (2 * q)) *
        ∫⁻ t in {t | traceRow hq t ∈ chamber (2 * q)},
          chamberWeight (2 / beta) (traceRow hq t)) := by
  exact lemma_3_5 hq beta hb

theorem lemma36 {q : ℕ} (hq : 0 < q) : admissible 2 q = Ioo 0 (4 * (q : ℝ) ^ 2) := by
  exact lemma_3_6 hq

theorem lemma37 {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    Ici (2 * (k : ℝ) * (q : ℝ) ^ 2) ∩ admissible k q = ∅ := by
  exact lemma_3_7 hk hq

end CBetaEComparator

end
