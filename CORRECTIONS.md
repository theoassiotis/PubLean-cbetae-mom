# Corrections, proof alternatives and scope

The locations refer to arXiv:2011.10323v3. These entries distinguish printed issues from alternative proofs and limitations of formalised scope.

## C01 — right-row indices in the proof of Proposition 1.2

**Location.** Section 3.1, source lines 439 and 443. The first argument of the right factor $\phi_{M+1,M+2}$ is printed with index M, so its length is M. The argument must be the row of length M+1, paired with the endpoint extension of the row of length M. Equation (15) at line 410 already has these correct indices. `CBetaE/Frozen/ContinuousArrayDensity.lean` and `CBetaE/PatternWeightLimit.lean` use the dimensionally consistent expression. The coefficient and final limit agree with equation (15).

## C02 — comparison at collision strata in Lemma 3.2

**Location.** Section 3.2, lines 455–463. The first assertion is written on weakly interlacing rows, including undefined quotients at collisions. With the implemented extended-real density, take M=1, y=(0), x=(0,0), δ=1 and δ′=1/2. The normalized comparison would imply 1≤0. `Continuous.collapsed_branchingDensity_comparison_fails` in `CBetaE/DensityBoundaryConvention.lean` proves this failure. `Continuous.branchingDensity_parameter_comparison_strict_ennreal` proves the comparison on strict rows, and `Continuous.arrayDensity_parameter_comparison_ae` gives the array version almost everywhere. The full weak-domain δ≥1 bound remains valid. The collision set is null, so Corollary 3.3 and the coefficient conclusions retain their stated integral scope.

## C03 — empty terminal product in Lemma 3.2's proof

**Location.** Line 491. In the final product, the trailing factor $y_i-x_{M+1}$ occurs only for i<M. The preceding inner product is empty when i=M. The checked comparison is proved from its actual factored product in `CBetaE/BranchingBaseBounds.lean` and `CBetaE/BranchingParameterComparison.lean`. The bound and integral corollary follow with this empty-product reading.

## C04 — right orbital integral subscript

**Location.** Line 546 in the proof of Lemma 3.5. The arguments have lengths M+1 and M+2, so the density subscript is $(M+1,M+2)$. The printed $(M,M+1)$ is inconsistent with these lengths. `rightArrayEdge` in `CBetaE/TriangularArrayIntegral.lean` and `rightOrbitalArrayIntegral_eq` in `CBetaE/RightOrbitalArrayIntegral.lean` use the required lengths and yield the constants in Lemma 3.5.

## C05 — weighted boundary mass in Proposition 1.2

**Location.** The footnote at line 433. A lower-dimensional set has fewer lattice points, but its weights can increase near collisions. The proof supplies a quantitative weighted boundary estimate using local integrals and disjoint sampling balls in `CBetaE/SourceSamplingMass.lean`, `CBetaE/GridBoundaryTightness.lean` and `CBetaE/PatternBoundaryTightness.lean`. This is an alternative complete justification of the same limit, with precisely the coefficient-finiteness condition.

## C06 — ambient divergence in Lemma 3.7

**Location.** Lines 879–889. Divergence on a single fixed lower-dimensional slice alone does not imply ambient divergence. `CBetaE/OffEndpointDivergence.lean` integrates infinite normal slices over a positive-volume family of tangential parameters using Tonelli's theorem. `Continuous.lemma_3_7` proves the printed closed threshold β≥2kq² for the original coefficient. The auxiliary claim of exact full-density singular order is only partially represented by the sufficient lower bound used here.

## C07 — separated products on the collision boundary

**Location.** Lines 532–538. Cancelling powers across edges requires a strict or almost-everywhere interpretation for the implemented representative. For example, at δ=1/2 with right rows (0) and (1/2,0), the original product contains a zero within-row factor times divergent cross factors and is zero. The cancelled right expansion has infinite cross and endpoint powers with positive remaining factors. `CBetaE/EndpointBranchingDensity.lean` proves the needed identities on strict rows, and `CBetaE/SourceAtomProducts.lean` preserves the normalized source products. Separate literal whole-side expanded exports remain outside the formalised scope. Integral results use the nullity of the collision boundary.

## C08 — scope of the Fourier representation

**Location.** Section 3.3, lines 1012–1026. The unqualified Fourier expression needs a parameter range and inversion convention. At q=1, β=4, the coefficient is infinite by `Continuous.lemma_3_6`, so the printed display cannot be an equality of ordinary complex Lebesgue integrals throughout its displayed range. The chamber formula is proved. Fourier inversion, Andréief/Hankel, Painlevé V, de Bruijn/Pfaffian, and spline representations remain outside the implemented scope. The Painlevé equation alone does not select the normalized solution and determinant-to-sigma transformation. These exclusions have no effect on the proved finite moment formula or asymptotic results.
