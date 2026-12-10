module

public import CBetaE.CircularEnsemble
public import CBetaE.JackEvaluation
public import CBetaE.Frozen.Admissible
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The small carriers below expand the audited normalisations without
importing the Matsumoto, orbital-array, Selberg or asymptotic proofs. -/

@[expose] public section

open CBetaE MeasureTheory
open scoped ENNReal

namespace CBetaEComparator

/-- The same block ordering as CBetaE.JackAngles, at the audited revision. -/
def blockIndex (k q : ℕ) : Fin k × Fin (2 * q) ≃ Fin (2 * (k * q)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_left_comm k 2 q))

noncomputable def repeated {k : ℕ} (q : ℕ) (t : Fin k → Angle) :
    Fin (2 * (k * q)) → ℂ :=
  fun r => unitPoint (t ((blockIndex k q).symm r).1)

/-- The ordered unit chamber of Lemma 3.5. -/
def chamber (m : ℕ) : Set (Fin m → ℝ) :=
  {z | Antitone z ∧ ∀ i, 0 ≤ z i ∧ z i ≤ 1}

/-- The trace-q chart deletes the first entry and uses free-coordinate volume. -/
noncomputable def traceRow {q : ℕ} (hq : 0 < q) (t : Fin (2 * q - 1) → ℝ) : Fin (2 * q) → ℝ :=
  fun i => if hi : i.val = 0 then (q : ℝ) - ∑ j, t j else t ⟨i.val - 1, by omega⟩

noncomputable def chamberConstant (δ : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma δ ^ m / (∏ i : Fin m, Real.Gamma (((i.val : ℝ) + 1) * δ)) ^ 2

/-- The absolute Vandermonde agrees with the unsigned product on the chamber. -/
noncomputable def chamberWeight {m : ℕ} (δ : ℝ) (z : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i : Fin m, ∏ j : Fin m, if i < j then |z i - z j| else 1) ^ (2 * δ) *
    ∏ i : Fin m, z i ^ (δ - 1) * (1 - z i) ^ (δ - 1))

-- Share arithmetic witnesses so that both exported signatures use the
-- same constants, including in dependent row and column arguments.
theorem twoPositive : (0 : ℝ) < 2 := by norm_num

theorem leftRowBound {m r : ℕ} (hr : r ≤ m) : r ≤ 2 * m := by omega

theorem rightRowBound (m r : ℕ) : 2 * m - r ≤ 2 * m :=
  Nat.sub_le _ _

theorem rightColumnBound {m r : ℕ} (hr : r ≤ m) (j : Fin r) :
    j.val + (m - r) < 2 * m - r := by omega

theorem upperEdgeLowerBound (m i : ℕ) : 2 * m - i - 1 ≤ 2 * m :=
  (Nat.sub_le _ _).trans (Nat.sub_le _ _)

theorem upperEdgeUpperBound {m i : ℕ} (hi : i < m) :
    2 * m - i - 1 + 1 ≤ 2 * m := by omega

end CBetaEComparator

end
