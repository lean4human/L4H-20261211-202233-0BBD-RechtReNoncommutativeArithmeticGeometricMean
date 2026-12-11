import Mathlib

open scoped Matrix.Norms.L2Operator

noncomputable def rechtReOrderedProduct {n d k : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (indices : Fin k → Fin n) :
    Matrix (Fin d) (Fin d) ℝ :=
  (List.ofFn (fun j => A (indices j))).prod

noncomputable def rechtReWithoutReplacementMean {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℝ := by
  classical
  exact ((Nat.factorial (n - k) : ℝ) / (Nat.factorial n : ℝ)) •
    Finset.univ.sum (fun indices : Fin k → Fin n =>
      if Function.Injective indices then rechtReOrderedProduct A indices else 0)

noncomputable def rechtReWithReplacementMean {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((n : ℝ) ^ k)⁻¹) •
    Finset.univ.sum (fun indices : Fin k → Fin n => rechtReOrderedProduct A indices)

/-- The first inequality in Recht and Ré's Conjecture 3.1. -/
def wishpool_target_prop : Prop :=
  ∀ (n d k : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ),
    0 < n → 0 < d → k ≤ n → (∀ i, (A i).PosSemidef) →
    ‖rechtReWithoutReplacementMean A k‖ ≤ ‖rechtReWithReplacementMean A k‖
