module

public import Mathlib

@[expose] public section

namespace LuriaDelbruck

noncomputable def psi (gamma x : ℝ) : ℝ :=
  x * (x ^ (-gamma) - (x + 1) ^ (-gamma))

/-- The full positive-threshold conjecture, with the sequence indexed from zero. -/
def Conjecture : Prop :=
  ∃ threshold : ℕ → ℝ,
    (∀ i, 0 < threshold i ∧
      ∀ g : ℝ, 0 < g → (psi g (i + 1) = psi g (i + 2) ↔ g = threshold i)) ∧
    StrictAnti threshold ∧
    Filter.Tendsto threshold Filter.atTop (nhds 0) ∧
    (∀ i g, threshold (i + 1) < g → g < threshold i →
      (∀ n : ℕ, 1 ≤ n → n < i + 2 → psi g n < psi g (n + 1)) ∧
      (∀ n : ℕ, i + 2 ≤ n → psi g (n + 1) < psi g n)) ∧
    (∀ g, threshold 0 < g → ∀ n : ℕ, 1 ≤ n → psi g (n + 1) < psi g n)

/-- The positive-threshold conjecture of Pakes. -/
theorem conjecture : Conjecture := by
  sorry

end LuriaDelbruck
