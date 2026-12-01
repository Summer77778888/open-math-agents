import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Schur monomial count conjecture for OEIS A181480

Source: https://oeis.org/A181480
Credit: @Summer77778888
-/

namespace OMA.S_oeis_a181480

/-- The coefficient sequence A181480, with index zero at the constant term. -/
noncomputable def a (n : ℕ) : ℚ :=
  let x : PowerSeries ℚ := PowerSeries.X
  PowerSeries.coeff n (((1 - x) ^ 8 * (1 - x ^ 2) ^ 28)⁻¹)

/-- A weight occurs in the Schur polynomial exactly when some semistandard tableau
of that shape has that weight. Tableau entries `0` through `7` label the eight variables. -/
def Occurs (shape : YoungDiagram) (weight : Fin 8 → ℕ) : Prop :=
  ∃ tableau : SemistandardYoungTableau shape,
    (∀ c ∈ shape.cells, tableau c.1 c.2 < 8) ∧
    ∀ i : Fin 8, weight i = (shape.cells.filter fun c => tableau c.1 c.2 = i.val).card

/-- A term is counted once per shape and exponent vector, as in the monomial support. -/
def Terms (n : ℕ) : Type :=
  {p : YoungDiagram × (Fin 8 → ℕ) //
    p.1.cells.card = n ∧ p.1.rowLens.length ≤ 8 ∧ Occurs p.1 p.2}

/-- The source compares the degree `n` count with `a (n - 1)` for positive `n`. -/
theorem main : ∀ n : ℕ, 0 < n → a (n - 1) = (Nat.card (Terms n) : ℚ) := by
  sorry

end OMA.S_oeis_a181480
