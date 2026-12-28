import Hilbert16.AdditiveA.ChargeData
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Charge terms of a bounded inner clock in a lifted logarithm of the outer clock

On the fringe of a later band the outer clock `Q` of a bounded inner clock is reached through a
logarithm `Λ` whose imaginary part is not bounded: the actual small arguments are those of
`Q^{-1/d} = e^{-Λ/d}` and `log Q = Λ`, not those of the principal logarithm of `e^Λ`. This file writes
the fringe term, the bounded formal term and the infinite-anchor profile term of one charge in such a
lifted logarithm. At a real `Λ` they are the terms at `Q = e^Λ`.

Source: `06-additive.tex:1211–1252,1316–1320,1385–1400`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {a : ℕ}

/-- The five analytic small arguments at an inner clock `q` in a lifted logarithm `Λ` of the outer
clock: `e^{(log q - Λ)/d}`, `e^{(log q - Λ)/d} (Λ - log q)`, `e^{-Λ/d} Λ`, `e^{-Λ/d} log q`,
`e^{-log q/d} log q`. Source: `06-additive.tex:1211–1252`. -/
def chargeLiftedArguments (d : ℕ) (q Λ : ℂ) : Fin 5 → ℂ :=
  ![Complex.exp ((Complex.log q - Λ) / d),
    Complex.exp ((Complex.log q - Λ) / d) * (Λ - Complex.log q),
    Complex.exp (-Λ / d) * Λ, Complex.exp (-Λ / d) * Complex.log q,
    Complex.exp (-Complex.log q / d) * Complex.log q]

/-- The prefactor `q^{α/d} e^{βΛ/d} (log q)^e Λ^f` of the index `π = (α, β, e, f)` in a lifted
logarithm `Λ` of the outer clock. Source: `06-additive.tex:1173–1196`. -/
def chargeLiftedPrefactor (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (q Λ : ℂ) : ℂ :=
  chargePower d π.1 q * Complex.exp ((π.2.1 : ℂ) * Λ / d) * Complex.log q ^ π.2.2.1 *
    Λ ^ π.2.2.2

/-- The fringe term of one charge in a lifted logarithm `Λ` of the outer clock:
`∑_π π(q, Λ) ∑_{j < J} c_{π,j}(R, q, ζ(q, Λ), w) e^{-jΛ}`. At a real `Λ` it is
`chargeFringeTerm` at `Q = e^Λ`. Source: `06-additive.tex:1173–1183`. -/
def chargeLiftedFringeTerm (d : ℕ) (prefactors : Finset (ℤ × ℤ × ℕ × ℕ))
    (fringe : ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (J : ℕ) (R : ℝ) (q Λ : ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ π ∈ prefactors, chargeLiftedPrefactor d π q Λ *
    ∑ j ∈ Finset.range J,
      fringe π j R q (chargeLiftedArguments d q Λ) w * Complex.exp (-Λ) ^ j

/-- The truncated bounded formal term of one charge in a lifted logarithm `Λ` of the outer clock:
`∑_π e^{βΛ/d} Λ^f ∑_{κ₀ + κ₁ < N} c_{π,κ}(q, w) (e^{-Λ/d})^{κ₀} (e^{-Λ/d} Λ)^{κ₁}`. At a real `Λ` it
is `chargeBoundedTerm` at `Q = e^Λ`. Source: `06-additive.tex:1385–1400`. -/
def chargeLiftedBoundedTerm (d N : ℕ) (prefactors : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (q Λ : ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ π ∈ prefactors, Complex.exp ((π.1 : ℂ) * Λ / d) * Λ ^ π.2 *
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
      c π ![i, j] q w * Complex.exp (-Λ / d) ^ i * (Complex.exp (-Λ / d) * Λ) ^ j

/-- The infinite-anchor profile term of one charge in a lifted logarithm `Λ` of the outer clock, at
profile order and `Q⁻¹`-degree `L`: the fringe term with each fringe coefficient replaced by its
profile Taylor polynomial of order `L` with infinite-anchor jets, truncated at `e^{-LΛ}`.
Source: `06-additive.tex:1389–1396`. -/
def chargeLiftedProfileTerm (d L : ℕ) (prefactors : Finset (ℤ × ℤ × ℕ × ℕ))
    (infinite : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (q Λ : ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ π ∈ prefactors, chargeLiftedPrefactor d π q Λ *
    ∑ j ∈ Finset.range L,
      chargeProfileSum L (infinite π j) q (chargeLiftedArguments d q Λ) w * Complex.exp (-Λ) ^ j

namespace AdditiveChargeData

variable {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- The proportional cutoff of the `Q⁻¹`-order below which the Gevrey tails of the fringe
coefficients of one charge are geometric: the least `1 / (8 max 1 G)` over its prefactors, with `G`
the constant of `fringe_gevrey` (and at most `1`). Source: `06-additive.tex:1401–1410`. -/
def liftedProportion (X : AdditiveChargeData K model) (word : List (Fin a)) (upper : Bool)
    (n : ℕ) : ℝ := by
  classical
  exact ((X.prefactors word upper n).image fun π =>
    1 / (8 * max 1 (X.fringe_gevrey word upper n π).choose)).fold min 1 id

end AdditiveChargeData

end Hilbert16.AdditiveA
