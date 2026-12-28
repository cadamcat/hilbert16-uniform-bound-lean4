import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-!
# Fringe, formal and infinite-anchor coefficients of a slow expansion

For one term: the fringe coefficient of `Q⁻¹ ^ j` is the outer coefficient at the inner kernels; the coefficient
of `q⁻¹ ^ jq` of its formal fringe coefficient is the coefficient of `s ^ jq` of the outer formal series composed
with the inner formal series (both truncated at order `jq`, which does not change that coefficient), and the
canonical formal coefficient is its Taylor coefficient in `ζ` at `0`; the infinite-anchor coefficient of
`ζ₀ ^ α₀ ζ₁ ^ α₁` is the Taylor coefficient of the outer coefficient at the infinite-anchor profile polynomials
of the inner kernels. For an expansion the coefficients of one prefactor are the sums over its terms.
Source: `06-additive.tex:1005–1020,1173–1196,1299–1335`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeTerm

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- The inner kernels of a term at the anchor `R`. -/
def args (t : SlowChargeTerm d r θ₀ α₀ room upper) (R : ℝ) (q z : ℂ) (w : ComplexSpace a) :
    ComplexSpace t.slots :=
  fun i => (t.inner i).inner R q z w

/-- The fringe coefficient of `Q⁻¹ ^ j` of a term. -/
def fringeCoeff (t : SlowChargeTerm d r θ₀ α₀ room upper) (j : ℕ) (R : ℝ) (q : ℂ)
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) : ℂ :=
  t.outer.outer j q ζ w (t.args R q (ζ 0) w)

/-- The coefficient of `q⁻¹ ^ jq` of the formal fringe coefficient of `Q⁻¹ ^ jQ` of a term, as a function of
the small and bounded arguments. -/
def formalSeries (t : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ)
    (p : (Fin 5 → ℂ) × ComplexSpace a) : ℂ :=
  iteratedDeriv jq (fun s : ℂ => ∑ k ∈ Finset.range (jq + 1),
      t.outer.outerFormal jQ k p.1 p.2
        (fun i => ∑ l ∈ Finset.range (jq + 1), (t.inner i).innerFormal l (p.1 0) p.2 * s ^ l) *
        s ^ k) 0 / (jq.factorial : ℂ)

/-- The canonical formal coefficient of `Q⁻¹ ^ jQ q⁻¹ ^ jq ζ ^ κ` of a term. -/
def formalCoeff (t : SlowChargeTerm d r θ₀ α₀ room upper) (jQ jq : ℕ) (κ : Fin 5 → ℕ)
    (w : ComplexSpace a) : ℂ :=
  smallTaylorCoeff (t.formalSeries jQ jq) (0, w) κ

/-- The outer coefficient of `Q⁻¹ ^ jQ` at the infinite-anchor profile polynomials of order `N` of the inner
kernels, as a function of the profile ratios `(ζ₀, ζ₁)` and the bounded arguments. -/
def infiniteSlice (t : SlowChargeTerm d r θ₀ α₀ room upper) (jQ N : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ)
    (p : (Fin 2 → ℂ) × ComplexSpace a) : ℂ :=
  t.outer.outer jQ q ![p.1 0, p.1 1, ζ' 0, ζ' 1, ζ' 2] p.2
    (fun i => ∑ l ∈ Finset.range N, (t.inner i).innerInfinite l q p.2 * p.1 0 ^ l)

/-- The infinite-anchor profile coefficient of `ζ₀ ^ α₀ ζ₁ ^ α₁` of the fringe coefficient of `Q⁻¹ ^ jQ` of a
term. -/
def infiniteCoeff (t : SlowChargeTerm d r θ₀ α₀ room upper) (jQ : ℕ) (α : Fin 2 → ℕ) (q : ℂ)
    (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) : ℂ :=
  smallTaylorCoeff (t.infiniteSlice jQ (α 0 + 1) q ζ') (0, w) α

end SlowChargeTerm

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- The terms of one prefactor. -/
def termsOf (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) :
    Finset (Fin E.count) :=
  Finset.univ.filter fun t => (E.term t).prefactor = π

/-- The prefactors of an expansion. -/
def prefactors (E : SlowChargeExpansion d r θ₀ α₀ room upper) : Finset (ℤ × ℤ × ℕ × ℕ) :=
  Finset.univ.image fun t => (E.term t).prefactor

/-- The fringe coefficients of an expansion. -/
def fringe (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) (j : ℕ) (R : ℝ)
    (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ t ∈ E.termsOf π, (E.term t).fringeCoeff j R q ζ w

/-- The canonical formal coefficients of an expansion. -/
def formal (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) (jQ jq : ℕ)
    (κ : Fin 5 → ℕ) (w : ComplexSpace a) : ℂ :=
  ∑ t ∈ E.termsOf π, (E.term t).formalCoeff jQ jq κ w

/-- The infinite-anchor profile coefficients of an expansion. -/
def infinite (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) (jQ : ℕ)
    (α : Fin 2 → ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ t ∈ E.termsOf π, (E.term t).infiniteCoeff jQ α q ζ' w

end SlowChargeExpansion

end Hilbert16.AdditiveB
