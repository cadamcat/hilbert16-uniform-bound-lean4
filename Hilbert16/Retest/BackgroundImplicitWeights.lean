import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.HomogeneousReplay
/-!
# Actual implicit weights with background and formal directions

Nonnegative raw support makes exponent-zero extraction an ordinary germ
calculation. Background Taylor images of ambient coefficient jets and full
formal direction matrices define actual finite coefficient arrays. Their
coefficients give multilinear root weights with the selected ordinary root
and Jacobian normalization.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n k r : ℕ}

namespace CoefficientArray

variable {R : Type u} [CommRing R]

end CoefficientArray

variable {Context : Type v} {c d : OrdinaryChart Context}

namespace OrdinaryChartMap

/-- The actual coefficient array for a fixed root-slot assignment:
background-extracted ambient jets times all formal direction entries. -/
def backgroundDirectionCoefficient (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (k : ℕ) (α : Fin k → Fin r) (Q : CoefficientArray n (ChartGerm d)) :
    CoefficientArray n (ChartGerm c) :=
  CoefficientArray.constantHom n (ChartGerm c) (ChartGerm.taylorNormalization c k) *
    ∑ β : Fin k → Fin d.dimension,
      φ.taylorTransportHom Γ
          (CoefficientArray.coefficientMap (ChartGerm.iteratedJet (List.ofFn β)) Q) *
        ∏ j, M (β j) (α j)

/-- Actual multilinear root weights obtained from the defined finite
coefficient arrays, one vector equation component at a time. -/
def backgroundRootTerm (φ : OrdinaryChartMap c d) (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) (seed : FlagExponent n) (k : ℕ) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin r → ChartGerm c)
      (Fin r → ChartGerm c) :=
  MultilinearMap.pi (fun i => ∑ α : Fin k → Fin r,
    (MultilinearMap.mkPiRing (ChartGerm c) (Fin k)
      ((φ.backgroundDirectionCoefficient Γ M k α (Q i)).coeff seed)).compLinearMap
        (fun j => (LinearMap.proj (α j) :
          (Fin r → ChartGerm c) →ₗ[ChartGerm c] ChartGerm c)))

/-- Normalize the actual background and formal-matrix weights by the
selected ordinary inverse Jacobian. -/
def normalizedBackgroundRootTerm (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) (seed : FlagExponent n) (k : ℕ) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin r → ChartGerm c)
      (Fin r → ChartGerm c) :=
  (-J.symm.toLinearMap).compMultilinearMap (φ.backgroundRootTerm Γ M Q seed k)

@[simp]
theorem normalizedBackgroundRootTerm_apply (φ : OrdinaryChartMap c d)
    (Γ : PositiveChartIncrements n c d)
    (M : Fin d.dimension → Fin r → CoefficientArray n (ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d)) (seed : FlagExponent n) (k : ℕ)
    (v : Fin k → Fin r → ChartGerm c) :
    φ.normalizedBackgroundRootTerm Γ M J Q seed k v =
      -J.symm (φ.backgroundRootTerm Γ M Q seed k v) := rfl

end OrdinaryChartMap

end Hilbert16.Retest
