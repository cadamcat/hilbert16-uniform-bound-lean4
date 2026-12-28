import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.InverseScaleBounds
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.QuantitativeLocalInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-!
# Power bounds on the independent variables

At fixed original free inputs the square map returns the physical
ordinary variables and the exogenous variables. Its inverse derivative
in the latter block holds the entire physical block fixed.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

/-- The prescribed exponents of the neighborhoods and derivative
bounds are common to all record accuracies.
Source: `05-elimination.tex:649–673`. -/
structure Powers where
  availableSource : ℕ
  inverseJacobian : ℕ
  forward : ℕ → ℕ
  record : ℕ → ℕ
  inverseSource : ℕ
  image : ℕ
  inverseDerivative : ℕ → ℕ

namespace Layout

variable (L : Layout C e r)

/-- Vary the exogenous coordinates on the physical image of the
square map. Source: `05-elimination.tex:352–383,646–649,943–968`. -/
def inverseRecords (a : ℕ) (g : Space (X.n + e) → Space (X.n + e))
    (y : Space (X.n + e)) : Space e →L[ℝ] Space r :=
  fderiv ℝ (fun v => L.output a (g (Fin.append (sourceBlock y) v))) (unknownBlock y)

/-- One member of a family. Both forward bounds, the source ball
and the inverse on a power image ball use the given exponents. When
no derivative accuracy is requested the inverse alone is retained.
Source: `05-elimination.tex:184–201,636–673,935–968`. -/
def Bounds (ρ : ℕ → ℝ) (order : ℕ) (powers : Powers) (accuracy : Option ℕ) : Prop :=
  ∃ c a₀ a₁ K : ℝ, 0 < c ∧ 0 < a₀ ∧ 0 < a₁ ∧ 0 < K ∧
  ∀ᶠ a in atTop,
    let rad := c * ρ a ^ powers.availableSource
    let srad := a₀ * ρ a ^ powers.inverseSource
    let irad := a₁ * ρ a ^ powers.image
    let z := L.anchor a
    let f := L.square a
    ball z rad ⊆ L.domain a ∧ ball z srad ⊆ L.domain a ∧
    (∀ y ∈ ball z rad, ∀ j, 1 ≤ j → j ≤ max order 2 →
      ‖iteratedFDeriv ℝ j f y‖ ≤ K * (ρ a ^ powers.forward j)⁻¹ ∧
      ‖iteratedFDeriv ℝ j (L.output a) y‖ ≤ K * (ρ a ^ powers.record j)⁻¹) ∧
    (fderiv ℝ f z).IsInvertible ∧
    ‖(fderiv ℝ f z).inverse‖ ≤ K * (ρ a ^ powers.inverseJacobian)⁻¹ ∧
    ∃ B : PowerInverse f z (ρ a) srad irad K order powers.inverseJacobian
        powers.inverseDerivative K,
      ∀ p, accuracy = some p → ∀ y ∈ ball (f z) irad,
        ‖L.inverseRecords a B.inverse y‖ ≤ K * ρ a ^ p

/-- Power-small displacement of the actual records, in their original
order. Source: `05-elimination.tex:643–649,943–950`. -/
def RecordError (ρ : ℕ → ℝ) (reference : ℕ → Space r) (accuracy : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
    ‖L.record (E.anchors.point a) - reference a‖ ≤ K * ρ a ^ accuracy

/-- The finite-dimensional inverse estimate on this very chart.
Powers depend only on the derivative request and the three input
exponents. Constants are chosen after the family member.
Source: `05-elimination.tex:184–229,653–659`. -/
theorem inverse_powers (order a c : ℕ) (b : ℕ → ℕ) (ho : 1 ≤ order) :
    ∃ (s i : ℕ) (v : ℕ → ℕ),
      ∀ {I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (ρ : NumericalWidth) (h : InverseScaleBounds ρ L.square L.anchor order a c b),
      ∃ cs ci K : ℝ, 0 < cs ∧ 0 < ci ∧ 0 < K ∧
        ∀ᶠ t in atTop, ball (L.anchor t) (cs * ρ.value t ^ s) ⊆ h.domain t ∧
          Nonempty (PowerInverse (L.square t) (L.anchor t) (ρ.value t)
            (cs * ρ.value t ^ s) (ci * ρ.value t ^ i) (2 * h.constant) order c v K) := by
  obtain ⟨s, i, v, estimate⟩ :=
    Hilbert16.Blueprint.Packages.quantitative_local_inverse order a c b ho
  exact ⟨s, i, v, fun {_ _ _ _ _} L ρ h => estimate _ ρ L.square L.anchor h⟩

end Layout

#print axioms Layout.inverse_powers

end Hilbert16.CleanRoom
