import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore
import Hilbert16.AdditiveA.Pending.ChargeBoundedInfinite
import Hilbert16.AdditiveA.Pending.ChargeRoomOpen
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The slow primitive decomposition of the charge coefficients of the damped passage
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The slow primitive decomposition of the charge coefficients of the damped passage on the clock
rooms `(θ₀, s₀, α₀)` and the bounded room of fraction `7/4` with imaginary bound `κ`.
Source: `06-additive.tex:729–960,970–976,1162–1208,1279–1434`. -/
theorem exists_additiveA_slow_primitives_of_charge_coeffs {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) :
    AdditiveASlowChargeParts P c' θ₀ s₀ α₀ κ C := by
  unfold AdditiveASlowChargeParts
  intro d r room
  obtain ⟨prefactors, fringe, formal, infinite, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_additiveA_slow_core_of_charge_coeffs P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C
  have hroom : IsOpen room := isOpen_additiveAChargeRoom C _ _ _
  have hθ₁ : 1 ≤ θ₀ := by linarith [le_max_left (1 : ℝ) L.geometry.threshold]
  have hbd := fun upper =>
    exists_chargeBounded_transition_of_infinite (s₀ := s₀) (additiveASlowDenominator_pos S) hθ₁
      (le_of_eq rfl) (by norm_num : (8 : ℝ) < 128) hroom (prefactors upper) (fringe upper)
      (formal upper) (infinite upper) (h2 upper) (h5 upper) (h6 upper) (h8 upper) (h9 upper)
      (h10 upper)
  choose bP bF hbP1 hbP2 using hbd
  exact ⟨prefactors, fringe, formal, infinite, bP, bF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hbP1, hbP2⟩

end Hilbert16.AdditiveA
