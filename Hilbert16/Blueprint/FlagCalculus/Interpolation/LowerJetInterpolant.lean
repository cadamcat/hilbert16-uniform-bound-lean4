import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `LowerJetInterpolant`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- A constructed ordinary test retains the actual formula, target and
lower jets, together with common full-strip bounds. The initial match has
all prescribed higher jets; the two final corrections preserve only the
requested lower jets. Source: 04-calculus.tex:711–786. -/
structure LowerJetInterpolant (Q : OrdinaryInterpolationRequest n b)
    (D : OrdinaryInterpolationDatum Q) (c c₀ C : ℝ) where
  coefficient : ℕ → Space n
  evenCorrection : Space n
  oddCorrection : Space n
  initial_match : ∀ a, a ≤ Q.matchOrder → ∀ j,
    realJet a (fun u => interpolationInitial D c c₀ coefficient u j) D.anchor =
      (D.jet a j : ℂ)
  coefficient_bound : ∀ a, 0 < a → a ≤ Q.matchOrder →
    ‖coefficient a‖ ≤ C * (c₀ * ‖D.jet 0 - b‖ + interpolationJetSize D)
  correction_bound : ‖evenCorrection‖ + ‖oddCorrection‖ ≤
    C * (1 + Q.targetError) * |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2)
  test : OrdinaryTest n b Q.derivativeOrder
  domain : test.domain = interpolationStrip Q.width
  start : test.start = D.anchor - Q.backstep
  width : test.halfWidth = Q.width
  formula : ∀ z j, test.value z j = interpolationInitial D c c₀ coefficient z j +
    (evenCorrection j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder) z +
    (oddCorrection j : ℂ) * interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder) z
  target : test.value (interpolationPoint D) = D.target
  lower_jets : ∀ a, a ≤ Q.lowerOrder → ∀ j,
    realJet a (fun u => (test.real_reference u j : ℂ)) D.anchor = (D.jet a j : ℂ)
  ordinary_range : ∀ z ∈ interpolationStrip Q.width, test.value z ∈ Q.room.larger
  value_bound : ∀ z ∈ interpolationStrip Q.width, ‖test.value z‖ ≤ C
  derivative_bound : ∀ a, 0 < a → a ≤ Q.derivativeOrder + 1 → ∀ j z,
    z ∈ interpolationStrip Q.width →
    ‖complexPathJet a (fun w => test.value w j) z‖ ≤ C * interpolationAmplitude D c₀
  taylor_error : ∀ j (u v : ℝ), (u : ℂ) + Complex.I * v ∈ interpolationStrip Q.width →
    ‖test.value ((u : ℂ) + Complex.I * v) j -
      realTaylor Q.derivativeOrder (fun w => (test.real_reference w j : ℂ)) u v‖ ≤
        C * interpolationAmplitude D c₀ * |v| ^ (Q.derivativeOrder + 1)
