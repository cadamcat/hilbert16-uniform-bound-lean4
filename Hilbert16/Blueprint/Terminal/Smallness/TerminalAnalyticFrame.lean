import Hilbert16.Blueprint.Terminal.Presentations

/-!
# `TerminalAnalyticFrame`

One declaration of `Hilbert16.Blueprint.Terminal.Smallness`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Finite exponent lists and uniform larger analytic rooms are fixed before
the small geometric tolerance. No limiting slope or expansion order occurs
in this record. Source: 09-subdivision.tex:115–145,365–401,597–650;
10-terminal.tex:64–80. -/
structure TerminalAnalyticFrame where
  clockPowers : Finset ℚ
  statePowers : Finset ℤ
  profilePowers : Finset (ℚ × ℚ)
  profileCountBound : ℕ
  argumentCountBound : ℕ
  analyticBound : ℝ
  analyticBound_positive : 0 < analyticBound
  room : ℝ
  room_positive : 0 < room
  regularMargin : ℝ
  regularMargin_positive : 0 < regularMargin
  rateMargin : ℝ
  rateMargin_positive : 0 < rateMargin
