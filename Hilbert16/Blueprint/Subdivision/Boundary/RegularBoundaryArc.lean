import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Challenge

/-!
# `RegularBoundaryArc`

One declaration of `Hilbert16.Blueprint.Subdivision.Boundary`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A simple regular analytic arc with a connected parameter interval.
Source: 09-subdivision.tex:670–681,688–714. -/
structure RegularBoundaryArc where
  interval : Set ℝ
  interval_open : IsOpen interval
  interval_connected : IsPreconnected interval
  interval_nonempty : interval.Nonempty
  curve : ℝ → Plane
  analytic : AnalyticOnNhd ℝ curve interval
  injective : Set.InjOn curve interval
  regular : ∀ t ∈ interval, deriv curve t ≠ 0
