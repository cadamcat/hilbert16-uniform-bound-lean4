import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.LocalStateRootCharts
import Hilbert16.ScalarSubdivision.StateArgumentBalls
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateRootSelection
/-! # Nonvanishing and regular-root terminal argument rooms

The rooms of the regular box induction are the regular rooms, whose
simple-root branch keeps its state room. Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- The argument rooms used by the regular box induction. -/
abbrev StateTerminalRoom_reg {n r : ℕ} (E : BoundedAnalyticField (n + r + 1)) (ε : ℝ) :=
  Hilbert16.RegularSubdivision.RegularStateTerminalRoom E ε

/-- A nonzero baseline field value gives a regular nonvanishing room.
Source: 09-subdivision.tex:365–401. -/
theorem exists_stateNozeroRoom_reg {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hne : stateFieldValue E q.1 0 q.2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : StateTerminalRoom_reg E ε,
      R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) :=
  Hilbert16.RegularSubdivision.exists_regularStateNozeroRoom E q hD hne hε

/-- A compact-baseline point with a regular state derivative has a regular
room. Source: 09-subdivision.tex:365–401. -/
theorem exists_stateTerminalRoom_reg {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    {c : ℝ} (hc : 0 < c) (hm : c ≤ |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : StateTerminalRoom_reg E ε,
      R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) :=
  Hilbert16.RegularSubdivision.exists_regularStateTerminalRoom E q hD hc hm hε

end Hilbert16.ScalarSubdivision
