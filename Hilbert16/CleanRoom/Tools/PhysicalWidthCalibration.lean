import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.UnitOrders
import Hilbert16.CleanRoom.WidthDerivative
import Hilbert16.Retest.PrefixSupport
/-! # Calibration of a strict width at a bounded transverse displacement -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {w : StageWidth I}

/-- For a strict regular width, a displacement bounded by a fixed
multiple of the width changes it by a vanishing relative amount,
when it keeps all free inputs fixed. -/
theorem Regular.ratio_of_bounded_displacement (reg : w.Regular I)
    (calculus : Packages.FormulaPacketClosure source)
    {x y : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ}
    (track : Tracks I.anchors.point I.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ I.field.core.realDomain)
    (free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a)
    (small : Tendsto (fun a => y a - x a) atTop (𝓝 0))
    (positive : ∀ᶠ a in atTop, 0 < w.current I (x a))
    {K : ℝ} (hK : 0 < K) (bound : ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * w.current I (x a)) :
    Tendsto (fun a => w.current I (y a) / w.current I (x a)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have loss : 0 < ε/(2*K) := div_pos he (by positivity)
  filter_upwards [reg.derivative_segment calculus (power := 1) (by decide)
    track inside free small loss,positive,bound] with a ha hp hb
  have variation : |w.current I (y a) - w.current I (x a)| ≤ (ε/(2*K)) * dist (y a) (x a) := by
    simpa only [Real.dist_eq,pow_one] using ha.2.2
  rw [Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  apply (div_lt_iff₀ hp).mpr
  calc |w.current I (y a) - w.current I (x a)|
      ≤ (ε/(2*K)) * dist (y a) (x a) := variation
    _ ≤ (ε/(2*K)) * (K * w.current I (x a)) := mul_le_mul_of_nonneg_left hb loss.le
    _ = ε/2 * w.current I (x a) := by field_simp [hK.ne'] <;> ring
    _ < ε * w.current I (x a) := mul_lt_mul_of_pos_right (half_lt_self he) hp

/-- A pure strict monomial needs no additional analytic unit or
divisor moderation in a transverse thickness request. -/
theorem pure_regular_moderate (I : Endpoint source) (γ : Space I.m)
    (strict : 0 < exponentOfCoordinates I.m γ) :
    let w : StageWidth I := ⟨γ,strict,.const 1⟩
    w.Regular I ∧ w.moderateUnit I := by
  dsimp only
  refine ⟨regular_of_log _ _ (Or.inl rfl),?_⟩
  apply PacketFormula.moderateDivisors_of_zero
  exact PacketFormula.zero_const_orders _ _

#print axioms Regular.ratio_of_bounded_displacement
#print axioms pure_regular_moderate

end Hilbert16.CleanRoom.Width
