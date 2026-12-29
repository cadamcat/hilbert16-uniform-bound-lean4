import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.CleanRoom.Calculus.SquareRealReads
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTreeFacts
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RealTimeComparisonGraph
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
/-! # The real branch along far real rays

The real branch of a regular square is close to its limiting root at the far columns of every tuned
family, and its positive real jets along the rays of ordinary strip tests are bounded by those of the
tests and by the smallest clock. In particular they are bounded at all far columns and small on every
window on which the jets of the tests are small.
Source: `04-calculus.tex:46–77,540–605,675–687,839–869,943–967`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

open private realTimeEquation_smoothAt realTimeFrame_eq from Hilbert16.CleanRoom.Calculus.RealTimeComparisonGraph

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The leading coefficient of an equation is its limiting equation near the ordinary point.
Source: `04-calculus.tex:197–221`. -/
theorem leadingCoefficient_eventually (P : OrdinaryImplicitProblem Tag F n q b u) (c : Fin q) :
    ∀ᶠ v in 𝓝 (Fin.append b u), ((P.equation c).coefficient true 0).value (Blueprint.complexify v) =
      (P.limitingEquation v c : ℂ) := by
  have own := ((P.equation c).coefficient true 0).coefficient_germ
  have zero := P.zero_coefficient c true
  have index : ((P.equation c).tree.array true).coeff (exponentOfCoordinates m 0) =
      ((P.equation c).tree.array true).coeff 0 := by rw [exponentOfCoordinates_zero]
  exact Germ.coe_eq.mp (own.trans (congrArg Subtype.val (index.trans zero.symm)))

/-- The leading coefficients are small near the ordinary point. -/
theorem leadingCoefficient_small (P : OrdinaryImplicitProblem Tag F n q b u) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ v in 𝓝 (Fin.append b u), ∀ c,
      ‖((P.equation c).coefficient true 0).value (Blueprint.complexify v)‖ ≤ ε := by
  refine Filter.eventually_all.mpr fun c => ?_
  have continuous := (continuous_apply c).continuousAt.comp P.limiting_analytic.continuousAt
  have limit : Tendsto (fun v => P.limitingEquation v c) (𝓝 (Fin.append b u)) (𝓝 0) := by
    have h : Tendsto (fun v => P.limitingEquation v c) (𝓝 (Fin.append b u))
        (𝓝 (P.limitingEquation (Fin.append b u) c)) := continuous
    rwa [P.limiting_zero] at h
  filter_upwards [leadingCoefficient_eventually P c, limit.eventually (ball_mem_nhds 0 positive)] with v eq near
  rw [eq, Complex.norm_real]
  exact (mem_ball_zero_iff.mp near).le

end Hilbert16.CleanRoom
