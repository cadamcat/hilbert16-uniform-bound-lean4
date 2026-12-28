import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.AnalyticSubtraction
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeBounds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# The derivative of the actual first-band barrier

The compatible common logarithms agree with the original determinations
on their rooms. The chain rule therefore differentiates the same full
barrier, retaining every later scale.
Source: 03-separation.tex:117–120,413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- On its original room, the common barrier has exactly the prescribed
determination formula, with only the current scale shifted inward. -/
theorem firstBandBiasedBarrier_eq_on_room (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).domain) (bias : ℂ → ℂ) (W K : ℝ) :
    firstBandBiasedBarrier T p bias W K z =
      scalePowerBarrier ((T.geometry.determination sign p).scale p z - bias z)
        (subtractiveLogLift ((T.geometry.determination sign p).logarithm p z) (bias z)) K -
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·),
          (T.geometry.determination sign p).scale r z := by
  have hsum : ∑ r ∈ Finset.univ.filter (p < ·), firstBandBiasedScale T p bias r z =
      ∑ r ∈ Finset.univ.filter (p < ·), (T.geometry.determination sign p).scale r z := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [firstBandBiasedScale, ite_eq_right (ne_of_gt (Finset.mem_filter.mp hr).2),
      firstBandScale, firstBandLog_eqOn E hp r sign hz, BandDetermination.scale]
  unfold firstBandBiasedBarrier
  rw [hsum]
  simp only [firstBandBiasedScale, firstBandBiasedLog, ite_true, firstBandScale,
    firstBandLog_eqOn E hp p sign hz, BandDetermination.scale, scalePowerBarrier]
  ring

/-- The full barrier derivative uses the actual original logarithmic
derivatives and the derivative of the same analytic bias. -/
theorem hasDerivAt_firstBandBiasedBarrier (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) {sign : Bool} {W K : ℝ}
    {bias : ℂ → ℂ} {z bias' : ℂ} (hz : z ∈ (T.geometry.room sign p).domain)
    (hbias : HasDerivAt bias bias' z)
    (hfloor : 3 ≤ ((T.geometry.determination sign p).logarithm p z).re)
    (hsmall : ‖bias z‖ ≤ 1) :
    HasDerivAt (firstBandBiasedBarrier T p bias W K)
      (((T.geometry.determination sign p).scale p z *
          deriv ((T.geometry.determination sign p).logarithm p) z - bias') *
        powerBarrierDerivativeFactor K
          (subtractiveLogLift ((T.geometry.determination sign p).logarithm p z) (bias z)) -
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·),
          (T.geometry.determination sign p).scale r z *
            deriv ((T.geometry.determination sign p).logarithm r) z) z := by
  let B := T.geometry.determination sign p
  let L := B.logarithm
  let later := Finset.univ.filter (p < ·)
  have hL : HasDerivAt (L p) (deriv (L p) z) z :=
    (firstBand_logarithm_analyticAt E sign hp hz p).differentiableAt.hasDerivAt
  have hfirst := hasDerivAt_scalePowerBarrier_subtractive K hL hbias hfloor hsmall
  have hsum : HasDerivAt (fun w => ∑ r ∈ later, B.scale r w)
      (∑ r ∈ later, B.scale r z * deriv (L r) z) z := by
    apply HasDerivAt.fun_sum (u := later) (A := fun r w => B.scale r w)
    intro r _
    have hlogr := (firstBand_logarithm_analyticAt E sign hp hz r).differentiableAt.hasDerivAt
    simpa only [B, L, BandDetermination.scale] using hlogr.cexp
  have hcombined := hfirst.sub (hsum.const_mul (W : ℂ))
  have heq : firstBandBiasedBarrier T p bias W K =ᶠ[𝓝 z]
      (fun w => scalePowerBarrier (Complex.exp (L p w) - bias w)
        (subtractiveLogLift (L p w) (bias w)) K - (W : ℂ) * ∑ r ∈ later, B.scale r w) := by
    filter_upwards [(bandRoom_domain_isOpen (T.geometry.room sign p)).mem_nhds hz] with w hw
    exact firstBandBiasedBarrier_eq_on_room E hp hw bias W K
  simpa only [B, L, BandDetermination.scale, powerBarrierDerivativeFactor] using
    hcombined.congr_of_eventuallyEq heq

end Hilbert16.PackageProofs.HolomorphicProxies
