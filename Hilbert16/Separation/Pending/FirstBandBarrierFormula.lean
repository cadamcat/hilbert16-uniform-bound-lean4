import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BarrierDerivative
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.FreeCorrections
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.Pending.FirstBandCorrection
import Hilbert16.Separation.Pending.FirstBandLogAnalytic
import Hilbert16.Separation.TerminalBarrier
/-!
At the first band the terminal inward barrier is the biased determination
barrier, and its complex derivative is given by the chain rule.
Source: 03-separation.tex:117–120, 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/- Proof sketch. By `fullCoupledRateCorrection_eq_zero_of_firstBand` (all `r ≥ p`),
`terminalCoupledRate G i sign ub r = scale r` and
`terminalCoupledLogarithm G i sign ub p = logarithm p` (`subtractiveLogLift L 0 = L`:
`log (1 - 0 / exp L) = log 1 = 0`), as functions. So `terminalInwardBarrier` is
`fun w => scalePowerBarrier (exp (L w) - bias w) (subtractiveLogLift (L w) (bias w)) K
  - W * ∑ r > p, exp (L_r w)`. Differentiate the first term by
`hasDerivAt_scalePowerBarrier_subtractive K hL hbias hfloor hsmall` (with
`hL := (firstBand_logarithm_analyticAt (E i) sign hp hz p).differentiableAt.hasDerivAt`)
and the sum termwise (`HasDerivAt.cexp`, `HasDerivAt.sum`); unfold
`powerBarrierDerivativeFactor`. -/
/-- The derivative of the first-band terminal inward barrier.
Source: 03-separation.tex:117–120, 413–433. -/
theorem hasDerivAt_terminalInwardBarrier_firstBand (Q : CoupledQuantitativeControl G)
    (hp : p.val = 0) {i : ι} {sign : Bool} {ub W K : ℝ} {bias : ℂ → ℂ} {z bias' : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign p).domain)
    (hbias : HasDerivAt bias bias' z)
    (hfloor : 3 ≤ (((A.test i).geometry.determination sign p).logarithm p z).re)
    (hsmall : ‖bias z‖ ≤ 1) :
    HasDerivAt (terminalInwardBarrier G i sign ub W K bias)
      ((((A.test i).geometry.determination sign p).scale p z *
          deriv (((A.test i).geometry.determination sign p).logarithm p) z - bias') *
        powerBarrierDerivativeFactor K
          (subtractiveLogLift (((A.test i).geometry.determination sign p).logarithm p z)
            (bias z)) -
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·),
          ((A.test i).geometry.determination sign p).scale r z *
            deriv (((A.test i).geometry.determination sign p).logarithm r) z) z := by
  let B := (A.test i).geometry.determination sign p
  let L := B.logarithm
  let later := Finset.univ.filter (p < ·)
  have hcorrection (r : Fin m) (hr : p ≤ r) (w : ℂ) :
      fullCoupledRateCorrection G i ub r w = 0 :=
    fullCoupledRateCorrection_eq_zero_of_firstBand Q hp i ub r hr w
  have hrate (r : Fin m) (hr : p ≤ r) (w : ℂ) :
      terminalCoupledRate G i sign ub r w = B.scale r w := by
    rw [terminalCoupledRate, hcorrection r hr w, sub_zero]
  have hlog (w : ℂ) : terminalCoupledLogarithm G i sign ub p w = L p w := by
    rw [terminalCoupledLogarithm, hcorrection p le_rfl w, subtractiveLogLift]
    simp
    rfl
  have hsumRate (w : ℂ) :
      (∑ r ∈ Finset.univ.filter (p < ·), terminalCoupledRate G i sign ub r w) =
        ∑ r ∈ Finset.univ.filter (p < ·), B.scale r w := by
    apply Finset.sum_congr rfl
    intro r hr
    exact hrate r (Finset.mem_filter.mp hr).2.le w
  have hbarrier (w : ℂ) :
      terminalInwardBarrier G i sign ub W K bias w =
        scalePowerBarrier (B.scale p w - bias w)
          (subtractiveLogLift (L p w) (bias w)) K -
          (W : ℂ) * ∑ r ∈ later, B.scale r w := by
    simp only [terminalInwardBarrier, hrate p le_rfl w, hlog w]
    rw [hsumRate w]
  have hL : HasDerivAt (L p) (deriv (L p) z) z :=
    (firstBand_logarithm_analyticAt (E i) sign hp hz p).differentiableAt.hasDerivAt
  have hfirst : HasDerivAt
      (fun w => scalePowerBarrier (Complex.exp (L p w) - bias w)
        (subtractiveLogLift (L p w) (bias w)) K)
      ((Complex.exp (L p z) * deriv (L p) z - bias') *
        (1 - inverseLogPower K (subtractiveLogLift (L p z) (bias z)) +
          (K : ℂ) * inverseLogPower K (subtractiveLogLift (L p z) (bias z)) /
            subtractiveLogLift (L p z) (bias z))) z := by
    exact hasDerivAt_scalePowerBarrier_subtractive K hL hbias hfloor hsmall
  have hsum : HasDerivAt
      (fun w => ∑ r ∈ later, B.scale r w)
      (∑ r ∈ later, B.scale r z * deriv (L r) z) z := by
    apply HasDerivAt.fun_sum (u := later) (A := fun r w => B.scale r w)
    intro r hr
    have hlogr : HasDerivAt (L r) (deriv (L r) z) z :=
      (firstBand_logarithm_analyticAt (E i) sign hp hz r).differentiableAt.hasDerivAt
    simpa [B, L, BandDetermination.scale] using hlogr.cexp
  have hcombined := hfirst.sub (hsum.const_mul (W : ℂ))
  have hterminal : terminalInwardBarrier G i sign ub W K bias =ᶠ[𝓝 z]
      (fun w => scalePowerBarrier (Complex.exp (L p w) - bias w)
        (subtractiveLogLift (L p w) (bias w)) K -
        (W : ℂ) * ∑ r ∈ later, B.scale r w) :=
    Eventually.of_forall fun w => hbarrier w
  have hresult := hcombined.congr_of_eventuallyEq hterminal
  simpa [B, L, BandDetermination.scale, powerBarrierDerivativeFactor] using hresult

end Hilbert16.Separation
