import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.AnalyticSubtraction
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# Analyticity of the full first-band barrier

The prescribed lifted logarithm stays in the positive half-plane after
the small inward subtraction. Its power quotient and full later-scale sum
are therefore holomorphic on the actual first-band room union.
Source: 03-separation.tex:117–120,413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The full corrected barrier is holomorphic on every actual root room
where the bias is analytic and small and the raw lift has a positive floor. -/
theorem firstBandBiasedBarrier_analyticAt (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) {bias : ℂ → ℂ} {z : ℂ}
    (hz : ∃ sign, z ∈ (T.geometry.room sign p).domain)
    (hbias : AnalyticAt ℂ bias z) (hfloor : 3 ≤ (firstBandLog T p p z).re)
    (hsmall : ‖bias z‖ ≤ 1) (W K : ℝ) :
    AnalyticAt ℂ (firstBandBiasedBarrier T p bias W K) z := by
  have hrelative : ‖bias z‖ / Real.exp (firstBandLog T p p z).re ≤ 1 / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (firstBandLog T p p z).re]
  have hcurrent := firstBandBiasedScale_analyticAt E hp hz hbias p
  have hlog := firstBandBiasedLog_analyticAt E hp hz hbias hrelative p
  have hpositive : 0 < (firstBandBiasedLog T p bias p z).re := by
    simpa only [firstBandBiasedLog, ite_true] using
      subtractiveLogLift_re_pos hfloor hsmall
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl hpositive)
  have hden : AnalyticAt ℂ (fun w => Complex.exp
      ((K : ℂ) * Complex.log (firstBandBiasedLog T p bias p w))) z :=
    (analyticAt_const.mul (hlog.clog hslit)).cexp
  have hsum : AnalyticAt ℂ
      (fun w => ∑ l ∈ Finset.univ.filter (p < ·), firstBandBiasedScale T p bias l w) z := by
    apply (Finset.analyticAt_sum (Finset.univ.filter (p < ·))
      fun l _ => firstBandBiasedScale_analyticAt E hp hz hbias l).congr
    exact Eventually.of_forall fun w => by simp only [Finset.sum_apply]
  exact (hcurrent.sub (analyticAt_const.mul hsum)).sub
    (hcurrent.div hden (Complex.exp_ne_zero _))

end Hilbert16.PackageProofs.HolomorphicProxies
