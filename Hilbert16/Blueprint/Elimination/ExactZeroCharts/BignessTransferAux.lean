import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.EventuallyRatioGtHalf
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.EventuallyRatioLtTwo
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.EventuallyTwoMulLeExp
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.ExpIterateDoubleLe
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.MonotoneExpIterate
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.TendstoExpIterateAtTop
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `bigness_transfer_aux`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

theorem bigness_transfer_aux {si sj ti tj : ℕ → ℝ} {M : ℕ}
    (hsi : ∀ q, 0 < si q) (hsj : ∀ q, 0 < sj q)
    (hdivS : Tendsto sj atTop atTop)
    (hbig : ∀ᶠ q in atTop, (Real.exp^[M.succ.succ]) (sj q) < si q)
    (hij : Tendsto (fun q => ti q / si q) atTop (𝓝 1))
    (hjj : Tendsto (fun q => tj q / sj q) atTop (𝓝 1)) :
    ∀ᶠ q in atTop, (Real.exp^[M]) (tj q) < ti q := by
  have egtI : ∀ᶠ q in atTop, si q / 2 < ti q := eventually_ratio_gt_half hsi hij
  have eltJ : ∀ᶠ q in atTop, tj q < 2 * sj q := eventually_ratio_lt_two hsj hjj
  have hESj : Tendsto (fun q => (Real.exp^[M]) (sj q)) atTop atTop :=
    (tendsto_exp_iterate_atTop' M).comp hdivS
  have hEESj : Tendsto (fun q => Real.exp ((Real.exp^[M]) (sj q))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hESj
  have lad : ∀ᶠ q in atTop,
      (Real.exp^[M]) (2 * sj q) ≤ Real.exp ((Real.exp^[M]) (sj q)) :=
    hdivS.eventually (exp_iterate_double_le' M)
  have gro : ∀ᶠ q in atTop,
      2 * Real.exp ((Real.exp^[M]) (sj q)) ≤
        Real.exp (Real.exp ((Real.exp^[M]) (sj q))) :=
    hEESj.eventually eventually_two_mul_le_exp
  have hbigM : ∀ᶠ q in atTop,
      Real.exp (Real.exp ((Real.exp^[M]) (sj q))) < si q := by
    simpa only [Function.iterate_succ_apply'] using hbig
  have monoM := monotone_exp_iterate' M
  filter_upwards [egtI, eltJ, lad, gro, hbigM] with q hgt hlt hlad hgro hbigq
  have m1 : (Real.exp^[M]) (tj q) ≤ (Real.exp^[M]) (2 * sj q) := monoM (by linarith [hlt])
  have chain : 2 * (Real.exp^[M]) (tj q) < si q := by
    calc 2 * (Real.exp^[M]) (tj q) ≤ 2 * (Real.exp^[M]) (2 * sj q) :=
          mul_le_mul_of_nonneg_left m1 (by norm_num)
      _ ≤ 2 * Real.exp ((Real.exp^[M]) (sj q)) :=
          mul_le_mul_of_nonneg_left hlad (by norm_num)
      _ ≤ Real.exp (Real.exp ((Real.exp^[M]) (sj q))) := hgro
      _ < si q := hbigq
  linarith [chain, hgt]
