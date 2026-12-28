import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.DivergesOfRatioOne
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
# `sameHeight_transfer_aux`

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

theorem sameHeight_transfer_aux {si sj ti tj : ℕ → ℝ} {N : ℕ}
    (hsi : ∀ q, 0 < si q) (hsj : ∀ q, 0 < sj q)
    (_htj : ∀ q, 0 < tj q)
    (hdivS : Tendsto sj atTop atTop)
    (hsN : ∀ᶠ q in atTop, si q ≤ (Real.exp^[N]) (sj q))
    (hab : Tendsto (fun q => ti q / si q) atTop (𝓝 1))
    (hba : Tendsto (fun q => tj q / sj q) atTop (𝓝 1)) :
    ∃ M, ∀ᶠ q in atTop, ti q ≤ (Real.exp^[M]) (tj q) := by
  have e1 : ∀ᶠ q in atTop, ti q ≤ 2 * si q :=
    (eventually_ratio_lt_two hsi hab).mono fun q hq => le_of_lt hq
  have e2 : ∀ᶠ q in atTop, sj q ≤ 2 * tj q :=
    (eventually_ratio_gt_half hsj hba).mono fun q hq => by linarith
  have hdivT : Tendsto tj atTop atTop := diverges_of_ratio_one' hsj hdivS hba
  have hEtj : Tendsto (fun q => (Real.exp^[N]) (tj q)) atTop atTop :=
    (tendsto_exp_iterate_atTop' N).comp hdivT
  have hEetj : Tendsto (fun q => Real.exp ((Real.exp^[N]) (tj q))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hEtj
  have gro : ∀ᶠ q in atTop,
      2 * Real.exp ((Real.exp^[N]) (tj q)) ≤
        Real.exp (Real.exp ((Real.exp^[N]) (tj q))) :=
    hEetj.eventually eventually_two_mul_le_exp
  have lad : ∀ᶠ q in atTop,
      (Real.exp^[N]) (2 * tj q) ≤ Real.exp ((Real.exp^[N]) (tj q)) :=
    hdivT.eventually (exp_iterate_double_le' N)
  have monoN := monotone_exp_iterate' N
  refine ⟨N.succ.succ, ?_⟩
  filter_upwards [e1, hsN, e2, lad, gro] with q h1 hN h2 hlad hgro
  have m1 : (Real.exp^[N]) (sj q) ≤ (Real.exp^[N]) (2 * tj q) := monoN h2
  calc ti q ≤ 2 * si q := h1
    _ ≤ 2 * (Real.exp^[N]) (sj q) := mul_le_mul_of_nonneg_left hN (by norm_num)
    _ ≤ 2 * (Real.exp^[N]) (2 * tj q) := mul_le_mul_of_nonneg_left m1 (by norm_num)
    _ ≤ 2 * Real.exp ((Real.exp^[N]) (tj q)) := mul_le_mul_of_nonneg_left hlad (by norm_num)
    _ ≤ Real.exp (Real.exp ((Real.exp^[N]) (tj q))) := hgro
    _ = (Real.exp^[N.succ.succ]) (tj q) := by simp only [Function.iterate_succ_apply']
