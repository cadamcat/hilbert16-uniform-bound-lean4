import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.DivergesOfRatioOne
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.RatioOfTrackingDiverges
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.SaturatedTransfer
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.TrackedHierarchyTendstoZero
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `_root_.Hilbert16.Blueprint.PacketRegimeWitness.of_tracking_perturbation`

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

/-- Any admissible point sequence `pts` that tracks `A.point` in point distance,
scale distance, and background distance inherits a saturated `FlagSequence` and
forms a genuine `PacketRegimeWitness C` with `.point = pts`.
Source: `02-flags.tex:17–71`; `05-elimination.tex:1106–1135`. -/
def _root_.Hilbert16.Blueprint.PacketRegimeWitness.of_tracking_perturbation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketRegimeWitness C)
    (pts : ℕ → Space (n + k)) (hadm : ∀ q, pts q ∈ C.realDomain)
    (hdist : Tendsto (fun q => dist (pts q) (A.point q)) atTop (𝓝 0))
    (hscale : Tendsto (fun q => dist (C.realScaleFunction (pts q))
      (C.realScaleFunction (A.point q))) atTop (𝓝 0))
    (hbg : Tendsto (fun q => dist (C.realBackgroundFunction (pts q))
      (C.realBackgroundFunction (A.point q))) atTop (𝓝 0)) :
    PacketRegimeWitness C := by
  have hAscale : ∀ q i, A.flag.scale q i = C.realScaleFunction (A.point q) i := by
    intro q i
    rw [A.flag_scale q i, C.realScale_identity (A.point q) (A.admissible q) i]
  have hAbg : ∀ q i, A.flag.background q i = C.realBackgroundFunction (A.point q) i := by
    intro q i
    have hbi := congrArg Complex.re (C.realBackground_identity (A.point q) (A.admissible q) i)
    simpa [A.flag_background q i] using hbi
  have hscale_pos : ∀ q i, 0 < C.realScaleFunction (pts q) i := by
    intro q i
    rw [C.realScale_identity (pts q) (hadm q) i]
    exact Real.exp_pos _
  have hratio : ∀ i, Tendsto (fun q => C.realScaleFunction (pts q) i / A.flag.scale q i)
      atTop (𝓝 1) := by
    intro i
    apply ratio_of_tracking_diverges' (fun q => A.flag.positive q i) (A.flag.diverges i)
    have hle : ∀ q, dist (C.realScaleFunction (pts q) i) (A.flag.scale q i) ≤
        dist (C.realScaleFunction (pts q)) (C.realScaleFunction (A.point q)) := by
      intro q
      rw [hAscale q i]
      exact dist_le_pi_dist (C.realScaleFunction (pts q)) (C.realScaleFunction (A.point q)) i
    exact squeeze_zero (fun _ => dist_nonneg) hle hscale
  have hbg_conv : Tendsto (fun q => C.realBackgroundFunction (pts q))
      atTop (𝓝 A.flag.backgroundLimit) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp hbg (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp A.flag.background_converges (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with q hq1 hq2
    have hAbgq : A.flag.background q = C.realBackgroundFunction (A.point q) :=
      funext (hAbg q)
    rw [hAbgq] at hq2
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at hq1
    calc dist (C.realBackgroundFunction (pts q)) A.flag.backgroundLimit
        ≤ dist (C.realBackgroundFunction (pts q)) (C.realBackgroundFunction (A.point q)) +
            dist (C.realBackgroundFunction (A.point q)) A.flag.backgroundLimit :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hq1 hq2
      _ = ε := add_halves ε
  have hdep : ∀ q i, i ∉ Set.range F.freeNode →
      Real.log (C.realScaleFunction (pts q) i) =
        ∑ l, F.coefficient i l * C.realScaleFunction (pts q) l +
          C.realBackgroundFunction (pts q) i := by
    intro q i hi
    have hfl := (C.flag_identity true C.firstBand (C.realLift (pts q))
      (fun r => (pts q r : ℂ)) (C.realLogarithm (pts q) (hadm q))
      (C.realBackground (pts q) (hadm q))).2 i hi
    have hre := congrArg Complex.re hfl
    have hlog : Real.log (C.realScaleFunction (pts q) i) =
        (C.realLogarithm (pts q) (hadm q) i).value.re := by
      rw [C.realScale_identity (pts q) (hadm q) i, Real.log_exp]
    rw [hlog]
    simpa [C.realScale_identity (pts q) (hadm q), Complex.mul_re, Complex.exp_re,
      C.real_logarithm_values (pts q) (hadm q),
      C.realBackground_identity (pts q) (hadm q)] using hre
  let Tflag : FlagSequence F :=
    { scale := fun q => C.realScaleFunction (pts q)
      positive := hscale_pos
      diverges := fun i => diverges_of_ratio_one' (fun q => A.flag.positive q i)
        (A.flag.diverges i) (hratio i)
      hierarchy := fun i l hil => tracked_hierarchy_tendsto_zero
        (fun q => A.flag.positive q l) (fun q => A.flag.positive q i)
        (fun q => hscale_pos q i) (hratio l) (A.flag.hierarchy i l hil) (hratio i)
      background := fun q => C.realBackgroundFunction (pts q)
      backgroundLimit := A.flag.backgroundLimit
      background_converges := hbg_conv
      exact_dependency := hdep }
  have hord_conv : Tendsto (fun q => fun l : Fin n => pts q (Fin.castAdd k l)) atTop (𝓝 b) := by
    rw [tendsto_pi_nhds]
    intro l
    have hAl := (tendsto_pi_nhds.mp A.ordinary_converges) l
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp hdist (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp hAl (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at hq1
    have hle : dist (pts q (Fin.castAdd k l)) (A.point q (Fin.castAdd k l)) ≤
        dist (pts q) (A.point q) :=
      dist_le_pi_dist (pts q) (A.point q) (Fin.castAdd k l)
    calc dist (pts q (Fin.castAdd k l)) (b l)
        ≤ dist (pts q (Fin.castAdd k l)) (A.point q (Fin.castAdd k l)) +
            dist (A.point q (Fin.castAdd k l)) (b l) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hle hq1) hq2
      _ = ε := add_halves ε
  exact
    { point := pts
      admissible := hadm
      ordinary_converges := hord_conv
      flag := Tflag
      flag_saturated := saturated_transfer A.flag Tflag hratio A.flag_saturated
      flag_scale := fun q i => C.realScale_identity (pts q) (hadm q) i
      flag_background := fun q i => by
        have hbi := congrArg Complex.re (C.realBackground_identity (pts q) (hadm q) i)
        exact hbi.symm }
