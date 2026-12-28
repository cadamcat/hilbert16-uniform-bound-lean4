import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinSideWeight
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.InitialUses
/-! # The reserve for bin transitions and their Cauchy losses -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. The fold inequality used by `bin_sideWeight`, multiplied by the nonnegative
factor in `binDegreeSideWeight`, bounds the left side by that reserve. `plan_sideWeight` and
the nonnegativity of the other summand of `sideWeight` finish. The plan keeps the derivatives
of the initial source plan definitionally. Source: `02-flags.tex:602–615`; `08-mixed.tex:1132–1134`. -/
/-- Each requested bin transition has enough side weight for the value bound and every
requested Cauchy loss, with the reserve chosen before the test family.
Source: `02-flags.tex:602–615`; `08-mixed.tex:1132–1134,1138–1225`. -/
theorem MixedWeightedChart.bin_jet_sideWeight (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ (X.plan array R').working.transitions) :
    (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength (X.plan array R').working : ℝ))) *
      X.binDegreeWeight t ≤ (X.plan array R').working.minimumSideWeight := by
  classical
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have htW : t ∈ W.transitions := ht
  have hfold : X.binDegreeWeight t ≤
      W.transitions.foldr (fun u s => max (X.binDegreeWeight u) s) 0 := by
    have hlist : ∀ (l : List (TransitionRequest m)), t ∈ l →
        X.binDegreeWeight t ≤ l.foldr (fun u s => max (X.binDegreeWeight u) s) 0 := by
      intro l
      induction l with
      | nil => simp
      | cons u l ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | h
          · exact le_max_left _ _
          · exact (ih h).trans (le_max_right _ _)
    exact hlist W.transitions htW
  have hfactor : 0 ≤ 4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ)) := by
    positivity
  have hbin :
      (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ))) *
        X.binDegreeWeight t ≤ X.binDegreeSideWeight W :=
    mul_le_mul_of_nonneg_left hfold hfactor
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l :=
    Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hside :
      (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ))) *
        X.binDegreeWeight t ≤ X.sideWeight W := by
    unfold MixedWeightedChart.sideWeight
    refine le_add_of_le_of_nonneg ?_ (X.finalDegreeSideWeight_nonneg W)
    refine hbin.trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [maxTransitionBudget_nonneg W])
      (by positivity)) (by linarith [maxPrefixMass_nonneg W])) (by positivity))
      (by linarith [X.extraWeight_nonneg])
  exact hside.trans (X.plan_sideWeight array R')

end Hilbert16.MixedLayers
