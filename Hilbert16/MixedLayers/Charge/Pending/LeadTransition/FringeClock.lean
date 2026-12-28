import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeClockAlgebra
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.PlanReserves
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The planned leading-clock decay margin -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The actual affine coefficients and the working side reserve give the leading clock its
budget margin. The ordinary offset only has to be small against the growing real leading scale. -/
theorem planned_affine_clock_energy (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (Z : Fin m → ℂ) (o : ℂ) (W : ℝ)
    (hW : (X.plan array R').working.minimumSideWeight ≤ W)
    (hlater : ∀ l, mixedLeadNode A < l → 0 ≤ (Z l).re)
    (hside : W * (∑ l ∈ Finset.univ.filter (mixedLeadNode A < ·), (Z l).re) ≤
      (Z (mixedLeadNode A)).re)
    (hs : 0 ≤ (Z (mixedLeadNode A)).re)
    (hord : ‖o‖ ≤ mixedLeadCoeff A * (Z (mixedLeadNode A)).re /
      (8 * (1 + max 0 t.budget))) :
    (t.budget + 1 / 2) * (Z (mixedLeadNode A)).re ≤
      ((max 0 t.budget + 1) / mixedLeadCoeff A - 1 / (8 * mixedLeadCoeff A)) *
        ((∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) * Z l) + o).re := by
  let c := clockCoefficients (A.clockExpression 0)
  let i := mixedLeadNode A
  have hcoeff : c = (mixedPrimary A).coefficient := by
    dsimp only [c]
    rw [(mixed_first_clock_primary A).choose_spec]
    rfl
  have hAi : c i = mixedLeadCoeff A := by rw [hcoeff]; rfl
  have hratio : (∑ l, |if l = i then 0 else c l / c i|) =
      ∑ l, |mixedRatioCoeff A l| := by
    rw [hcoeff]
    rfl
  have hweight : 4 * (1 + max 0 t.budget) *
      (1 + 2 * ∑ l, |if l = i then 0 else c l / c i|) ≤ W := by
    rw [hratio]
    exact (planned_clock_reserve X array R' t ht).trans hW
  have herror := affine_clock_real_error i c Z o (max 0 t.budget) W
    (by rw [hAi]; exact mixedLeadCoeff_pos A) (le_max_left _ _)
    (fun l hl => X.clock_lead 0 l hl) hlater hside hweight (by simpa only [hAi] using hord)
  rw [hAi] at herror
  have henergy := leading_energy_of_real_error (mixedLeadCoeff A) (max 0 t.budget)
    (Z i).re ((∑ l, (c l : ℂ) * Z l) + o).re (mixedLeadCoeff_pos A)
    (le_max_left _ _) hs herror
  refine le_trans ?_ henergy
  exact mul_le_mul_of_nonneg_right (by linarith [le_max_right (0 : ℝ) t.budget]) hs

end Hilbert16.MixedLayers.ChargeLeadTransition
