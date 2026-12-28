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
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ClockDecomposition
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeClock
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeClockAlgebra
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.PlanReserves
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RealDetuning
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Real affine-clock values at the planned expansion radius -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The planned affine-clock reserve controls the real first-clock error, including any
bounded motion charged to its ordinary remainder. -/
theorem planned_affine_clock_error (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R).working.transitions) (Z : Fin m → ℂ) (o : ℂ) (W : ℝ)
    (hW : (X.plan array R).working.minimumSideWeight ≤ W)
    (hlater : ∀ l, mixedLeadNode A < l → 0 ≤ (Z l).re)
    (hside : W * (∑ l ∈ Finset.univ.filter (mixedLeadNode A < ·), (Z l).re) ≤
      (Z (mixedLeadNode A)).re)
    (hord : ‖o‖ ≤ mixedLeadCoeff A * (Z (mixedLeadNode A)).re / (8 * (1 + max 0 t.budget))) :
    |((∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) * Z l) + o).re -
        mixedLeadCoeff A * (Z (mixedLeadNode A)).re| ≤
      mixedLeadCoeff A * (Z (mixedLeadNode A)).re / (4 * (1 + max 0 t.budget)) := by
  let c := clockCoefficients (A.clockExpression 0)
  have hcoeff : c = (mixedPrimary A).coefficient := by
    dsimp only [c]
    rw [(mixed_first_clock_primary A).choose_spec]
    rfl
  have hA : c (mixedLeadNode A) = mixedLeadCoeff A := by rw [hcoeff]; rfl
  have hratio : (∑ l, |if l = mixedLeadNode A then 0 else c l / c (mixedLeadNode A)|) =
      ∑ l, |mixedRatioCoeff A l| := by rw [hcoeff]; rfl
  have hweight : 4 * (1 + max 0 t.budget) *
      (1 + 2 * ∑ l, |if l = mixedLeadNode A then 0 else c l / c (mixedLeadNode A)|) ≤ W := by
    rw [hratio]
    exact (planned_clock_reserve X array R t ht).trans hW
  simpa only [hA] using affine_clock_real_error (mixedLeadNode A) c Z o (max 0 t.budget) W
    (by rw [hA]; exact mixedLeadCoeff_pos A) (le_max_left _ _)
    (X.clock_lead 0) hlater hside hweight (by simpa only [hA] using hord)

/-- A quarter relative first-clock error leaves at least half of its positive leading real
term, uniformly for every nonnegative budget. -/
theorem real_clock_lower_of_error {A s L B : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (herror : |L - A * s| ≤ A * s / (4 * (1 + B))) : A / 2 * s ≤ L := by
  have hquarter : A * s / (4 * (1 + B)) ≤ A * s / 4 :=
    div_le_div_of_nonneg_left (mul_nonneg hA hs) (by norm_num) (by nlinarith)
  have hlow := (abs_le.mp (herror.trans hquarter)).1
  nlinarith [mul_nonneg hA hs]

/-- The two planned reserves give the real first-clock lower bound, the real expansion
detuning and the leading decay energy from bounded effective remainders at the centre. -/
theorem planned_real_clock_values (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R).working.transitions)
    (Z : Fin m → ℂ) (L H oL oH : ℂ) (W : ℝ)
    (hW : (X.plan array R).working.minimumSideWeight ≤ W)
    (hL : L = (∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) * Z l) + oL)
    (hH : H = (∑ l, ((clockCoefficients (A.clockExpression 1) l -
      c₀ * clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * Z l) + oH)
    (hlater : ∀ l, mixedLeadNode A < l → 0 ≤ (Z l).re)
    (hs : 0 ≤ (Z (mixedLeadNode A)).re)
    (hside : W * (∑ l ∈ Finset.univ.filter (mixedLeadNode A < ·), (Z l).re) ≤
      (Z (mixedLeadNode A)).re)
    (hoL : ‖oL‖ ≤ mixedLeadCoeff A * (Z (mixedLeadNode A)).re / (8 * (1 + max 0 t.budget)))
    (hoH : ‖oH‖ ≤ (mixedLeadCoeff A * X.detuningRadius t / 4) * (Z (mixedLeadNode A)).re) :
    mixedLeadCoeff A / 2 * (Z (mixedLeadNode A)).re ≤ L.re ∧
      |H.re| ≤ X.detuningRadius t * L.re ∧
      (t.budget + 1 / 2) * (Z (mixedLeadNode A)).re ≤
        ((max 0 t.budget + 1) / mixedLeadCoeff A - 1 / (8 * mixedLeadCoeff A)) * L.re := by
  have herror : |L.re - mixedLeadCoeff A * (Z (mixedLeadNode A)).re| ≤
      mixedLeadCoeff A * (Z (mixedLeadNode A)).re / (4 * (1 + max 0 t.budget)) := by
    rw [hL]
    exact planned_affine_clock_error X array R t ht Z oL W hW hlater hside hoL
  have hlow := real_clock_lower_of_error (mixedLeadCoeff_pos A).le hs (le_max_left 0 t.budget) herror
  refine ⟨hlow, ?_, ?_⟩
  · rw [hH]
    exact real_detuning_le (mixedLeadNode A) _ Z oH _ _ W L.re (mixedLeadCoeff_pos A)
      (X.detuningRadius_pos t) (detuning_coeff_zero X) hlater hside
      ((planned_detuning_reserve X array R t ht).trans hW) hoH hlow
  · rw [hL]
    exact planned_affine_clock_energy X array R t ht Z oL W hW hlater hside hs hoL

end Hilbert16.MixedLayers.ChargeLeadTransition
