import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixLate
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AbsentRoomGrowth
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.BoxNear
import Hilbert16.OneRateLayers.Pending.CentralAnalyticOuter
import Hilbert16.OneRateLayers.Pending.CentralRoomGrowth
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialPolarJetBound
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.LayerPlanFits
import Hilbert16.OneRateLayers.Pending.LayerPointMotion
import Hilbert16.OneRateLayers.Pending.LayerTerminalRawJet
import Hilbert16.OneRateLayers.Pending.PassageJetBound
import Hilbert16.OneRateLayers.Pending.PrefixJetIdentity
import Hilbert16.OneRateLayers.Pending.PrefixLateRoomGrowth
import Hilbert16.OneRateLayers.Pending.PrefixWeightedRoomGrowth
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.Pending.SourceLoss.ScaleLoss
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-!
# Pointwise logarithmic jet bounds for layer raw functions on loss domains
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Transport of the jet of a lifted evaluation along an equality of lifted functions. -/
private theorem rawJetBounds_cast_jet {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/-- Transport of a representative along an equality of lifted functions keeps its domain. -/
private theorem rawJetBounds_cast_domain {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.domain r = g₂.domain (h ▸ r) := by
  cases h
  rfl

/-- Transport of a representative along an equality of lifted functions keeps its value. -/
private theorem rawJetBounds_cast_value {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.value r = g₂.value (h ▸ r) := by
  cases h
  rfl

/-- Every independent jet of the constant zero function is zero. -/
private theorem rawJetBounds_zero_fun {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl

/-- Central raw jets on their evaluation domains agree with the independent jets of the central
layer passage at the test input. -/
theorem sourceLoss_central_jet_eq_of_mem_domain (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : layerLabelCentral X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ layerCentralDomain Φ (layerChartData A) ∧
      ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z =
        complexIndependentJet wd
          (fun x => layerComplexJet Φ C word ((layerChartData A).point x)) (T.input z) := by
  have hraw : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word := by
    change layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word
    by_cases hroot : j.val = 0
    · have hidx : j.castSucc = 0 := by
        apply Fin.ext
        change j.val = 0
        exact hroot
      unfold layerRaw
      rw [if_pos hidx]
    · rcases hc with hzero | ⟨hnotabsent, hlead⟩
      · exact (hroot hzero).elim
      · have hidx : j.castSucc ≠ 0 := by
          intro h
          apply hroot
          have hv := congrArg Fin.val h
          simpa using hv
        have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
        have hle : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val := hlead
        have hprefix : layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
            (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ =
            layerCentral Φ (layerChartData A) word := by
          unfold layerPrefixRaw
          exact dif_pos hle
        unfold layerRaw
        rw [if_neg hidx, if_neg hnotabsent, dif_neg hlast]
        exact hprefix
  let evCentral : LiftedEvaluation (layerCentral Φ (layerChartData A) word)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : evCentral.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    rawJetBounds_cast_jet hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := evCentral.locally_represented z hz
  have hlocalAt := hlocal z ⟨hWz, hz⟩
  refine ⟨hlocalAt.1, ?_⟩
  intro wd
  have hjet := hlocalAt.2 wd
  rw [hjetCast] at hjet
  exact hjet

/-- Prefix raw jets on their evaluation domains agree with the independent jets of the prefix
raw value at the test input. -/
theorem sourceLoss_prefix_jet_eq_of_mem_domain (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : layerLabelPrefix X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ layerPrefixDomain X C word (layerChartData A) j.val ∧
      ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z =
        complexIndependentJet wd
          (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) (T.input z) := by
  have hle : ¬((⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val) :=
    not_le.mpr hp.2.2
  have hraw : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ := by
    change layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ = _
    unfold layerRaw
    have hidx : j.castSucc ≠ 0 := by
      intro h
      apply hp.1
      simpa using congrArg Fin.val h
    have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
    rw [ite_eq_right hidx, ite_eq_right hp.2.1, dite_eq_right hlast]
  let EvPrefix : LiftedEvaluation (layerPrefixRaw X C hC A word (layerChartExtension A)
      (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : EvPrefix.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    rawJetBounds_cast_jet hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := EvPrefix.locally_represented z hz
  have hlocalAt := hlocal z ⟨hWz, hz⟩
  have hfun := (layerPrefixRaw.eq_1 X C hC A word (layerChartExtension A) (layerChartData A)
    (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).trans (dite_eq_right hle)
  refine ⟨?_, fun wd => ?_⟩
  · have hdom : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).domain r =
        layerPrefixDomain X C word (layerChartData A) j.val :=
      (rawJetBounds_cast_domain hfun r).trans rfl
    rw [← hdom]
    exact hlocalAt.1
  · have hval : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).value r =
        layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α :=
      (rawJetBounds_cast_value hfun r).trans rfl
    have hjet := hlocalAt.2 wd
    rw [hjetCast, hval] at hjet
    exact hjet

/-- Absent raw jets vanish on their evaluation domains. -/
theorem sourceLoss_absent_jet_eq_zero_of_mem_domain (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (ha : layerLabelAbsent X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z = 0 := by
  intro wd
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hroot : label.1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change j.val = 0 at hv
    exact ha.1 hv
  have habsent : labelAbsent (layerTree X C A word) sign label := ha.2
  let g := (layerCore X C hC A word).raw sign label
  have hraw : g = zeroLifted (FlagLift F) (n + k) := by
    dsimp [g]
    change layerRaw Φ (layerChartData A) word (layerTree X C A word) _ sign label = _
    simp only [layerRaw, if_neg hroot, if_pos habsent]
  obtain ⟨W, r, _, hW, _, hlocal⟩ := (Ev.raw sign label).locally_represented z hz
  have hjet := (hlocal z ⟨hW, hz⟩).2 wd
  have hvalue : g.value r = fun _ => (0 : ℂ) := by
    calc
      g.value r = (zeroLifted (FlagLift F) (n + k)).value
          (hraw ▸ r) :=
        rawJetBounds_cast_value hraw r
      _ = fun _ => (0 : ℂ) := rfl
  calc
    (Ev.raw sign label).jet wd z =
        complexIndependentJet wd (g.value r) (T.input z) := hjet
    _ = 0 := by
      rw [hvalue]
      exact congrFun (rawJetBounds_zero_fun wd) (T.input z)

/-- Logarithmic jet bound for late prefix functions from `layerPrefixLate_ball`. -/
theorem sourceLoss_prefixLate_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (Nw : ℕ) (j : Fin m) (α : Space j.val)
    (hl : (layerLeadNode A).val < j.val) (hσ : layerInverseIndex A < j.val) :
    ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
        (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| +
          logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) x₀) ≤
            Kl * s + Kl := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
    layerPrefixLate_ball X C word A j α hl hσ
  have hC₀0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hq : 0 < ε₀ / C₀ ^ (m + 1) := div_pos hε₀ (pow_pos hC₀0 _)
  obtain ⟨Kc, hKc0, hKc⟩ := exists_expBall_logJetBound (d := n + k) Nw
    (min 1 (ε₀ / C₀ ^ (m + 1))) M (c + ((m : ℝ) + 1)) (lt_min one_pos hq) (min_le_left _ _) hM
    (add_nonneg hc (by positivity))
  refine ⟨Kc, hKc0, ?_⟩
  intro s hs x₀ hx₀ hsc wd hwd
  have hW : ∀ l : Fin m, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp s ∧
      |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
    intro l hl'
    have h := hsc l hl'
    have hnn := logPlusNorm_nonneg (flagScales (layerChartExtension A) x₀ l)
    have hre : |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by linarith
    have hlpn : logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s := by
      linarith [abs_nonneg (flagScales (layerChartExtension A) x₀ l).re]
    exact ⟨norm_le_exp_of_logPlusNorm hlpn, hre⟩
  obtain ⟨hana, hbd⟩ := hball (Real.exp s) s (Real.one_le_exp hs) hs x₀ hx₀
    (fun l hl' => (hW l hl').1) (fun l hl' => (hW l hl').2)
  have hsub : min 1 (ε₀ / C₀ ^ (m + 1)) * Real.exp (-((c + ((m : ℝ) + 1)) * s)) ≤
      ε₀ * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) := by
    have h1 : Real.exp (-((c + ((m : ℝ) + 1)) * s)) =
        Real.exp (-(c * s)) / Real.exp s ^ (m + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    have h2 : ε₀ * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) =
        ε₀ / C₀ ^ (m + 1) * Real.exp (-((c + ((m : ℝ) + 1)) * s)) := by
      rw [h1, mul_pow]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
  refine hKc s hs (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) x₀
    (hana.mono (Metric.ball_subset_ball hsub)) ?_ wd hwd
  intro x hx
  refine (hbd x (Metric.ball_subset_ball hsub hx)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs

/-- Radius comparison for the weighted prefix bidisk at `exp s`. -/
private lemma sourceLoss_wprefix_radius_comparison {C₀ ε₀ ε L s c' : ℝ} {p : ℕ}
    (hC₀ : 1 ≤ C₀) (hε₀ : 0 < ε₀) (hεle : ε ≤ ε₀ / (2 * C₀ ^ (p + 1)))
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hLe : L ≤ Real.exp s) (hc' : (p : ℝ) + 2 ≤ c') :
    ε * Real.exp (-(c' * s)) ≤ ε₀ / ((C₀ * Real.exp s) ^ (p + 1) * (1 + L)) := by
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hE1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hE0 : 0 < Real.exp s := Real.exp_pos s
  have hCE : 0 < C₀ * Real.exp s := mul_pos hC0 hE0
  have hD1 : 0 < (C₀ * Real.exp s) ^ (p + 1) * (1 + L) :=
    mul_pos (pow_pos hCE _) (by linarith)
  have hden : 0 < 2 * C₀ ^ (p + 1) := mul_pos two_pos (pow_pos hC0 _)
  have h1 : Real.exp (-(c' * s)) ≤ Real.exp (-(((p : ℝ) + 2) * s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hs))
  have hEpow : Real.exp s ^ (p + 2) = Real.exp (((p : ℝ) + 2) * s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hG : Real.exp (-(((p : ℝ) + 2) * s)) * Real.exp s ^ (p + 2) = 1 := by
    rw [hEpow, ← Real.exp_add]
    simp
  have hG0 : 0 ≤ Real.exp (-(((p : ℝ) + 2) * s)) := (Real.exp_pos _).le
  have hQ0 : 0 ≤ ε₀ / (2 * C₀ ^ (p + 1)) := div_nonneg hε₀.le hden.le
  have hQmul : ε₀ / (2 * C₀ ^ (p + 1)) * (2 * C₀ ^ (p + 1)) = ε₀ :=
    div_mul_cancel₀ ε₀ hden.ne'
  have hL' : 1 + L ≤ 2 * Real.exp s := by linarith
  have hD2 : (C₀ * Real.exp s) ^ (p + 1) * (1 + L) ≤
      2 * C₀ ^ (p + 1) * Real.exp s ^ (p + 2) := by
    calc (C₀ * Real.exp s) ^ (p + 1) * (1 + L)
        ≤ (C₀ * Real.exp s) ^ (p + 1) * (2 * Real.exp s) :=
          mul_le_mul_of_nonneg_left hL' (pow_pos hCE _).le
      _ = 2 * C₀ ^ (p + 1) * Real.exp s ^ (p + 2) := by ring
  have hkey : ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) *
      ((C₀ * Real.exp s) ^ (p + 1) * (1 + L)) ≤ ε₀ := by
    calc ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) *
          ((C₀ * Real.exp s) ^ (p + 1) * (1 + L))
        ≤ ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) *
          (2 * C₀ ^ (p + 1) * Real.exp s ^ (p + 2)) :=
          mul_le_mul_of_nonneg_left hD2 (mul_nonneg hQ0 hG0)
      _ = (ε₀ / (2 * C₀ ^ (p + 1)) * (2 * C₀ ^ (p + 1))) *
          (Real.exp (-(((p : ℝ) + 2) * s)) * Real.exp s ^ (p + 2)) := by ring
      _ = ε₀ := by rw [hQmul, hG, mul_one]
  calc ε * Real.exp (-(c' * s))
      ≤ ε₀ / (2 * C₀ ^ (p + 1)) * Real.exp (-(((p : ℝ) + 2) * s)) :=
        mul_le_mul hεle h1 (Real.exp_pos _).le hQ0
    _ ≤ ε₀ / ((C₀ * Real.exp s) ^ (p + 1) * (1 + L)) :=
        (le_div_iff₀ hD1).mpr hkey

/-- Logarithmic jet bound for weighted prefix functions from `layerPrefixWeighted_bidisk`. -/
theorem sourceLoss_prefixWeighted_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (Nw : ℕ) (j : Fin m) (α : Space j.val)
    (hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A)
    {η : ℝ} (hη : 0 < η) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
        (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| +
          logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s) →
        η ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ →
        logPlusNorm (flagScales (layerChartExtension A) x₀ (layerLeadNode A)) ≤ s →
        (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
          logPlusNorm (((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) x₀) ≤
            Kw * s + Kw := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hbd⟩ :=
    layerPrefixWeighted_bidisk X C word A j α hl hσ hη
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hden : 0 < 2 * C₀ ^ (m + 1) := mul_pos two_pos (pow_pos hC0 _)
  obtain ⟨ε, hεpos, hε₁, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε₀ / (2 * C₀ ^ (m + 1)) :=
    ⟨min 1 (ε₀ / (2 * C₀ ^ (m + 1))),
      lt_min one_pos (div_pos hε₀ hden), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c', hcc', hc'm⟩ : ∃ c' : ℝ, c ≤ c' ∧ (m : ℝ) + 2 ≤ c' :=
    ⟨max c ((m : ℝ) + 2), le_max_left _ _, le_max_right _ _⟩
  have hc'0 : 0 ≤ c' := le_trans hc hcc'
  obtain ⟨Kexp, hKexp0, hKexp⟩ :=
    exists_expPolarBall_logJetBound (d := n + k) Nw ε M c' hεpos hε₁ hM hc'0
  refine ⟨Kexp, hKexp0, ?_⟩
  intro s hs x₀ hx₀ h1 h2 h3 h4 wd hwd
  have hE1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hscale : ∀ l : Fin m, j ≤ l →
      ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hjl
    apply norm_le_exp_of_logPlusNorm
    linarith [h1 l hjl, abs_nonneg ((flagScales (layerChartExtension A) x₀ l).re),
      logPlusNorm_nonneg (flagScales (layerChartExtension A) x₀ l)]
  have hre : ∀ l : Fin m, j ≤ l →
      |(flagScales (layerChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    linarith [h1 l hjl, logPlusNorm_nonneg (flagScales (layerChartExtension A) x₀ l)]
  have htail : ∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
      ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤
        Real.exp s :=
    fun t ht => norm_le_exp_of_logPlusNorm (h4 t ht)
  obtain ⟨hA, hEq, hBd⟩ := hbd (Real.exp s) s hE1 hs x₀ hx₀ hscale hre h2 htail
  have hLe : ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ ≤ Real.exp s :=
    norm_le_exp_of_logPlusNorm h3
  have hr := sourceLoss_wprefix_radius_comparison hC₀ hε₀ hεle hs (norm_nonneg _) hLe hc'm
  have hA' : AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
      (Metric.ball (x₀, star x₀) (ε * Real.exp (-(c' * s)))) :=
    hA.mono (Metric.ball_subset_ball hr)
  have hEq' : ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c' * s))),
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x =
        layerPolarizedPrefix X C word A j.val j.isLt.le α (x, star x) :=
    fun x hx => hEq x (Metric.ball_subset_ball hr hx)
  have hBd' : ∀ p ∈ Metric.ball (x₀, star x₀) (ε * Real.exp (-(c' * s))),
      ‖layerPolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c' * s) := by
    intro p hp
    have hexp : Real.exp (c * s) ≤ Real.exp (c' * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcc' hs)
    exact (hBd p (Metric.ball_subset_ball hr hp)).trans
      (mul_le_mul_of_nonneg_left hexp hM)
  exact hKexp s hs (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)
    (layerPolarizedPrefix X C word A j.val j.isLt.le α) x₀ hA' hEq' hBd' wd hwd

private theorem sourceLoss_flagFirstIndex_eq_find {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dif_pos h]

private theorem sourceLoss_flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [sourceLoss_flagFirstIndex_eq_find h]
  exact (Nat.find_spec h).1

private theorem sourceLoss_flagFirstIndex_ne_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    ν ⟨flagFirstIndex ν, sourceLoss_flagFirstIndex_lt_of_exists h⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, sourceLoss_flagFirstIndex_lt_of_exists h⟩ : Fin m) =
      ⟨Nat.find h, (Nat.find_spec h).1⟩ := Fin.ext (sourceLoss_flagFirstIndex_eq_find h)
  rw [hidx]
  exact (Nat.find_spec h).2

/-- First coefficient of the leading logarithmic dependency row. -/
theorem sourceLoss_leadRow_first {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    ∃ f : Fin m, flagFirstIndex (F.coefficient (layerLeadNode A)) = f.val ∧
      0 < F.coefficient (layerLeadNode A) f ∧
      ∀ l : Fin m, l.val < f.val → F.coefficient (layerLeadNode A) l = 0 := by
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) (ne_of_gt (layerLeadCoeff_pos A))
  obtain ⟨j', -, hpos, hzero⟩ := F.leading (layerLeadNode A) hdep
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient (layerLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j'.val, j'.isLt, by simpa using hpos.ne'⟩
  have hfind_le : flagFirstIndex (F.coefficient (layerLeadNode A)) ≤ j'.val := by
    rw [sourceLoss_flagFirstIndex_eq_find hex]
    exact Nat.find_min' hex ⟨j'.isLt, by simpa using hpos.ne'⟩
  let f : Fin m := ⟨flagFirstIndex (F.coefficient (layerLeadNode A)),
    sourceLoss_flagFirstIndex_lt_of_exists hex⟩
  refine ⟨f, rfl, ?_, ?_⟩
  · rcases lt_or_eq_of_le hfind_le with hlt | heq
    · exact absurd (hzero f (Fin.lt_def.mpr hlt)) (sourceLoss_flagFirstIndex_ne_of_exists hex)
    · have hidx : f = j' := Fin.ext heq
      rw [hidx]
      exact hpos
  · intro l hl
    have hl' : l.val < flagFirstIndex (F.coefficient (layerLeadNode A)) := hl
    exact hzero l (Fin.lt_def.mpr (by omega))

/-- Nonnegativity of a row combination under ratio domination. -/
theorem sourceLoss_row_sum_nonnegative {m : ℕ} (ν : Space m) (f : Fin m)
    (Z : Fin m → ℝ) (K : ℝ) (hf : 0 < ν f)
    (hzero : ∀ l, l.val < f.val → ν l = 0)
    (hZf : 0 ≤ Z f) (hZpos : ∀ l, f < l → 0 ≤ Z l) (hK : 0 < K)
    (hdom : ∀ l, f < l → K * Z l ≤ Z f)
    (hsumK : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| ≤ ν f * K) :
    0 ≤ ∑ l, ν l * Z l := by
  classical
  have hterm : ∀ l ∈ Finset.univ.erase f, -(|ν l| * Z l) ≤ ν l * Z l := by
    intro l hl
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    by_cases hlt : l.val < f.val
    · rw [hzero l hlt]; simp
    · have hgt : f < l := Fin.lt_def.mpr (by omega)
      have hp : 0 ≤ Z l := hZpos l hgt
      have h1 : -|ν l| ≤ ν l := neg_abs_le _
      rw [show -(|ν l| * Z l) = (-|ν l|) * Z l by ring]
      exact mul_le_mul_of_nonneg_right h1 hp
  have hsum_split : ∑ l, ν l * Z l =
      ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have hneg : -(∑ l ∈ Finset.univ.erase f, |ν l| * Z l) ≤
      ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hterm
  have habs_eq : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l =
      ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l := by
    have hsub : Finset.univ.filter (f < ·) ⊆ Finset.univ.erase f := by
      intro l hl
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hgt, Finset.mem_univ l⟩
    have h := Finset.sum_sdiff (f := fun l => |ν l| * Z l) hsub
    have hz : ∑ x ∈ Finset.univ.erase f \ Finset.univ.filter (f < ·), |ν x| * Z x = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hl1, hl2⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
      have hnot : ¬ f < l := fun hlt =>
        hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hlt : l.val < f.val := by
        have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
        exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h))
      rw [hzero l hlt]; simp
    linarith [h, hz]
  have hcoef : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤ ν f * Z f := by
    have hstep : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤
        ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * (Z f / K) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      have hZl : Z l ≤ Z f / K := by
        rw [le_div_iff₀ hK]
        linarith [hdom l hgt]
      exact mul_le_mul_of_nonneg_left hZl (abs_nonneg _)
    refine hstep.trans ?_
    rw [← Finset.sum_mul]
    have hZk : 0 ≤ Z f / K := div_nonneg hZf hK.le
    refine (mul_le_mul_of_nonneg_right hsumK hZk).trans ?_
    have hcancel : (ν f * K) * (Z f / K) = ν f * Z f := by
      field_simp
    rw [hcancel]
  have h2 : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l ≤ ν f * Z f := by
    rw [habs_eq]; exact hcoef
  linarith [hsum_split, hneg, h2]

/-- Analyticity and uniform bound for the central layer passage on inverse-power scale balls. -/
private theorem sourceLoss_central_ball (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ C₀ M : ℝ, 1 ≤ C₀ ∧ 0 ≤ M ∧ ∀ (j : Fin m) (W : ℝ), 1 ≤ W →
      ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) →
        ((layerBaseChartData A).point x₀).1 ∈ clockSector Φ.sectorThreshold Φ.sectorSlope →
        j ≤ layerLeadNode A →
        (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
        AnalyticOnNhd ℂ
          (fun x => layerComplexJet Φ C word ((layerBaseChartData A).point x))
          (Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)),
          ‖layerComplexJet Φ C word ((layerBaseChartData A).point x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := Φ.exists_jet_bound C word
  let δ : ℝ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2
  have hδ : 0 < δ := div_pos
    (lt_min B.amplitude_positive (lt_min B.input_positive B.parameter_positive)) two_pos
  obtain ⟨C₀, hC₀, hmotion⟩ := layerPoint_motion A hδ
  refine ⟨C₀, max 1 M, hC₀, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro j W hW x₀ hbox hclock hj hscale
  have hord : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (layerChartRadius A) :=
    (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
      (layerChartRadius A) (layerChartRadius_pos A) hbox.1).2
  have hb₀ : ((layerBaseChartData A).point x₀).2 ∈
      layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius := by
    change layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) ∈ _
    have hmargin : 0 ≤ layerBoxMargin B A := le_max_left _ _
    exact layerBoundedBox_mono (by linarith) (by linarith) (by linarith) hbox.2
  have hmove : ∀ x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
      ‖((layerBaseChartData A).point x).1 - ((layerBaseChartData A).point x₀).1‖ < 1 / 2 ∧
      ‖((layerBaseChartData A).point x).2 - ((layerBaseChartData A).point x₀).2‖ < δ := by
    intro x hx
    exact hmotion j hj W hW x₀ x hord hscale
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  have hb : ∀ x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)),
      ((layerBaseChartData A).point x).2 ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius)
          (3 / 2 * B.parameterRadius) :=
    fun x hx => mem_layerBoundedBox_of_near hb₀ (hmove x hx).2.2.le
  constructor
  · intro x hx
    refine analyticAt_layerCentral_outer Φ (layerBaseChartData A) word (hmove x hx).1 ⟨?_, ?_⟩
    · apply Φ.sector_margin _ hclock
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((hmove x hx).2.1).trans_le (by norm_num)
    · exact layerBoundedBox_mono (by linarith [B.amplitude_positive])
        (by linarith [B.input_positive]) (by linarith [B.parameter_positive]) (hb x hx)
  · intro x hx
    exact (hM _ hclock _ (hmove x hx).2.1 (hb x hx)).trans (le_max_right _ _)

/-- Logarithmic jet bound for the central passage. -/
private theorem sourceLoss_central_logJetBound (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Nw : ℕ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (j : Fin m) (s : ℝ), 0 ≤ s →
      ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) →
        ((layerBaseChartData A).point x₀).1 ∈ clockSector Φ.sectorThreshold Φ.sectorSlope →
        j ≤ layerLeadNode A →
        (∀ l, j ≤ l → logPlusNorm (flagScales (layerChartExtension A) x₀ l) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (fun x => layerComplexJet Φ C word ((layerBaseChartData A).point x)) x₀) ≤
            Kc * s + Kc := by
  obtain ⟨C₀, M, hC₀, hM, hball⟩ := sourceLoss_central_ball (Φ := Φ) C A word
  have hCpos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  let ε : ℝ := (C₀ ^ (m + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (pow_pos hCpos _)
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₀)
  obtain ⟨Kc, hKc, hjet⟩ := exists_expBall_logJetBound (d := n + k) Nw ε M (m + 1 : ℕ)
    hε hε₁ hM (by positivity)
  refine ⟨Kc, hKc, ?_⟩
  intro j s hs x₀ hbox hclock hj hscale wd hwd
  have hW : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hnorm : ∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ Real.exp s :=
    fun l hl => norm_le_exp_of_logPlusNorm (hscale l hl)
  obtain ⟨ha, hb⟩ := hball j (Real.exp s) hW x₀ hbox hclock hj hnorm
  have hrad : 1 / (C₀ * Real.exp s) ^ (m + 1) =
      ε * Real.exp (-((m + 1 : ℕ) * s)) := by
    rw [Real.exp_neg, Real.exp_nat_mul]
    simp only [ε, mul_pow, one_div, mul_inv]
  apply hjet s hs _ x₀ (by simpa only [← hrad] using ha) ?_ wd hwd
  intro x hx
  have hbase : ‖layerComplexJet Φ C word ((layerBaseChartData A).point x)‖ ≤ M :=
    hb x (by simpa only [← hrad] using hx)
  exact hbase.trans (le_mul_of_one_le_right hM (Real.one_le_exp (by positivity)))

/-- Scale and presentation controls for a weighted prefix label on the working request. -/
private theorem sourceLoss_weighted_scaleControls (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b)
    {ι : Type} (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (j : Fin m) (_hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A) :
    ∃ η : ℝ, 0 < η ∧ ∃ Cw : ℝ, 1 ≤ Cw ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (z : ℂ) (s : ℝ), 0 ≤ s →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        (∀ l, j ≤ l → |(((T.test i).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤ s) →
        η ≤ ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ ∧
        logPlusNorm (flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)) ≤
          Cw * s + Cw ∧
        ∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
          logPlusNorm (((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val
            ((T.test i).input z)).1 t) ≤ Cw * s + Cw := by
  classical
  let W := (layerRequestPlan X C hC A word R').working
  let P := layerPresentation X C word (layerChartData A) 0 0
  have hρ : 0 < layerChartRadius A := layerChartRadius_pos A
  have hbox : ∀ (Tt : PacketTest F n b W) sign rj z,
      z ∈ (Tt.geometry.room sign rj).domain →
        Tt.ordinary.value z ∈ layerBoxRoom B (layerChartData A) := by
    intro Tt sign rj z hz
    exact (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
      (germ_mem_layerPlanRoom X C hC A word _)
      (Tt.room_ordinary_range hz).2).1
  have hball : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseChartData A).ordinaryDomain :=
    fun w hw => ball_layerChartRadius A (Metric.ball_subset_ball (by linarith) hw)
  obtain ⟨Kf, hKf⟩ := exists_layerFactor_restrict_bound (layerBaseChartData A) hρ hball
  have hfactor : ∀ (Tt : PacketTest F n b W) sign rj z,
      z ∈ (Tt.geometry.room sign rj).domain → ∀ t, ‖P.factor t (Tt.ordinary.value z)‖ ≤ Kf :=
    fun Tt sign rj z hz t => hKf _ (hbox Tt sign rj z hz).1 t
  have hW : ∀ t (h : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), h⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), h⟩| ≤
        W.minimumSideWeight := by
    intro t ht
    calc
      _ ≤ layerPresentationSideWeight A := le_layerPresentationSideWeight A t ht
      _ ≤ layerPlanSideWeight A + layerPresentationSideWeight A :=
        le_add_of_nonneg_left (layerPlanSideWeight_nonneg A)
      _ ≤ W.minimumSideWeight := layerRequestPlan_sideWeight X C hC A word R'
  let p := max T.bufferBound T.polylogBound
  obtain ⟨Ha, hHa, hsmall⟩ := presentation_argument_small P W Kf hfactor hW
    T.commonBound p T.geometry_error (δ := 1) zero_lt_one
  obtain ⟨KB₀, hKB₀⟩ := exists_background_ball_bound (layerBaseExtension D) hρ
    (fun w hw => (hball hw).1.1)
  let KB : ℝ := max KB₀ 0
  have hKB : 0 ≤ KB := le_max_right _ _
  have hbackground : ∀ i sign rj z, z ∈ ((T.test i).geometry.room sign rj).domain → ∀ l,
      ‖((T.test i).geometry.determination sign rj).background z l‖ ≤ KB := by
    intro i sign rj z hz l
    rw [(hrooms i).1 sign rj z hz l]
    have hw := (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A)
      (layerChartRadius A) hρ (hbox (T.test i) sign rj z hz).1).2
    exact (hKB₀ _ hw l).trans (le_max_left _ _)
  obtain ⟨σ, hσfirst, hσpos, hσzero⟩ := sourceLoss_leadRow_first A
  have hσval : σ.val = layerInverseIndex A := hσfirst.symm
  have hjσ : j ≤ σ := Fin.le_def.mpr (by omega)
  let Srow : ℝ := ∑ l, |F.coefficient (layerLeadNode A) l|
  have hSrow : 0 ≤ Srow := Finset.sum_nonneg fun l _ => abs_nonneg _
  let Kd : ℝ := Srow / F.coefficient (layerLeadNode A) σ + 1
  have hKd : 0 < Kd := by
    have h := div_nonneg hSrow hσpos.le
    dsimp only [Kd]
    linarith
  obtain ⟨Hη, hHη, hratio⟩ := chart_ratio_dominance (n := n) (b := b) (C := D)
    σ Kd hKd.le T.geometry_error
  let H : RateThreshold m := ⟨Hη.comparisons ++ Ha.comparisons⟩
  let Cw : ℝ := Srow + KB + 1
  have hCw : 1 ≤ Cw := by dsimp only [Cw]; linarith
  refine ⟨Real.exp (-KB), Real.exp_pos _, Cw, hCw, H, ?_, ?_⟩
  · intro e he
    have hchart : ChartComparison e := by
      rcases List.mem_append.mp he with he | he
      · exact hHη e he
      · exact hHa e he
    rcases hchart with ⟨l, hl⟩ | ⟨a, b', hab, hg⟩
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons l
      exact ⟨t, ht, hl.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b' hab
      exact ⟨t, ht, hg.trans hte.symm⟩
  intro i sign z s hs hz hready hscale
  have hbg := (hrooms i).1 sign j z hz
  have hinput := flagScales_input_eq_scale (layerChartExtension A) (T.test i) hz hbg
  have hreadyη : Hη.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_left _ he)
  have hreadya : Ha.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_right _ he)
  have hKdside : Kd ≤ (T.test i).geometry.sideWeight := by
    have h := (T.test i).geometry.dependency_dominance (layerLeadNode A) σ hσpos
      (fun l hl => hσzero l (Fin.lt_def.mp hl))
    dsimp only [Kd, Srow]
    linarith
  have hrat : ∀ l, σ < l →
      Kd * (((T.test i).geometry.determination sign j).scale l z).re ≤
        (((T.test i).geometry.determination sign j).scale σ z).re := by
    intro l hσl
    have h := hratio (layerChartExtension A) (T.test i) (hrooms i) hKdside
      (fun u hu => T.geometry_error_bound i u ((T.test i).cut_lt_of_commonStart_lt hu).le)
      sign j z hjσ hz hreadyη l hσl
    rwa [hinput l, hinput σ] at h
  have hpos : ∀ l, j ≤ l → 0 ≤ (((T.test i).geometry.determination sign j).scale l z).re := by
    intro l hrl
    have hret := (T.test i).geometry.retained_buffer sign j l z hrl hz
    have href := (T.test i).geometry.reference_positive sign j l z.re hz.1
    exact (lt_of_lt_of_le (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)) hret).le
  have hsumK : ∑ l ∈ Finset.univ.filter (σ < ·), |F.coefficient (layerLeadNode A) l| ≤
      F.coefficient (layerLeadNode A) σ * Kd := by
    have hsum : ∑ l ∈ Finset.univ.filter (σ < ·), |F.coefficient (layerLeadNode A) l| ≤ Srow :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun l _ _ => abs_nonneg _)
    have heq : F.coefficient (layerLeadNode A) σ * Kd = Srow + F.coefficient (layerLeadNode A) σ := by
      dsimp only [Kd]
      field_simp [hσpos.ne']
    rw [heq]
    linarith
  have hsum0 := sourceLoss_row_sum_nonnegative (F.coefficient (layerLeadNode A)) σ
    (fun l => (((T.test i).geometry.determination sign j).scale l z).re) Kd hσpos hσzero
    (hpos σ hjσ) (fun l hσl => hpos l (hjσ.trans hσl.le)) hKd hrat hsumK
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) (ne_of_gt (layerLeadCoeff_pos A))
  have hlead : ((T.test i).geometry.determination sign j).scale (layerLeadNode A) z =
      Complex.exp (∑ l, (F.coefficient (layerLeadNode A) l : ℂ) *
        ((T.test i).geometry.determination sign j).scale l z +
        ((T.test i).geometry.determination sign j).background z (layerLeadNode A)) := by
    simp only [BandDetermination.scale]
    rw [((T.test i).geometry.determination sign j).dependency_identity z
      ((T.test i).geometry.domain_inside sign j hz) (layerLeadNode A) hdep]
  have hre : (∑ l, (F.coefficient (layerLeadNode A) l : ℂ) *
      ((T.test i).geometry.determination sign j).scale l z).re =
      ∑ l, F.coefficient (layerLeadNode A) l *
        (((T.test i).geometry.determination sign j).scale l z).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
  have hBn := hbackground i sign j z hz (layerLeadNode A)
  have hBlower : -KB ≤ (((T.test i).geometry.determination sign j).background z (layerLeadNode A)).re := by
    linarith [(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hBn)]
  have hBupper : (((T.test i).geometry.determination sign j).background z (layerLeadNode A)).re ≤ KB :=
    (Complex.re_le_norm _).trans hBn
  refine ⟨?_, ?_, ?_⟩
  · rw [hinput (layerLeadNode A), hlead, Complex.norm_exp, Real.exp_le_exp, Complex.add_re, hre]
    linarith
  · have hsum : (∑ l, (F.coefficient (layerLeadNode A) l : ℂ) *
        ((T.test i).geometry.determination sign j).scale l z).re ≤ Srow * s := by
      rw [hre]
      calc
        _ ≤ ∑ l, |F.coefficient (layerLeadNode A) l| * s := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases hlσ : l.val < σ.val
          · rw [hσzero l hlσ]; simp
          · have hrl : j ≤ l := Fin.le_def.mpr (by have := Fin.le_def.mp hjσ; omega)
            have hh := hscale l hrl
            have hlog := logPlusNorm_nonneg (((T.test i).geometry.determination sign j).scale l z)
            calc
              _ ≤ |F.coefficient (layerLeadNode A) l *
                  (((T.test i).geometry.determination sign j).scale l z).re| := le_abs_self _
              _ = |F.coefficient (layerLeadNode A) l| *
                  |(((T.test i).geometry.determination sign j).scale l z).re| := abs_mul _ _
              _ ≤ |F.coefficient (layerLeadNode A) l| * s :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = Srow * s := by rw [← Finset.sum_mul]
    have hn : ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖ ≤
        Real.exp (Srow * s + KB) := by
      rw [hinput (layerLeadNode A), hlead, Complex.norm_exp, Real.exp_le_exp, Complex.add_re]
      linarith
    have hupper : logPlusNorm (flagScales (layerChartExtension A) ((T.test i).input z)
        (layerLeadNode A)) ≤ Srow * s + KB := by
      have hexp : 1 ≤ Real.exp (Srow * s + KB) := Real.one_le_exp (by positivity)
      have hlog := Real.log_le_log (by positivity) (max_le hexp hn)
      rwa [Real.log_exp] at hlog
    exact hupper.trans (by dsimp only [Cw]; nlinarith)
  · intro t ht
    have hn := hsmall (T.test i).errorFromStart (hrooms i) (T.geometry_bound i)
      ((T.buffer_bound i).trans (le_max_left _ _))
      ((T.polylog_bound i).trans (le_max_right _ _))
      (T.errorFromStart_error_le i) sign j z hz hreadya t ht
    rw [PacketTest.errorFromStart_input] at hn
    have heq : (P.pointAt j.val ((T.test i).input z)).1 t = P.argument t ((T.test i).input z) := by
      change (if P.Early j.val t then 0 else P.argument t ((T.test i).input z)) = _
      exact if_neg ht
    change logPlusNorm ((P.pointAt j.val ((T.test i).input z)).1 t) ≤ _
    rw [heq]
    have hzlog : logPlusNorm (P.argument t ((T.test i).input z)) = 0 := by
      simp only [logPlusNorm, max_eq_left hn, Real.log_one]
    rw [hzlog]
    have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw
    positivity

/-- Logarithmic jet bound for a nonterminal raw function on its own band room. -/
theorem sourceLoss_nonterminal_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b)
    {ι : Type} (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ) (s : ℝ), 0 ≤ s →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
        (∀ l, j ≤ l → |(((T.test i).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤ s) →
        ∀ wd ∈ (layerRequestPlan X C hC A word R').working.derivatives,
          logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet wd z) ≤ Kr * s + Kr := by
  let Nw := (layerRequestPlan X C hC A word R').working.derivatives.sup List.length
  have hinput : ∀ i z, z ∈ ((T.test i).geometry.room sign j).domain →
      ∀ l, flagScales (layerChartExtension A) ((T.test i).input z) l =
        ((T.test i).geometry.determination sign j).scale l z := by
    intro i z hz
    exact flagScales_input_eq_scale (layerChartExtension A) (T.test i) hz ((hrooms i).1 sign j z hz)
  rcases layerLabel_cover X C A word sign j α with hc | hp | ha
  · obtain ⟨Kc, hKc, hcentral⟩ := sourceLoss_central_logJetBound (Φ := Φ) C A word Nw
    refine ⟨Kc, hKc, ⟨[]⟩, by simp, ?_⟩
    intro i z s hs hz _ hd hscale wd hwd
    obtain ⟨hx, hjet⟩ := sourceLoss_central_jet_eq_of_mem_domain X C hC A word (Ev i) hc hd
    have hjlead : j ≤ layerLeadNode A := by
      rcases hc with h0 | ⟨_, hle⟩
      · exact Fin.le_def.mpr (by omega)
      · exact Fin.le_def.mpr hle
    have hbox : complexOrdinaryPart ((T.test i).input z) ∈ layerBoxRoom B (layerChartData A) := by
      have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
        funext l
        simp [complexOrdinaryPart, PacketTest.input]
      rw [hord]
      exact (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
        (germ_mem_layerPlanRoom X C hC A word _)
        ((T.test i).room_ordinary_range hz).2).1
    rw [hjet wd, layerChartData_point]
    apply hcentral j s hs ((T.test i).input z) hbox (by
      have hclock := hx.2.1
      rw [layerChartData_point] at hclock
      exact hclock) hjlead (fun l hjl => ?_) wd (Finset.le_sup hwd)
    rw [hinput i z hz l]
    have h := hscale l hjl
    linarith [abs_nonneg (((T.test i).geometry.determination sign j).scale l z).re]
  · by_cases hσ : layerInverseIndex A < j.val
    · obtain ⟨Kl, hKl, hlate⟩ := sourceLoss_prefixLate_logJetBound X C word A Nw j α hp.2.2 hσ
      refine ⟨Kl, hKl, ⟨[]⟩, by simp, ?_⟩
      intro i z s hs hz _ hd hscale wd hwd
      obtain ⟨hx, hjet⟩ := sourceLoss_prefix_jet_eq_of_mem_domain X C hC A word (Ev i) hp hd
      rw [hjet wd]
      apply hlate s hs ((T.test i).input z) hx (fun l hjl => ?_) wd (Finset.le_sup hwd)
      rw [hinput i z hz l]
      exact hscale l hjl
    · have hσ' : j.val ≤ layerInverseIndex A := by omega
      obtain ⟨η, hη, Cw, hCw, H, hH, hcontrols⟩ :=
        sourceLoss_weighted_scaleControls X C hC A word R' T hrooms j hp.2.2 hσ'
      obtain ⟨Kw, hKw, hweighted⟩ :=
        sourceLoss_prefixWeighted_logJetBound X C word A Nw j α hp.2.2 hσ' hη
      have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw
      refine ⟨Kw * Cw + Kw, by positivity, H, hH, ?_⟩
      intro i z s hs hz hready hd hscale wd hwd
      obtain ⟨hx, hjet⟩ := sourceLoss_prefix_jet_eq_of_mem_domain X C hC A word (Ev i) hp hd
      obtain ⟨hlower, hlead, hargs⟩ := hcontrols i sign z s hs hz hready hscale
      have hs' : 0 ≤ Cw * s + Cw := by positivity
      have hraise : s ≤ Cw * s + Cw := by nlinarith
      rw [hjet wd]
      have hbound := hweighted (Cw * s + Cw) hs' ((T.test i).input z) hx (fun l hjl => by
        rw [hinput i z hz l]
        exact (hscale l hjl).trans hraise) hlower hlead hargs wd (Finset.le_sup hwd)
      change logPlusNorm (complexIndependentJet wd
        (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) ((T.test i).input z)) ≤ _
      nlinarith
  · refine ⟨0, le_rfl, ⟨[]⟩, by simp, ?_⟩
    intro i z s hs hz _ hd hscale wd hwd
    rw [sourceLoss_absent_jet_eq_zero_of_mem_domain X C hC A word (Ev i) ha hd wd]
    simp [logPlusNorm]

end Hilbert16.OneRateLayers
