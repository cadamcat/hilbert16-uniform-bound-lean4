import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonBackgroundJets
import Hilbert16.CleanRoom.Calculus.ComparisonStripBackgrounds
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
/-! # The old primitive chart along the selected ordinary interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- The actual old chart determinations on the full strip of a supplied
ordinary function use its analytic values. On the real line the path uses
the extension's actual real background. The compact chart range and strip
fix the bound before the ordinary function is supplied.
Source: `02-flags.tex:288–364,735–774`; `04-calculus.tex:695–709,751–812,839–855`. -/
theorem FlagChartExtension.primitivePath_onStrip (E : FlagChartExtension C)
    (J : ℕ) {W : ℝ} (width : 0 < W) {K : Set (ComplexSpace n)} (compact : IsCompact K)
    (fit : K ⊆ E.domain) :
    ∃ M : ℝ, 0 < M ∧ ∀ {N : ℕ} (T : OrdinaryTest n b N),
      T.domain = interpolationStrip W → MapsTo T.value (interpolationStrip W) K →
      (∀ t, T.real_reference t ∈ ball b E.radius) →
      ∀ (P : FreePath F), FollowsFreeRules P →
        ∃ (path : FreePath F) (D : BandDetermination path) (B : Fin m → ControlledBackground J),
          path.freeLog = P.freeLog ∧ path.domain = P.domain ∧ path.start = P.start ∧
          path.anchor = P.anchor ∧ path.uncappedAnchor = P.uncappedAnchor ∧ FollowsFreeRules path ∧
          (∀ l, path.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)) ∧
          D.domain = chartDomain E P T.value T.domain ∧
          D.background = (fun z => E.background (T.value z)) ∧
          ∀ l, (B l).domain = {z | |z.im| < W / 2} ∧
            (B l).value = (fun z => D.background z l) ∧
            (B l).reference = (fun t => (path.referenceBackground t l : ℂ)) ∧ (B l).constant ≤ M := by
  obtain ⟨M, positive, controls⟩ :=
    FlagChartExtension.controlledBackgrounds_on_strip E J width compact fit
  refine ⟨M, positive, ?_⟩
  intro N T domain range realFit P rules
  let background : ℝ → Space m := fun t l => (E.background (T.value t) l).re
  have realStrip (t : ℝ) : (t : ℂ) ∈ interpolationStrip W := by
    simpa [interpolationStrip] using width
  have onDomain (t : ℝ) : (t : ℂ) ∈ T.domain := domain.symm ▸ realStrip t
  have realValue (t : ℝ) (l : Fin m) :
      E.background (T.value t) l = (C.background (T.real_reference t) l : ℂ) := by
    rw [T.real_agreement t (onDomain t)]
    exact E.real_agreement (T.real_reference t) (realFit t) l
  have smooth : ContDiff ℝ (⊤ : ℕ∞) background := by
    apply contDiff_pi.mpr
    intro l
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have g : AnalyticAt ℂ (fun z => E.background (T.value z) l) (t : ℂ) :=
      (E.background_analytic l _ (fit (range (realStrip t)))).comp (T.holomorphic _ (onDomain t))
    have composite := (g.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
    exact (Complex.reCLM.analyticAt _ |>.comp composite).contDiffAt
  let path := FreePath.withReferenceBackground P background smooth
  let D := chartDetermination E path T.value T.domain T.domain_open T.holomorphic
  have analytic : AnalyticOnNhd ℂ T.value (interpolationStrip W) := domain ▸ T.holomorphic
  let chooseBg (l : Fin m) := controls T.value analytic range l
  let B (l : Fin m) := (chooseBg l).choose
  refine ⟨path, D, B, rfl, rfl, rfl, rfl, rfl,
    FreePath.withReferenceBackground_followsFreeRules P background smooth rules,
    fun l => FreePath.withReferenceBackground_log_eq P background smooth (Set.mem_range_self l),
    rfl, rfl, ?_⟩
  intro l
  obtain ⟨band, values, reference, bounded⟩ := (chooseBg l).choose_spec
  refine ⟨band, values, ?_, bounded⟩
  rw [reference]
  funext t
  change E.background (T.value t) l = ((E.background (T.value t) l).re : ℂ)
  rw [realValue t l, Complex.ofReal_re]

#print axioms FlagChartExtension.primitivePath_onStrip

/-- The actual old primitive backgrounds and logarithms along every
ordinary interpolant are defined on the chart preimage. Their real
references are computed on the same ordinary interpolant, with the old
free logarithms and the original tuning anchor retained. One background
bound serves all members of the prescribed ordinary box.
Source: `02-flags.tex:288–364,735–774`; `04-calculus.tex:695–709,751–812,839–855`. -/
theorem comparisonInterpolants_primitivePath (E : FlagChartExtension C)
    (J : ℕ) (Q : OrdinaryInterpolationRequest n b) (fit : closure Q.room.larger ⊆ E.domain)
    (realFit : ∀ x : Space n, complexify x ∈ Q.room.larger → x ∈ ball b E.radius) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : OrdinaryInterpolationScheme Q) (ι : Type)
      (I : OrdinaryInterpolationFamilyInput S ι) (V : ControlledOrdinaryInterpolants I),
      ∀ a (P : FreePath F), FollowsFreeRules P →
        ∃ (path : FreePath F) (D : BandDetermination path) (B : Fin m → ControlledBackground J),
          path.freeLog = P.freeLog ∧ path.domain = P.domain ∧ path.start = P.start ∧
          path.anchor = P.anchor ∧ path.uncappedAnchor = P.uncappedAnchor ∧ FollowsFreeRules path ∧
          (∀ l, path.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)) ∧
          D.domain = chartDomain E P (V.selected a).test.value (V.selected a).test.domain ∧
          D.background = (fun z => E.background ((V.selected a).test.value z)) ∧
          ∀ l, (B l).domain = {z | |z.im| < Q.width / 2} ∧
            (B l).value = (fun z => D.background z l) ∧
            (B l).reference = (fun t => (path.referenceBackground t l : ℂ)) ∧ (B l).constant ≤ M := by
  obtain ⟨M, positive, serve⟩ :=
    FlagChartExtension.primitivePath_onStrip E J Q.width_positive Q.room.larger_compact_closure fit
  refine ⟨M, positive, fun S ι I U i P rules => ?_⟩
  let T := (U.selected i).test
  have dom : T.domain = interpolationStrip Q.width := (U.selected i).domain
  have range : MapsTo T.value (interpolationStrip Q.width) (closure Q.room.larger) :=
    fun z hz => subset_closure ((U.selected i).ordinary_range z hz)
  have oldReal (t : ℝ) : T.real_reference t ∈ ball b E.radius := by
    have strip : (t : ℂ) ∈ interpolationStrip Q.width := by
      simpa [interpolationStrip] using Q.width_positive
    have h := T.real_agreement t (dom.symm ▸ strip)
    apply realFit
    change (fun j => (T.real_reference t j : ℂ)) ∈ Q.room.larger
    rw [← h]
    exact (U.selected i).ordinary_range t strip
  exact serve T dom range oldReal P rules

#print axioms comparisonInterpolants_primitivePath

end Hilbert16.CleanRoom
