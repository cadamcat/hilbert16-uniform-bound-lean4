import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.PreparedContourRegime
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourThresholds
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
/-! # Regular columns along the tuned paths of a family

The constants, the exponent and the moduli of the path estimates are chosen from the family, the background bound
and the finite order. Every determination on a path running beyond a member, with the regular trial data at a
slightly larger bound, then has path estimates with these constants, and the far columns are in the regime of the
contour settings.
Source: `02-flags.tex:289–336,352–407,581–697`; `04-calculus.tex:46–77,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- A real part past which a modulus is at most a hundredth. -/
theorem modulus_eventually_small (E : VanishingModulus) : ∃ clock : ℝ, ∀ u, clock < u → E.value u ≤ 1 / 100 := by
  obtain ⟨clock, h⟩ := eventually_atTop.mp (E.tends_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  exact ⟨clock, fun u hu => h u hu.le⟩

/-- Regular columns of the determinations on the paths which run beyond the tuned members of a family, with one
threshold, one clock and the constants of the contour settings chosen before the member.
Source: `02-flags.tex:289–336,352–407,581–697`; `04-calculus.tex:46–77,795–855`. -/
theorem controlledFamily_regularColumns (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (order : 2 ≤ R.jetOrder) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    {M width : ℝ} (hM : 0 < M) (positive : 0 < width) (N : ℕ) (orders : max N 2 ≤ R.jetOrder + R.taylorOrder)
    {e : ℝ} (e0 : 0 ≤ e) {weight least : ℝ} (weight0 : 0 < weight) (least0 : 0 < least) :
    ∃ (H : RateThreshold m) (clock constant : ℝ) (power : ℕ) (error : VanishingModulus), CommonFar A H ∧ 0 < constant ∧
      ∀ c : ContourSettings m, c.constant = constant → c.polylog = power → c.weight = weight → c.least = least →
      ∀ a (Q : FreePath F) (D₀ : BandDetermination Q) (start : ℝ),
        RunsBeyond (A.test a).path (M + e) (max N 2) Q start → Q.domain = univ → D₀.domain = univ →
        ContDiff ℝ (⊤ : ℕ∞) D₀.background →
        (A.test a).workingAnchor - R.backstep ≤ start → clock ≤ start →
        (∀ u, start < u → H.Ready (A.test a).path u) →
        (∀ u, start < u → TrialBackground Q D₀ u M width) →
        (∀ i, ∃ c : ℝ, ∀ z ∈ {z : ℂ | start < z.re ∧ |z.im| < width},
          ‖fderiv ℝ (fun w => D₀.background w i) z 1 + Complex.I * fderiv ℝ (fun w => D₀.background w i) z Complex.I‖ ≤
            c * |z.im|) →
        ∃ X : RegularColumns c Q D₀ N start e M width, X.contourError = error := by
  have Me : 0 < M + e := by linarith
  obtain ⟨Hpath, clock₁, constant, power, angular, exceptional, commonPath, positiveConstant, estimates⟩ :=
    controlledFamily_tunedPathEstimates anchors A order tuned Me positive N orders
  obtain ⟨floor, regime⟩ := preparedContour_regime_of_logGapFloor m positiveConstant.le weight0 least0 power
  obtain ⟨Hcontour, gap, commonContour, numerical⟩ :=
    controlledFamily_preparedContourThresholds anchors A Me positiveConstant.le power floor
  obtain ⟨clock₂, small⟩ := modulus_eventually_small (nativeContourError angular (exceptional 8) gap)
  refine ⟨⟨Hpath.comparisons ++ Hcontour.comparisons⟩, max clock₁ clock₂, constant, power,
    nativeContourError angular (exceptional 8) gap, commonPath.append commonContour, positiveConstant, ?_⟩
  intro c hc hp hw hl a Q D₀ start runs whole domain smooth back late ready trial defect
  have split (u : ℝ) (hu : start < u) := (RateThreshold.ready_append Hpath Hcontour).mp (ready u hu)
  have pathStart : Q.start < start + 1 := by
    rw [runs.start]
    linarith [(A.test a).path_backstep]
  have numbers (u : ℝ) (hu : start < u) :=
    numerical a Q u (back.trans_lt hu) (split u hu).2
      (by rw [runs.start]; linarith [(A.test a).path_backstep]) runs.free (fun l => runs.value u hu l)
  have angularSmall (u : ℝ) (hu : start < u) : angular.value u ≤ 1 / 100 := by
    have h := small u ((le_max_right _ _).trans_lt (late.trans_lt hu))
    change angular.value u + (exceptional 8).value u + gap.value u ≤ 1 / 100 at h
    linarith [(exceptional 8).nonnegative u, gap.nonnegative u]
  refine ⟨{
    whole := whole
    domain := domain
    smooth := smooth
    error := angular
    exceptional := exceptional
    gap := gap
    small := fun u hu => small u ((le_max_right _ _).trans_lt (late.trans_lt hu))
    trial := trial
    defect := defect
    serve := fun D trialD defectD => by
      obtain ⟨L, const, poly, err, exc⟩ := estimates a Q D start runs whole back ((le_max_left _ _).trans late)
        (fun u hu => (split u hu).1) trialD (fun i => by
          obtain ⟨c', h⟩ := defectD i
          exact ⟨c', fun z past thin => h z ⟨past, thin⟩⟩)
      exact ⟨L, const.trans hc.symm, poly.trans hp.symm, err, exc⟩
    regime := fun {D} H err u hu => by
      rw [hc, hp, hw, hl]
      exact regime H u hu (err ▸ angularSmall u hu) (fun i => ((numbers u hu).1 i).1)
        (fun i j ij => ((numbers u hu).2 i j ij).1)
    ratio := fun u hu i j ij => by
      rw [hc, hp]
      exact ((numbers u hu).2 i j ij).2 }, rfl⟩

#print axioms controlledFamily_regularColumns

end Hilbert16.CleanRoom
