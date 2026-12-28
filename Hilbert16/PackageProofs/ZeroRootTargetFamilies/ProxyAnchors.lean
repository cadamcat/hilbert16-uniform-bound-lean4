import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnchorDivergence
/-!
# Admission and centrality on one root proxy

Source: 03-separation.tex:91–112,321–433,1335–1374.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Backstep eligibility places the narrowed common start strictly before one
unit past the backstep window start `(A.test i).workingAnchor - R.backstep`. -/
theorem proxy_commonStart_lt_of_backstepEligible (B : CoupledProxyFamily G) (i : ι)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (hmargin : 0 < p.val →
      (A.test i).geometry.commonStart + 1 ≤ (A.test i).workingAnchor - R.backstep + 1) :
    (B.narrowing i).geometry.commonStart < (A.test i).workingAnchor - R.backstep + 1 := by
  have hmem := B.full_forward_of_eligible i helig ((A.test i).workingAnchor - R.backstep + 1) le_rfl hmargin
  rcases hmem with ⟨sign, j, _, hdom, _⟩
  have hstart : ((B.narrowing i).geometry.room sign j).start <
      (A.test i).workingAnchor - R.backstep + 1 := by
    simpa only [Complex.ofReal_re] using hdom.1
  rwa [(B.narrowing i).geometry.common_start sign j] at hstart

/-- Uniform forward thresholds give backstep eligibility on a final tail,
for any threshold built from the family's comparison expressions.
Source: 03-separation.tex:91–112,1335–1374. -/
theorem eventually_eligible {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ℕ} (forward : A.UniformForwardThresholds)
    (j : Fin m) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∀ᶠ q in atTop, (A.test q).BackstepEligible H := by
  obtain ⟨N, hN⟩ := forward H hH (R.backstep + 1) le_rfl
  exact eventually_atTop.mpr ⟨N, fun q hq =>
    ⟨(A.test q).commonStart_lt_workingAnchor, fun u hu => hN q hq u (by linarith)⟩⟩

/-- At an admitted real anchor, choose its lateral narrowed domain and
use coupled_subset to enter the original first-band room. The root
interior equals that room. raw_log_piece and geometry.angular_imaginary
at imaginary part zero give Im(rawLog p)=0. logarithm_approximation then
bounds Im(logarithm p) by P.error(anchor), which tends to zero by the
supplied anchor divergence. Eventually it is at most pi/4.
Source: 03-separation.tex:321–433,888–898,1335–1374. -/
theorem eventually_root_central_anchors
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ℕ}
    {E : ∀ q, PacketEvaluation C (A.test q)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} (P : CoupledProxyFamily G) (hp : p.val = 0)
    (anchors : Filter.Tendsto (fun q => (A.test q).workingAnchor)
      Filter.atTop Filter.atTop)
    (admitted : ∀ᶠ q : ℕ in Filter.atTop,
      (((A.test q).workingAnchor : ℝ) : ℂ) ∈ P.domain q) :
    ∀ᶠ q : ℕ in Filter.atTop,
      (((A.test q).workingAnchor : ℝ) : ℂ) ∈ centralCoupledTargets P q := by
  have hsmall : ∀ᶠ q : ℕ in Filter.atTop,
      P.error.value (A.test q).workingAnchor < Real.pi / 4 :=
    (P.error.tends_zero.comp anchors).eventually
      (gt_mem_nhds (by positivity : 0 < Real.pi / 4))
  filter_upwards [hsmall, admitted] with q hsmall hq
  let z : ℂ := (((A.test q).workingAnchor : ℝ) : ℂ)
  have hz_im : z.im = 0 := by simp [z]
  change z ∈ fullCoupledDomain (P.narrowing q).geometry p at hq
  rcases hq with ⟨sign, hdom⟩
  have hroomCoupled : z ∈ coupledDomain (A.test q).geometry sign p :=
    (P.narrowing q).coupled_subset sign hdom
  rcases hroomCoupled with ⟨j, hjp, hroomj, _⟩
  have hjeq : j = p := Fin.ext (by have := hp; omega)
  have hroom : z ∈ ((A.test q).geometry.room sign p).domain := by
    simpa [hjeq] using hroomj
  have hinterior : z ∈ coupledInterior (A.test q).geometry sign p p := by
    simp only [coupledInterior, Set.mem_setOf_eq]
    refine ⟨hroom, ?_, ?_⟩
    · intro h
      omega
    · intro h
      exact (lt_irrefl p h).elim
  have hraw := P.raw_log_piece q sign p p z le_rfl hinterior hdom
  have hangle := (A.test q).geometry.angular_imaginary sign p p z le_rfl hroom
  have hlog_im : (((A.test q).geometry.determination sign p).logarithm p z).im = 0 := by
    have habs : |(((A.test q).geometry.determination sign p).logarithm p z).im| ≤ 0 := by
      simpa [hz_im] using hangle
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  have hraw_im : (P.rawLog q p z).im = 0 := by
    rw [hraw]
    exact hlog_im
  have happrox := P.logarithm_approximation q p z (Or.inl le_rfl) ⟨sign, hdom⟩
  have hlog_bound : |(P.logarithm q p z).im| ≤ P.error.value z.re := by
    calc
      |(P.logarithm q p z).im| = |(P.logarithm q p z - P.rawLog q p z).im| := by
        rw [Complex.sub_im, hraw_im]
        simp
      _ ≤ ‖P.logarithm q p z - P.rawLog q p z‖ := Complex.abs_im_le_norm _
      _ ≤ P.error.value z.re := happrox
  change z ∈ P.domain q ∧ |(P.logarithm q p z).im| ≤ Real.pi / 4
  refine ⟨by change z ∈ fullCoupledDomain (P.narrowing q).geometry p; exact ⟨sign, hdom⟩,
    ?_⟩
  simpa [z] using hlog_bound.trans (le_of_lt hsmall)


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
