import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Control
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Proxies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
/-!
# One common shift puts the original proxy domain before every anchor

The common allowance is absorbed into later working anchors. The paths,
geometry, raw functions, coupled sources and proxy functions remain fixed.
Source: 03-separation.tex:91–112,959–977,1243–1256,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A common starting allowance supplies the exact start clause at the
later anchors, retaining all actual proxy data and the growth coefficient. -/
theorem proxies_at_later_anchors (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (K : ℝ)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) :
    ∃ (d : ℝ) (hd : 0 ≤ d) (Q' : CoupledQuantitativeControl (shiftedCoupled G d hd))
      (B' : CoupledProxyFamily (shiftedCoupled G d hd))
      (growth' : CoupledProxyGrowth (shiftedCoupled G d hd) B'),
      Q'.far.threshold = Q.far.threshold ∧ growth'.constant = growth.constant ∧
      B'.value = B.value ∧ B'.scale = B.scale ∧ B'.logarithm = B.logarithm ∧
      (∀ i, B'.narrowing i = B.narrowing i ∧ B'.domain i = B.domain i ∧
        (B'.narrowing i).geometry.commonStart ≤ ((shiftedFamily A d hd).test i).workingAnchor) ∧
      ∀ i u, ((shiftedFamily A d hd).test i).workingAnchor - R.backstep ≤ u →
        (u : ℂ) ∈ B'.domain i := by
  let d := max 0 K + R.backstep + 1
  have hd : 0 ≤ d := by dsimp only [d]; linarith [le_max_left (0 : ℝ) K, R.backstep_nonnegative]
  have hnarrow (i : ι) : (B.narrowing i).geometry.commonStart <
      (A.test i).workingAnchor + d - R.backstep := by
    dsimp only [d]
    linarith [starts i, le_max_right (0 : ℝ) K]
  refine ⟨d, hd, shiftedControl G d hd Q, shiftedProxies G d hd B hnarrow,
    shiftedGrowth G d hd B growth hnarrow, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨rfl, rfl, ?_⟩
    change (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + d
    linarith [hnarrow i, R.backstep_nonnegative]
  · intro i u hu
    exact ⟨true, real_mem_coupled_domain (B.narrowing i).geometry true p u
      (lt_of_lt_of_le (hnarrow i) hu)⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
