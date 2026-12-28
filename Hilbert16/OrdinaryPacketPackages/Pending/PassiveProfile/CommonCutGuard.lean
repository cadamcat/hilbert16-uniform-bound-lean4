import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.CommonShiftDominatesStarts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredSourceAnchors
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The larger of a synchronized source family's and stored family's current
angular starts fits before their working anchors after one common shift.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
/- Apply passiveProfile_commonShift_dominates_starts to source.family and
S.family at the supplied backstep. Use passiveStoredCertified_anchors_eq
with the actual certificate and image to identify their working anchors.
Take the maximum of the two nonnegative shift thresholds. Each start
then satisfies the same upper bound; nonnegativity pays anchor monotonicity. -/
theorem passiveStoredCertified_commonCut_guard
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R)
    (W : PacketRequest m n k b)
    (source : SelectedHistoryFamily V₀ U₀.rateConstant W)
    (certified : PassiveStoredCertified P q r V₀ V e U₀ R S)
    (image : source.ImageAlong (fun h => (e.symm h).old) S)
    (backstep : ℝ) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧
      ∀ shift : ℝ, minShift ≤ shift → ∀ a : ℕ,
        (source.family.test a).workingAnchor ≤
          (source.family.test a).workingAnchor + shift ∧
        max (source.family.test a).geometry.commonStart
          (S.family.test a).geometry.commonStart ≤
            (source.family.test a).workingAnchor + shift - backstep - 2 := by
  rcases passiveProfile_commonShift_dominates_starts source.family source.controls backstep with
    ⟨minShift₁, hminShift₁_nonneg, hshift₁⟩
  rcases passiveProfile_commonShift_dominates_starts S.family S.controls backstep with
    ⟨minShift₂, hminShift₂_nonneg, hshift₂⟩
  have hanchors :=
    passiveStoredCertified_anchors_eq P q r V₀ V e state U₀ R S W source certified image
  refine ⟨max minShift₁ minShift₂, le_trans hminShift₁_nonneg (le_max_left _ _), fun shift hshift a => ?_⟩
  have hshift₁_le : minShift₁ ≤ shift := (le_max_left minShift₁ minShift₂).trans hshift
  have hshift₂_le : minShift₂ ≤ shift := (le_max_right minShift₁ minShift₂).trans hshift
  have hshift_nonneg : 0 ≤ shift := (le_trans hminShift₁_nonneg (le_max_left _ _)).trans hshift
  refine ⟨by linarith, ?_⟩
  refine max_le (hshift₁ shift hshift₁_le a) ?_
  rw [← hanchors a]
  exact hshift₂ shift hshift₂_le a

end Hilbert16.OrdinaryPacketPackages
