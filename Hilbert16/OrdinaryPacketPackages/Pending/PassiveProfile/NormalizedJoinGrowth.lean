import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRequestFacts
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Replacing the ordinary room of a later request by the source room keeps a
growth extension of the pushed restored request a growth extension of the
normalized join request, and it preserves the label-growth shape.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–304,1089–1144. -/
private theorem passiveNormalizedJoin_sourceGrowthExtension
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (_later : LaterRequestExtension (passiveWorkingRequest r R₀ W) R')
    (ε : ℝ) (hε : 0 < ε)
    (X : PacketRequest m n k b)
    (hX : X.GrowthExtension (passivePushRequest r (R'.withRoom R₀.ordinary))) :
    (X.withRoom W.ordinary).GrowthExtension
      ((passiveJoinRequest r W R' ε hε).withRoom W.ordinary) ∧
    (X.withRoom W.ordinary).SameGrowthShape X := by
  let Xnorm := X.withRoom W.ordinary
  have hShape : Xnorm.SameGrowthShape X := ⟨rfl, rfl, rfl, rfl⟩
  rcases hX.refines with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, _, _, hdom⟩
  have hderiv : Xnorm.derivatives ⊆
      ((passiveJoinRequest r W R' ε hε).withRoom W.ordinary).derivatives := by
    intro v hv
    exact Finset.mem_union_right _ (hd hv)
  have href : Xnorm.Refines ((passiveJoinRequest r W R' ε hε).withRoom W.ordinary) := by
    refine ⟨hl, hj, hderiv, hu, hw, he, ht, hn, hjet, hTaylor, hb, subset_rfl, subset_rfl, ?_⟩
    intro U hU
    exact List.mem_append_right _ (hdom U hU)
  refine ⟨⟨href, hX.retainedJoins, hderiv, hX.maximumJoinEpsilon, hX.normalizations,
    hX.jetOrder, hX.taylorOrder, hX.backstep, hX.angularBufferPowers,
    hX.safeIntervalLength, hX.collarWindowConstant⟩, hShape⟩

/-- Growth at the source join, normalized to the original source room,
controls the restored pushed request at the same shape-dependent constants.
Source: 03-separation.tex:91–112;04-calculus.tex:288–304,1089–1144. -/
/- Later extension includes all pulled old words, so pushing its word set
already contains W.derivatives; the join adds no further derivative word.
For each growth extension of the restored push, replace only its room by
W.ordinary. The join includes its projected domains, and the copied metadata
makes the resulting request a source-join growth extension. Apply the supplied growth to family and members,
then use SameGrowthShape and growthBound_sameShape to restore the same K. -/
theorem passiveNormalizedJoin_sourceGrowthAt
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (later : LaterRequestExtension (passiveWorkingRequest r R₀ W) R')
    (epsilon : ℝ) (positive : 0 < epsilon)
    (W' : PacketRequest m n k b)
    (B : SelectedHistoryFamily V₀ U₀.rateConstant W')
    (growth : B.GrowthAt
      ((passiveJoinRequest r W R' epsilon positive).withRoom W.ordinary) U₀.growthBound) :
    B.GrowthAt (passivePushRequest r (R'.withRoom R₀.ordinary)) U₀.growthBound := by
  intro X hX
  obtain ⟨hExt, hShape⟩ :=
    passiveNormalizedJoin_sourceGrowthExtension r R₀ W R' later epsilon positive X hX
  have hK : U₀.growthBound (X.withRoom W.ordinary) = U₀.growthBound X :=
    U₀.growthBound_sameShape _ _ hShape
  obtain ⟨hFam, hMem⟩ := growth (X.withRoom W.ordinary) hExt
  refine ⟨?_, fun q' => ?_⟩
  · rw [← hK]
    exact PacketLabelGrowth.of_sameShape hShape.symm hFam
  · rw [← hK]
    exact PacketLabelGrowth.of_sameShape hShape.symm (hMem q')

end Hilbert16.OrdinaryPacketPackages
