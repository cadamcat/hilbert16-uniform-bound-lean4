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
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Replacing the ordinary room of a later request by a given source room keeps a
growth extension of the pushed restored request a growth extension of the
projected join request, and it preserves the label-growth shape.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–304,1089–1144. -/
private theorem passiveProjectedJoin_sourceGrowthExtension
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (ε : ℝ) (hε : 0 < ε) (sourceRoom : OrdinaryRoom n b)
    (X : PacketRequest m n k b)
    (hX : X.GrowthExtension (passivePushRequest r (R'.withRoom R₀.ordinary))) :
    (X.withRoom sourceRoom).GrowthExtension
      ((passiveJoinRequest r W R' ε hε).withRoom sourceRoom) ∧
    (X.withRoom sourceRoom).SameGrowthShape X := by
  let Xnorm := X.withRoom sourceRoom
  have hShape : Xnorm.SameGrowthShape X := ⟨rfl, rfl, rfl, rfl⟩
  rcases hX.refines with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, _, _, hdom⟩
  have hderiv : Xnorm.derivatives ⊆
      ((passiveJoinRequest r W R' ε hε).withRoom sourceRoom).derivatives := by
    intro v hv
    exact Finset.mem_union_right _ (hd hv)
  have href : Xnorm.Refines ((passiveJoinRequest r W R' ε hε).withRoom sourceRoom) := by
    refine ⟨hl, hj, hderiv, hu, hw, he, ht, hn, hjet, hTaylor, hb, subset_rfl, subset_rfl, ?_⟩
    intro U hU
    exact List.mem_append_right _ (hdom U hU)
  refine ⟨⟨href, hX.retainedJoins, hderiv, hX.maximumJoinEpsilon, hX.normalizations,
    hX.jetOrder, hX.taylorOrder, hX.backstep, hX.angularBufferPowers,
    hX.safeIntervalLength, hX.collarWindowConstant⟩, hShape⟩

/-- Supplied growth at a source join in any ordinary room controls the
restored pushed request at the same shape-dependent constants.
Source: 03-separation.tex:91–112;04-calculus.tex:288–304,1089–1144. -/
/- For each growth extension X of the restored push, replace only its
room by sourceRoom. The join contains its pushed words and ordinary
requirements and copies the other control fields.
Thus the room replacement is a growth extension of the source join.
Apply the supplied growth to the family and every member state, then
use SameGrowthShape and growthBound_sameShape to retain the same constant. -/
theorem passiveProjectedJoin_sourceGrowthAt
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (epsilon : ℝ) (positive : 0 < epsilon) (sourceRoom : OrdinaryRoom n b)
    (W' : PacketRequest m n k b)
    (B : SelectedHistoryFamily V₀ U₀.rateConstant W')
    (growth : B.GrowthAt
      ((passiveJoinRequest r W R' epsilon positive).withRoom sourceRoom) U₀.growthBound) :
    B.GrowthAt (passivePushRequest r (R'.withRoom R₀.ordinary)) U₀.growthBound := by
  intro X hX
  obtain ⟨hExt, hShape⟩ :=
    passiveProjectedJoin_sourceGrowthExtension r R₀ W R' epsilon positive sourceRoom X hX
  have hK : U₀.growthBound (X.withRoom sourceRoom) = U₀.growthBound X :=
    U₀.growthBound_sameShape _ _ hShape
  obtain ⟨hFam, hMem⟩ := growth (X.withRoom sourceRoom) hExt
  refine ⟨?_, fun q' => ?_⟩
  · rw [← hK]
    exact PacketLabelGrowth.of_sameShape hShape.symm hFam
  · rw [← hK]
    exact PacketLabelGrowth.of_sameShape hShape.symm (hMem q')

end Hilbert16.OrdinaryPacketPackages
