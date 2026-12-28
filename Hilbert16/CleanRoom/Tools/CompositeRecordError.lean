import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.ExogenousPrefixCompose
import Hilbert16.CleanRoom.Tools.RegularPrefixLayout
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The record accuracy at the original composite reference

Every added recorded coordinate passes unchanged through the
completed regular prefix before the pending lift. Its reference
was chosen at the completed hit of that prefix. The measured
record error of the actual lifted layout therefore transfers to
the initial composite chart.
Source: `05-elimination.tex:636–649,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r precision factor : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {C : Segment X J K} {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (C.extend S.suffix) e r}
  {ρ η : ℕ → ℝ}

/-- The recorded and exogenous references survive the fixed prefix.
The factor in the precision request is fixed by the width comparison. -/
theorem record_error_of_regular_prefix
    (before : J.AnchorsKept K C.earlier)
    (record : ∀ x, L.record x = M.record x)
    (trace : ∀ x ∈ K.field.core.realDomain, ∀ j,
      C.atStart x (L.records j) = x (M.records j))
    (compare : ∀ᶠ i in atTop, 0 ≤ S.hitScale η i ∧ (S.hitScale η i)^factor ≤ (C.extend S.suffix).hitScale ρ i)
    (error : M.RecordError (S.hitScale η) (fun a j => K.anchors.point (K.indexAt E S.earlier a) (M.records j))
      (factor*precision)) :
    L.RecordError ((C.extend S.suffix).hitScale ρ)
      (fun a j => J.anchors.point (J.indexAt E (C.extend S.suffix).earlier a) (L.records j)) precision := by
  obtain ⟨K₀,hK₀,err⟩ := error
  refine ⟨K₀,hK₀,?_⟩
  filter_upwards [err,compare,(Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually before] with a he hc hb
  have refs : (fun j => J.anchors.point (J.indexAt E (C.extend S.suffix).earlier a) (L.records j)) =
      (fun j => K.anchors.point (K.indexAt E S.earlier a) (M.records j)) := by
    funext j
    rw [show (C.extend S.suffix).earlier = C.earlier.trans S.earlier from rfl,Endpoint.indexAt_trans C.earlier S.earlier,Function.comp_apply]
    rw [← hb]
    exact trace _ (K.anchors.admissible _) j
  rw [record,refs]
  rw [pow_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hc.1 _) hc.2 _) hK₀.le)

#print axioms record_error_of_regular_prefix

end Hilbert16.CleanRoom.Layout
