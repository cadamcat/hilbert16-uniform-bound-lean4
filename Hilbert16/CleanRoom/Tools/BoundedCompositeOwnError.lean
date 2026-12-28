import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.CompositeStartError
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The own-start record error of a member of the bounded composite

A member made of the replayed continuation and a member of the smaller family
measures its records at the anchors of its own start as the smaller member
does: both points read the composite start through the replay, the width of
the smaller start is the width of the realization at the readings, and the
replay keeps the anchors of the realization at the readings.
Source: `05-elimination.tex:636–673,678–679,793–816,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
/-- The own-start record error of the member made of the replayed continuation
and a member of the smaller family, from that of the smaller member. -/
theorem Layout.bounded_composite_own_error {X X' J J₁ I' K D E : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D)
    (mapsB : BD.AlongFree fun z => q₂.project (J.inputAt I' later₂ z) = X'.inputAt D laterD (BD.project z))
    (G : Segment X J₁ K)
    (mapsA : out.AlongFree fun z => p.project (J₁.inputAt K G.earlier z) = J.inputAt I' later₂ (out.project z))
    (matchOut : out.MatchesAlongFree) (through : BD.AdmitsThrough out)
    (passive₂ : q₂.Passive) (passiveB : BD.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n) (hk : J.k = I'.k)
    (freshEq : q₂.freshFree = BD.freshFree) (inputs₂ : J.KeepsFirstInputs I' later₂ (J.n - X'.n))
    (C' : Segment D K E) (hitsC' : C'.Hits)
    (proj : ∀ z : Space (K.n + K.k), C'.retention.project z = (BD.compose out).project z)
    {e' r' : ℕ} (L' : Layout C' e' r') {refsD : Fin r' ↪ Fin (I'.n + I'.k)}
    (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range BD.position)
    (recordsD : ∀ j, L'.records j = out.position (refsD j))
    {e r : ℕ} (L : Layout (G.extend C'.suffix) e r) {refs : Fin r ↪ Fin (J.n + J.k)}
    (records : ∀ j, L.records j = p.position (refs j))
    {w : StageWidth J₁} {u : StageWidth K} {w' : ℕ → ℕ}
    (eqU : EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K G.earlier) K.field.core.realDomain)
    (anchors : ∀ᶠ b in atTop, J₁.inputAt K G.earlier (K.anchors.point b) = J₁.anchors.point (w' b))
    (time : J₁.indexAt K G.earlier = w') {accuracy : ℕ}
    (own : L'.RecordError (C'.hitScale (u.current K ∘ K.anchors.point))
      (fun a j => K.anchors.point (K.indexAt E C'.earlier a) (L'.records j)) accuracy) :
    L.RecordError ((G.extend C'.suffix).hitScale (w.current J₁ ∘ J₁.anchors.point))
      (fun a j => J₁.anchors.point (J₁.indexAt E (G.extend C'.suffix).earlier a) (L.records j)) accuracy := by
  obtain ⟨pointY, pointK, same⟩ := Retention.composite_points later₂ laterD G.earlier mapsB mapsA matchOut
    through C' hitsC' proj C'.initial
  have tend : Tendsto (K.indexAt E C'.earlier) atTop atTop :=
    (Endpoint.indexAt_strictMono C'.earlier).tendsto_atTop
  have idx : J₁.indexAt E (G.extend C'.suffix).earlier = w' ∘ K.indexAt E C'.earlier := by
    change J₁.indexAt E (G.earlier.trans C'.earlier) = _
    rw [Endpoint.indexAt_trans G.earlier C'.earlier, time]
  have kept : ∀ᶠ a in atTop, J₁.inputAt K G.earlier (K.anchors.point (K.indexAt E C'.earlier a)) =
      J₁.anchors.point (J₁.indexAt E (G.extend C'.suffix).earlier a) := by
    filter_upwards [tend.eventually anchors] with a ha
    rw [idx]
    exact ha
  have scale : ∀ᶠ a in atTop, (G.extend C'.suffix).hitScale (w.current J₁ ∘ J₁.anchors.point) a =
      C'.hitScale (u.current K ∘ K.anchors.point) a := by
    filter_upwards [kept] with a ha
    change w.current J₁ (J₁.anchors.point (J₁.indexAt E (G.extend C'.suffix).earlier a)) =
      u.current K (K.anchors.point (K.indexAt E C'.earlier a))
    rw [eqU (K.anchors.admissible _), Function.comp_apply, ha]
  exact Layout.composite_start_error later₂ laterD G.earlier passive₂ passiveB cnt₂ hk freshEq inputs₂ C' L' refsB
    recordsD L records pointY pointK same kept scale own

#print axioms Layout.bounded_composite_own_error

end Hilbert16.CleanRoom
