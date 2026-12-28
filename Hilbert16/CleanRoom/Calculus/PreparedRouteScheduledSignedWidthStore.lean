import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWidth
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The exact signed width on a prepared storage recut -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- Store a width evaluated on the selected physical reference inputs.
Its strict exponent, affine log unit and signed scalar calibration
remain literal identities at the exact storage hits.
Source: `04-calculus.tex:197–205`; `05-elimination.tex:103–118,233–245,354–372`. -/
theorem ScheduledPreparedFormationOn.store_signed_width (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) (w : Fin (D.d + 1)) (ν : FlagExponent D.m) (strict : 0 < ν)
    (c : ℝ) (u : Space D.n) (sign : ℝ)
    (calibrated : ∀ a, scheduledSamples D w a = sign *
      ((D.slots 0).monomial ν (D.anchors.point a) *
        Real.exp (-(c + ∑ j, u j * packetOrdinaryInput (D.anchors.point a) j)))) :
    let f : PacketFormula (D.d + 1) D.n D.m D.k :=
      .mul (.logUnit c u) (.monomial (exponentCoordinates D.m ν))
    ∃ (valid : Stage.wellFormed D.slots D.anchors f)
      (read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots f))
      (positive : (read.next.fields read.slot).Positive),
      let J := (D.chain.absorb f valid read positive).endpoint
      let width := Fin.last (D.d + 1)
      (∀ s μ, ((J.slots width).core.tree.array s).coeff μ ≠ 0 → 0 < μ) ∧
      (∀ x ∈ (J.slots 0).core.realDomain,
        (J.slots width).value x = (J.slots 0).monomial ν x *
          Real.exp (-(c + ∑ j, u j * packetOrdinaryInput x j))) ∧
      ∀ a, (J.slots w.castSucc).value (J.anchors.point a) = sign * (J.slots width).value (J.anchors.point a) := by
  dsimp only
  obtain ⟨valid, read, positive, _, support, formula⟩ :=
    ScheduledPreparedFormationOn.store_promotion_width formation D ν strict c u
  refine ⟨valid, read, positive, support, formula, ?_⟩
  intro a
  let x := read.storedMap.anchors.point a
  let s := read.storedMap.subsequence
  have room := read.storedMap.anchors.admissible a
  have hit : x = D.anchors.point (s a) := read.storedMap.exact_hit a
  have oldValue : (read.stored w.castSucc).value x = (D.slots w).value (D.anchors.point (s a)) :=
    (read.stored_old_value w room).trans (congrArg (D.slots w).value hit)
  have scales : (read.stored 0).scale x = (D.slots 0).scale (D.anchors.point (s a)) :=
    (funext (read.storedMap.current_scale x room)).trans (congrArg (D.slots 0).scale hit)
  have monomial := congrArg (fun z : Space D.m => Real.exp (-(∑ j, exponentCoordinates D.m ν j * z j))) scales
  change (read.stored 0).monomial ν x = (D.slots 0).monomial ν (D.anchors.point (s a)) at monomial
  have logarithm := congrArg (fun y : Space (D.n + D.k) =>
    Real.exp (-(c + ∑ j, u j * packetOrdinaryInput y j))) hit
  exact oldValue.trans ((calibrated (s a)).trans
    (congrArg (sign * ·) ((formula x room).trans (congrArg₂ (· * ·) monomial logarithm)).symm))

#print axioms ScheduledPreparedFormationOn.store_signed_width

end Hilbert16.CleanRoom.Route
