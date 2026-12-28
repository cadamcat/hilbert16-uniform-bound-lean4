import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledSideCharge
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledSideJet
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
import Hilbert16.CleanRoom.Calculus.ScheduledSideSmall
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFamily
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeRaw
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSafe
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSmall
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The uniform side bound on a controlled family

Use one common threshold for the analytic correction, scale
correction and the initial growth estimates. Only the existence
of a real bound for each corrected function remains to be checked.
Source: `03-separation.tex:435–499,799–899,1335–1374`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.Series
open JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {lead : ℝ}

set_option maxHeartbeats 3200000 in
theorem JetWeight.sideFamily (W : JetWeight F p) (regime : PacketRegimeWitness C)
    (rates : CommonFar A A.threshold) (angular : O.family.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) (wide : 4 ≤ R.collarWindowConstant)
    (empty : [] ∈ R.derivatives) (hw : w ∈ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (gaps : JetGapsBelow O w lead p.val) :
    ∃ (H : RateThreshold m) (M : ℝ), CommonFar A H ∧ 0 ≤ M ∧
      ∀ i a, (A.test i).geometry.commonStart < a → (O.family.test i).geometry.commonStart < a →
        lead ≤ a - ((A.test i).workingAnchor - R.backstep) →
        (∀ u, a ≤ u → H.Ready (A.test i).path u) →
        let T := O.family.test i
        ∃ g S, SideGeometry T p a S ∧ DiffContOnCl ℂ g (sideCut T p a) ∧ W.Near (O.evaluation i) w a 1 g ∧
          ((∃ L, ∀ w ∈ sideCut T p a, w.im = 0 → ‖g w‖ ≤ L) →
            ∀ z ∈ innerProxyDomain T.geometry p, a + wedgeSpan m ≤ z.re →
              ‖g z‖ ≤ Real.exp (M * (sideCharge p T.geometry.sideWeight S z).re +
                M * (Real.exp 1 * Real.exp (T.path.referenceLog p z.re / 9)))) := by
  obtain ⟨H, K, B, named, family⟩ := W.wedgeFamily regime O rates angular explicit short wide
    empty hw labels coeff
  obtain ⟨J, common, correct⟩ := W.sideJet rates angular hw (fun _ x => x) empty labels coeff presence gaps one_pos
  obtain ⟨G, cg, choose⟩ := sideGeometry O rates angular empty p
  obtain ⟨L, P, cl, price, band⟩ := W.wedgeRaw O rates wide hw labels coeff
  refine ⟨⟨H.comparisons ++ J.comparisons ++ G.comparisons ++ L.comparisons⟩, sidePrice P K B p,
    ((named.append common).append cg).append cl, price.trans (le_max_left _ _), ?_⟩
  intro i a left past after ready T
  have rl (u) (hu : a ≤ u) := (RateThreshold.ready_append _ L).mp (ready u hu)
  have rg (u) (hu : a ≤ u) := (RateThreshold.ready_append _ G).mp (rl _ hu).1
  have both (u) (hu : a ≤ u) := (RateThreshold.ready_append H J).mp (rg u hu).1
  obtain ⟨g, hol, close⟩ := correct i a past after (fun u hu => (both u hu).2)
  obtain ⟨S, sc⟩ := choose i a past (fun u hu => (rg u hu).2)
  obtain ⟨Z, data⟩ := family i a left past (fun u hu => (both u hu).1) g
    (hol.mono (goodCut_sideCut T p a)) close
  refine ⟨g, S, sc, hol, close, fun axis z hit late => data.sideSmall sc ?_ hol axis hit late⟩
  intro v hv fringe
  have ha := (sideCut_closed hv).1
  have top : p < p → signedHeight (wedgeSign v) v ≤ (T.geometry.room (wedgeSign v) p).good v.re :=
    fun h => (lt_irrefl _ h).elim
  exact (band i p le_rfl v ((T.geometry.room _ _).fringe_subset_belowSide fringe)
    (rl _ ha).2 (g v) (S p v) (by linarith [sc.large v hv p le_rfl])
    (sc.near p le_rfl v hv p le_rfl fringe.1 top) (close p le_rfl v ha fringe.1 top)).side fringe

#print axioms JetWeight.sideFamily

end Hilbert16.CleanRoom.Route
