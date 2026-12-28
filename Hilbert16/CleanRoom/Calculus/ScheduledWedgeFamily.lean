import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeAbsorption
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeMaximum
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeRaw
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeRoom
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # The common growth data on an arbitrary late cut

The finite set of retained scales, the entering collars and the
backward choices of safe columns use one numerical threshold.
Source: `03-separation.tex:149–172,435–499,1335–1374`,
`04-calculus.tex:34–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {p j : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))}

def JetWeight.Near (W : JetWeight F p) (E : PacketEvaluation C T)
    (w : List (ComplexDerivativeSlot (n + k))) (a η : ℝ) (g : ℂ → ℂ) : Prop :=
  ∀ j, j ≤ p → ∀ z : ℂ, a ≤ z.re →
    z ∈ (T.geometry.room (wedgeSign z) j).domain →
    (j < p → signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) j).good z.re) →
    ‖g z - W.error E (wedgeSign z) j w z‖ ≤ η

set_option maxHeartbeats 3200000 in
theorem JetWeight.wedgeFamily (W : JetWeight F p) (regime : PacketRegimeWitness C)
    (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold) (angular : O.family.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) (wide : 4 ≤ R.collarWindowConstant)
    (empty : [] ∈ R.derivatives) (hw : w ∈ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain) :
    ∃ (H : RateThreshold m) (K B : ℝ), CommonFar A H ∧
      ∀ i a, (A.test i).geometry.commonStart < a → (O.family.test i).geometry.commonStart < a →
        (∀ u, a ≤ u → H.Ready (A.test i).path u) →
        ∀ g, DiffContOnCl ℂ g (goodCut (O.family.test i) p a) → W.Near (O.evaluation i) w a 1 g →
        ∃ S, WedgeData (O.family.test i) p a K B S g (SafeColumn (O.evaluation i) O.bounds.threshold O.bounds.constant ·) := by
  classical
  choose gate common scales using scaleWindow O rates angular empty
  obtain ⟨L, cl, all⟩ := exists_common_threshold_of_finite A gate common
  obtain ⟨G, K, cg, price, band⟩ := W.wedgeRaw O rates wide hw labels coeff
  obtain ⟨N, cn, pick⟩ := wedgeLeftColumn regime O rates explicit short rates
  obtain ⟨J, cj, absorb⟩ := absorptionThreshold O.family angular
  obtain ⟨B, base, room⟩ := wedgeBoxRoom O.family
  let H : RateThreshold m := ⟨L.comparisons ++ G.comparisons ++ N.comparisons ++ J.comparisons⟩
  have named : CommonFar A H := by
    intro e he
    simp only [H, List.mem_append] at he
    rcases he with ((h|h)|h)|h
    · exact cl e h
    · exact cg e h
    · exact cn e h
    · exact cj e h
  refine ⟨H, K, B, named, ?_⟩
  intro i a start past ready g hol close
  let T := O.family.test i
  have rj (u) (hu : a ≤ u) := (RateThreshold.ready_append _ J).mp (ready u hu)
  have rn (u) (hu : a ≤ u) := (RateThreshold.ready_append _ N).mp (rj u hu).1
  have rg (u) (hu : a ≤ u) := (RateThreshold.ready_append L G).mp (rn u hu).1
  choose S coord using fun j => scales j i a past (fun u hu => all (rg u hu).1 j)
  have raw (j : Fin m) (hj : j ≤ p) (z : ℂ) (hz : z ∈ closure (goodCut T j a))
      (hit : z ∈ (T.geometry.room (wedgeSign z) j).belowSide) := by
    obtain ⟨late, below⟩ := (innerGoodDomain_slab_closure T.geometry j past).1 z hz
    exact band i j hj z hit (rg _ late).2 (g z) (S j z) ((coord j).large _ hz)
      ((coord j).near j le_rfl z late hit.1 (below _)) (close j hj z late hit.1 (fun _ => below _))
  refine ⟨S, past, price, base, coord, hol, ?_, ?_, ?_,
    fun j hj z hz hit => ⟨(raw j hj z hz hit).bound, (raw j hj z hz hit).safe⟩, ?_⟩
  · intro u late
    have hu : a ≤ u := by unfold bandDelay at late; linarith [bandSpan_pos]
    obtain ⟨x, _, first, before, chosen, early, _⟩ := pick i u (by linarith) (rn _ hu).2
    exact ⟨x, first, before, chosen, early⟩
  · intro j q next big
    obtain ⟨low, high⟩ := room i j q next big
    exact ⟨low, fun x u after => high x u (past.trans_le after)⟩
  · intro j z hz
    obtain ⟨late, below⟩ := (innerGoodDomain_slab_closure T.geometry j past).1 z hz
    obtain ⟨q, le, hit, top⟩ := wedgeCover (G := T.geometry) (past.trans_le late) (wedgeSign_height z) (below _)
    have pay := absorb i (wedgeSign z) q j le z hit.1 (wedgeSign_height z) top ((O.ready_iff i J _).mpr (rj _ late).2)
    have near := (coord j).near q le z late hit.1 top
    have cost := (abs_le.mp ((Complex.abs_re_le_norm _).trans near)).1
    rw [Complex.sub_re] at cost
    exact pay.trans (by linarith [(coord j).large _ hz])
  · intro j q next le u chosen big z hz edge window
    have level : q ≤ j := Fin.le_def.mpr (by omega)
    have mem := closure_mono (goodCut_mono T level (le_refl a)) hz
    obtain ⟨late, below⟩ := (innerGoodDomain_slab_closure T.geometry j past).1 z mem
    have hit := nextBandOutside (T := T) next (past.trans_le late) (below _) edge.ge
    exact (raw j le z mem hit).entering q next u chosen big edge window

#print axioms JetWeight.wedgeFamily

end Hilbert16.CleanRoom.Route
