import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.ResponseFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveResponseCommonStart
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveResponseFacts
/-! # Room growth of a lifted planned response -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
  {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
  {W : PacketRequest m n k b} {R : PacketRequest m (n + q) k (Fin.append b r)}

theorem passiveResponse_anchor_eq {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i)))
    (i : ι) : (O.family.test i).workingAnchor =
      max (A.test i).workingAnchor (O.family.test i).workingAnchor := by
  apply Eq.symm
  apply max_eq_right
  have starts : (A.test i).geometry.commonStart ≤ (O.family.test i).geometry.commonStart :=
    flagPacketResponse_commonStart_le O i
  rw [(A.test i).geometry_backstep, (O.family.test i).geometry_backstep] at starts
  change (A.test i).workingAnchor - W.backstep ≤ (O.family.test i).workingAnchor - W.backstep at starts
  linarith

/- Proof sketch. Obtain `⟨K, hK⟩ := A.ordinary_room_growth` and use the same `K`. Fix `i sign j z`
with `z` in the room of `O.family.test i` (the room of the extended test, by `passiveExtendTest`'s
`geometry := U.geometry`) and `O.family.threshold.Ready (O.family.test i).path z.re`.
(1) `z` lies in the room of `A.test i`: `O.domain_subset i sign j` (the pushed test has `A.test i`'s
geometry, `passivePushTest`).
(2) `A.threshold.Ready (A.test i).path z.re`: `O.family_ready i z.re` (the pushed family has
`A.threshold` and `A.test i`'s path).
(3) The extended ordinary value is `(A.test i).ordinary.value` (`passiveMixedOrdinary`, `value := A.value`),
so the derivatives agree.
(4) The scale terms agree: `O.family_logarithm i sign j z` gives the same band logarithm, hence the same
`BandDetermination.scale j z`; `enteringExceptional` reads only `uncappedAnchor` (`FreePath.exceptional`),
and `(O.same_inputs i).2.2.2.1` equates the two `uncappedAnchor`s.
Then `hK i sign j z (1) (2)` is the claim.
source: 04-calculus.tex:46–62; 03-separation.tex:93–95.
constants: the constant `K` of `A.ordinary_room_growth`, unchanged. -/
/-- The lifted old response keeps the room growth of the new family on the narrowed rooms, past the
narrowed threshold: the lifted values are the new family's values, and the response keeps the
seed's readiness and band logarithms.
Source: 04-calculus.tex:46–62,1089–1144; 03-separation.tex:93–95. -/
theorem passiveResponseLift_growth (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i))) :
    OrdinaryRoomGrowth
      (fun i => passiveExtendTest (O.family.test i) R
        (passiveMixedOrdinary (A.test i).ordinary (O.family.test i).ordinary)
        (max (A.test i).workingAnchor (O.family.test i).workingAnchor) (passiveResponse_anchor_eq A E O i)
        ((passiveResponseFacts hW A E O).range i) ((passiveResponseFacts hW A E O).start_le i))
      O.family.threshold := by
  obtain ⟨K, hK⟩ := A.ordinary_room_growth
  refine ⟨K, fun i sign j z hz _ hready => ?_⟩
  have hroom : z ∈ ((A.test i).geometry.room sign j).domain := O.domain_subset i sign j hz
  have hA : A.threshold.Ready (A.test i).path z.re := O.family_ready i z.re hready
  have hlog := hK i sign j z hroom ((A.test i).cut_le_re_of_mem_room hroom) hA
  have hscale : ((O.family.test i).geometry.determination sign j).scale j z =
      ((A.test i).geometry.determination sign j).scale j z := by
    unfold BandDetermination.scale
    exact congrArg Complex.exp (O.family_logarithm i sign j z hz)
  have hunc : (A.test i).path.uncappedAnchor = (O.family.test i).path.uncappedAnchor :=
    (O.same_inputs i).2.2.2.1
  have hentering : (O.family.test i).path.enteringExceptional j =
      (A.test i).path.enteringExceptional j := by
    unfold FreePath.enteringExceptional FreePath.exceptional
    rw [hunc]
  rw [← hscale, ← hentering] at hlog
  exact hlog

end Hilbert16.OrdinaryPacketPackages
