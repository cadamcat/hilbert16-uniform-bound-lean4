import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FlagLogBound
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.ResidualTransfer
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedBackground
/-! # Evaluation of the residual test at the completed anchor

The chain and the initial ratio are read from the given promotion.
The later scale limits are the actual flag of the endpoint. Tracking
and the ordinary partial limits follow from the prefix of this history.
Source: `05-elimination.tex:120–175,319–332,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {p : Promotion l I.m I.k} {w : StageWidth I} {ξ : Fin (I.n + I.k)}
  {ret : Retention X I}

theorem Segment.large_at_start (V : Segment X I E) (i : Fin I.m) :
    Tendsto (fun t => I.field.scale (V.atStart (E.anchors.point t)) i) atTop atTop := by
  refine (E.anchors.flag.diverges (Fin.cast V.sameFlag i)).congr' (Eventually.of_forall fun t => ?_)
  exact (V.hit_flag t i).symm.trans (congrFun (RealPacketField.scale_eq_real I.field
    (V.atStart (E.anchors.point t)) (V.earlier.inside _ (E.anchors.admissible t))).symm i)

theorem ResidualChain.at_hit (h : ResidualChain p ret I w ξ True)
    (dim : l + 1 = I.n) (width : HEq w (p.width (d := I.d + 1))) (slot : HEq ξ p.directSlot)
    (V : Segment X I E)
    (fixed : ∀ j, p.residual = .free j → j ∉ range ret.free →
      ∀ᶠ t in atTop, ∀ i, i ∉ range I.F.freeNode →
        Target.backgroundPartial I.field.core (V.atStart (E.anchors.point t))
          (Pi.single (Fin.natAdd I.n j) 1) i = 0) :
    ∀ᶠ t in atTop, 1 / 2 ≤ |fderiv ℝ (Real.log ∘ w.current I)
      (V.atStart (E.anchors.point t)) (Pi.single ξ 1)| := by
  obtain ⟨same, r, node, sole, dep, first, adj, unit, raw, _, test⟩ := h
  simp only [Fin.cast_eq_self] at sole test
  exact sole.transfer dim width slot (fun i => (dep i).2) first adj unit
    (fun j hj => (raw j hj).2) (fun i => (I.slots i).value)
    I.history.chain.tracked_background test V.earlier.tracks_anchors
    (Eventually.of_forall fun t => V.earlier.inside _ (E.anchors.admissible t))
    V.large_at_start (fun j hj => fixed j hj (raw j hj).1)

#print axioms Segment.large_at_start
#print axioms ResidualChain.at_hit

end Hilbert16.CleanRoom
