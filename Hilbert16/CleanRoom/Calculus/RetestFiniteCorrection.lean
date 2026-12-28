import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestNarrowSequence
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Retesting a correction on finitely many original anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

theorem Endpoint.first_adjustCoordinates (E : Endpoint source) (offset : ℕ → Space (E.n + E.k))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (room : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)) :
    (E.adjustCoordinates offset small fixed room).first = E.first := by
  have path : (E.adjustCoordinates offset small fixed room).path = Position.append E E.path .adjust id id := by
    cases E
    rfl
  unfold Endpoint.first
  rw [path]
  cases E.path <;> rfl

/-- The zero correction of an endpoint: the same anchors, recorded as a correction step.
Source: `05-elimination.tex:138–155,387–400`. -/
def Endpoint.zeroCorrection (D : Endpoint source) : Endpoint source :=
  D.adjustCoordinates (fun _ => 0) tendsto_const_nhds (fun _ _ => rfl)
    ⟨D.anchors, by simp only [add_zero]⟩

/-- Record the actual old correction after a cofinal selection past its finite support.
The corresponding refined correction can be zero at every chosen anchor. Its room and
regime are supplied by the already reached matched stage.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:43–48,138–155,387–400`. -/
theorem Retention.replay_finiteCorrection {E D : Endpoint source} (p : Retention E D)
    {sub : ℕ → ℕ} (same : p.chronological sub)
    (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (room : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (selected : ∀ a, offset (sub a) = 0)
    (exactHit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a)) :
    D.zeroCorrection.first = D.first ∧
      ∃ (out : Retention (E.adjustCoordinates offset small fixed room) D.zeroCorrection),
        out.sameInsertion p ∧ out.chronological sub ∧
          ∀ a, out.project (D.zeroCorrection.anchors.point a) =
            (E.adjustCoordinates offset small fixed room).anchors.point (sub a) := by
  let zero : ℕ → Space (D.n + D.k) := fun _ => 0
  have zeroSmall : Tendsto zero atTop (𝓝 0) := tendsto_const_nhds
  have zeroFixed : ∀ a i, zero a (Fin.natAdd D.n (D.oldFree i)) = 0 := fun _ _ => rfl
  have newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + zero a) :=
    ⟨D.anchors, by simp only [zero, add_zero]⟩
  have near : p.CorrectionRoom newRoom.choose.point :=
    p.correctionRoom_of_fixedFree same.1 newRoom.choose.point (fun a => by
      rw [newRoom.choose_spec]
      simp only [zero, add_zero])
  have shift : ∀ᶠ a in atTop, p.project (zero a) = offset (sub a) :=
    Eventually.of_forall fun a => by
      rw [selected a]
      funext j
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;> simp [Retention.project, zero]
  let out := p.adjustCoordinates small zeroSmall fixed zeroFixed room newRoom
  refine ⟨D.first_adjustCoordinates zero zeroSmall zeroFixed newRoom, out,
    ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩,
    p.chronological_adjustCoordinates small zeroSmall fixed zeroFixed room newRoom same shift near, ?_⟩
  intro a
  change p.project (newRoom.choose.point a) = room.choose.point (sub a)
  rw [newRoom.choose_spec, room.choose_spec]
  simpa only [zero, selected a, add_zero] using exactHit a

#print axioms Endpoint.zeroCorrection
#print axioms Retention.replay_finiteCorrection

end Hilbert16.CleanRoom
