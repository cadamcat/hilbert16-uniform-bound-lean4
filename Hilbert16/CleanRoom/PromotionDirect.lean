import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ResidualAtHit
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedSupport
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.CleanRoom.UnusedHistory
import Hilbert16.CleanRoom.UnusedNames
/-! # The direct logarithmic derivative on the promotion layout

Read the residual selected in the request at its actual position
in the ambient chart. The fresh free input is absent from the
retested construction. The ordinary alternative uses the same
terminal derivative limit at the original and the completed hits.
Source: `05-elimination.tex:103–175,233–245,319–332,354–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem InputPlace.ofIndex_direct {p : Promotion l m k} {i : Fin (n + k)}
    (dim : l + 1 = n) (eq : HEq i p.directSlot) :
    ofIndex i = residual p.residual := by
  subst n
  obtain rfl := eq_of_heq eq
  cases h : p.residual <;> simp [Promotion.directSlot, h, residual]

theorem LiftRequest.promotion_direct {p : Promotion l I.m I.k} {a : Space l} {ξ : Fin e}
    (mode : R.mode = .promotion d a p ξ) (V : Segment X I E) :
    ∀ᶠ i in atTop, 1 / 2 ≤ |fderiv ℝ (Real.log ∘ R.widthPower)
      (V.atStart (E.anchors.point i)) (Pi.single (R.ambientSlot (L.exogenous ξ)) 1)| := by
  have spec := R.prescribed
  rw [mode, Transverse.matchesWidth] at spec
  obtain ⟨eq, dim, _, width⟩ := spec
  subst d
  obtain ⟨j, z, slot, _, residual, _⟩ := R.sensitivity _ _ _ p ξ mode
  have pos : R.ambientSlot (L.exogenous ξ) = j := by
    apply InputPlace.ofIndex_injective
    rw [R.place_ambientSlot, InputPlace.ofIndex_direct dim slot]
    exact InputPlace.ofIndex_residual (Nat.succ.inj (dim.trans R.augmented.1))
      R.augmented.2.1 (R.promotion_slot _ _ _ p ξ mode)
  have w : R.widthPower = R.width.current I := by
    funext x
    rw [widthPower, mode, Transverse.power, pow_one]
  rw [pos, w]
  apply residual.at_hit dim width slot V
  intro u _ fresh
  have ignores := R.starts.unused
  refine Eventually.of_forall fun t i dep => ?_
  have inside := V.earlier.inside _ (E.anchors.admissible t)
  exact (ignores.2 i dep).partial_zero fresh I.field.core.realDomain_open inside
    (differentiableAt_pi.mp (I.field.core.realBackground_analytic _ inside).differentiableAt i)

#print axioms InputPlace.ofIndex_direct
#print axioms LiftRequest.promotion_direct

end Hilbert16.CleanRoom
