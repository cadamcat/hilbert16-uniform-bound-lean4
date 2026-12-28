import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteDeferredFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteDeferredInsertion
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteSignedFloor
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.PrefixSupport
/-! # A signed promotion at the selected original indices -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The sign and the eligible saturated flag of a numerical promotion on
the selected original indices. The height sequence and the bounded
remainder are kept on its exact clock.
Source: `05-elimination.tex:103–155,233–239,725–729`. -/
structure PreparedRootPromotion (index : ℕ → ℕ) (v : ℕ → ℝ) where
  extension : FlagSaturation (packetOrdinaryFlag P.core A)
  free : Fin k ↪o Fin extension.freeCount
  eligible : FloorPlan.eligible extension free
  sign : Bool
  clock : ℕ → ℕ
  strict : StrictMono clock
  original_indices : extension.subsequence = index ∘ clock
  exponent : Space extension.scaleCount
  exponent_pos : 0 < exponentOfCoordinates extension.scaleCount exponent
  constant : ℝ
  remainder : Space extension.ordinaryCount
  signed : ∀ a,
    v (clock a) = lateralSign sign *
      Real.exp (-(∑ j, exponent j * extension.flag.sequence.scale a j) -
        (constant + ∑ j, remainder j * extension.flag.ordinary a j))

/-- Promoting on a selected clock of the original chart gives an
eligible saturation of the original flag itself, through the composite
sequence of selected indices. Source: `05-elimination.tex:103–155,233–239`. -/
theorem prepared_root_promotion_exists (later : LaterWordsFamily) (positive : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (ready : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => prepareUniform P source.1.uniform))
    (index : ℕ → ℕ) (strict : StrictMono index) (v : ℕ → ℝ)
    (zero : Tendsto v atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, v a ≠ 0) :
    Nonempty (PreparedRootPromotion (P := P) (A := A) index v) := by
  let H := PreparedChain.start (Origin.initial (source := source) positive record) rfl ready
  let J := H.subsequence index strict
  obtain ⟨sign, s, hs, _, _, plan, exactWidth⟩ := prepared_signed_floor_flag J.endpoint v zero ne
  let S := plan.extension
  let G := packetOrdinaryFlag P.core A
  let selected : FlagSaturation (Hilbert16.FlagSequences.restrictFlag G (index ∘ s) (strict.comp hs)) := S
  let extension : FlagSaturation G := FloorPlan.overOriginal selected
  refine ⟨⟨extension, plan.free, plan.eligible, sign, s ∘ S.subsequence, hs.comp S.strictMono,
    rfl, plan.exponent, plan.strict, plan.constant, plan.remainder, ?_⟩⟩
  exact exactWidth

#print axioms prepared_root_promotion_exists

end Hilbert16.CleanRoom.Route
