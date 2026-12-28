import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonCongr
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorOperand
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The first comparison after the transverse solve -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

variable {U : ScheduledPreparedEndpoint source} {used : Set (Space U.m)}

/-- The center product is read by deleting the transverse
argument on the independent chart. Its solved slots and monomials
are read there with that argument set to zero.
Source: `05-elimination.tex:233–245,264–281,307–332`. -/
structure ScheduledTaylorAlignment (L : ScheduledTaylorLeaves U D ν used)
    (S : ScheduledBatch D.chain v) (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)
    (axis : Fin D.n) (extra : ℕ) where
  ordinary : Fin U.n ↪ Fin G.result.n
  free : Fin U.k ↪o Fin G.result.k
  size : G.result.n = extra + U.n
  shift : ∀ i, (ordinary i).val = extra + i.val
  base : ∀ i, G.result.b (ordinary i) = U.b i
  clock : ℕ → ℕ
  strict : StrictMono clock
  maps : G.result.SendsBalls U (select ordinary free) clock
  center : U.NoCut
  uncut : D.NoCut
  positive : 0 < ν
  slots : ∀ i, ∀ᶠ x in G.result.sourceFilter,
    (D.slots (L.slot i)).value ∘ transverseCenter (Fin.castAdd D.k axis) ∘ (S.composite G).map =ᶠ[𝓝 x]
      (U.slots i).value ∘ select ordinary free
  powers : ∀ γ ∈ used, ∀ᶠ x in G.result.sourceFilter,
    monomialValue D.field (L.power γ) ∘ transverseCenter (Fin.castAdd D.k axis) ∘ (S.composite G).map =ᶠ[𝓝 x]
      monomialValue U.field γ ∘ select ordinary free

namespace ScheduledTaylorAlignment

variable {L : ScheduledTaylorLeaves U D ν used}
  {S : ScheduledBatch D.chain v} {G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r}
  {axis : Fin D.n} {extra : ℕ}
  (A₀ : ScheduledTaylorAlignment L S G axis extra)
  (index : ScheduledTaylorLeaves.Index U used → Fin t)

def carried (γ : Space U.m) : ScheduledCarried (G.result.d+1) G.result.m := by
  classical
  exact if h : γ ∈ used then (L.operand (.inr ⟨γ, h⟩)).carried S G (index (.inr ⟨γ, h⟩)) else .slot 0

def pair : ScheduledReplayPair U G.result where
  ordinary := A₀.ordinary
  free := A₀.free
  base := A₀.base
  clock := A₀.clock
  strict := A₀.strict
  maps := A₀.maps
  center := A₀.center
  uncut := G.uncut (S.uncut A₀.uncut)
  width := S.widthExponent G
  positive := S.width_pos G A₀.positive
  slots := fun i => .base (G.slot (S.output (index (.inl i))))
  powers := fun γ => (carried (S := S) (G := G) (L := L) index γ).formula

def names : (A₀.pair index).Names used where
  slot := fun i => G.slot (S.output (index (.inl i)))
  agrees := fun _ => rfl
  power := fun γ _ => ⟨carried (S := S) (G := G) (L := L) index γ, rfl⟩

theorem power_formula (γ : Space U.m) (h : γ ∈ used) :
    (A₀.pair index).powers γ =
      ((L.operand (.inr ⟨γ, h⟩)).carried S G (index (.inr ⟨γ, h⟩))).formula := by
  classical
  change (carried (S := S) (G := G) (L := L) index γ).formula = _
  unfold carried
  simp only [h, dite_true]

#print axioms pair
#print axioms names
#print axioms power_formula

end ScheduledTaylorAlignment
end Hilbert16.CleanRoom.Route
