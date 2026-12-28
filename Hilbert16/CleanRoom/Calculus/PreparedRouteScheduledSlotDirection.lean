import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveProducts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Normalization and direction at a selected numerical slot -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} (G : ScheduledLeading H.endpoint i) {p : ℕ}

/-- The selected normalization is followed by an invertible
ordinary change. Retain the actual store and move so that earlier
physical maps and their charges can be followed through both.
Source: `05-elimination.tex:687–724`. -/
structure ScheduledDirection (G : ScheduledLeading H.endpoint i) (p : ℕ) where
  read : ScheduledPreparedState.Reading Y B
    (value Y (.mul (.base i) (.monomial (-exponentCoordinates m G.exponent))))
  positive : (read.next.fields read.slot).Positive
  L : Space (n+1) ≃L[ℝ] Space (n+1)
  turn : Move.ScheduledPreparedMove
    (.affine b (Fin.append (0 : Space n) (0 : Space 1)) L) read.stored read.storedMap.anchors
  germ : Space (n+1) → ℝ
  analytic : AnalyticAt ℝ germ (Fin.append (0 : Space n) (0 : Space 1))
  coefficient : ∀ side, ((turn.slots (Fin.last (d+1))).core.tree.array side).coeff 0 =
    realCoefficientGerm germ analytic
  lower : ∀ j < p, iteratedFDeriv ℝ j germ (Fin.append 0 0) (fun _ => Pi.single (Fin.last n) 1) = 0
  top : iteratedFDeriv ℝ p germ (Fin.append 0 0) (fun _ => Pi.single (Fin.last n) 1) ≠ 0

theorem ScheduledLeading.choose_direction (formation : ScheduledPreparedFormationOn source)
    (order : G.Order p) : Nonempty (ScheduledDirection G p) := by
  let c : Space (n + 1) := Fin.append (0 : Space n) (0 : Space 1)
  have cZero : c = 0 := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [c]
  obtain ⟨positive, lower, v, top⟩ := order
  have vne : v ≠ 0 := by
    intro same
    subst v
    exact top (ContinuousMultilinearMap.map_coord_zero _ (⟨0, positive⟩ : Fin p) rfl)
  obtain ⟨L, sends⟩ := last_axis (n := n) v vne
  let f : PacketFormula (d + 1) (n + 1) m k :=
    .mul (.base i) (.monomial (-exponentCoordinates m G.exponent))
  have normalized : ∃ read : ScheduledPreparedState.Reading Y B (value Y f),
      (read.next.fields read.slot).Positive ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 =
        ((Y i).core.tree.array sign).coeff G.exponent := formation.leading_read H.endpoint i G.exponent G.first
  obtain ⟨read, readPositive, exactCoeff⟩ := normalized
  have valid : Stage.wellFormed Y B f := ⟨trivial, trivial⟩
  let I := H.absorb f valid read readPositive
  let turn := Move.ScheduledPreparedMove.affine_of_record (B := read.storedMap.anchors) (c := c) L
    I.rawReady.2.2.1 I.rawReady.2.2.2 (I.recorded.affine L)
  let j := Fin.last (d + 1)
  have storedCoeff (side : Bool) : ((read.stored j).core.tree.array side).coeff 0 =
      realCoefficientGerm G.germ G.analytic := by
    dsimp only [j]
    rw [read.stored_last]
    exact (exactCoeff side).trans (G.coefficient side)
  obtain ⟨movedAn, movedCoeff⟩ := Move.ScheduledPreparedMove.affine_germ L turn j G.analytic storedCoeff
  let ψ := affineOrdinaryMap b c L
  have diagonal (q : ℕ) : iteratedFDeriv ℝ q (G.germ ∘ ψ) c (fun _ => Pi.single (Fin.last n) 1) =
      iteratedFDeriv ℝ q G.germ b (fun _ => v) := by
    calc
      _ = ambientJet (List.replicate q (Fin.last n)) (G.germ ∘ affineOrdinaryMap b c L) c :=
        (repeated_jet movedAn (Fin.last n) q).symm
      _ = _ := by
        rw [cZero]
        have h := affine_diagonal (n := n+1) (b := b) G.analytic L (Fin.last n) q
        rw [sends] at h
        exact h
  exact ⟨read, readPositive, L, turn, G.germ ∘ ψ, movedAn, movedCoeff,
    fun j hj => (diagonal j).trans (lower j hj v), (diagonal p).trans_ne top⟩

#print axioms ScheduledLeading.choose_direction

end Hilbert16.CleanRoom.Route
