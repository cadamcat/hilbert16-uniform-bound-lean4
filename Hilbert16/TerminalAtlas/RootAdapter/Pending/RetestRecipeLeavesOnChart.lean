import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalAnalyticRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalCoordinateRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedMonomialFamily
/-! # The finite leaf requests of the refined recipe

The analytic leaves require one common ordinary domain. The coordinate
and displayed monomial leaves are built directly on the same frame.
Only the addressed primitive occurrences require a selected replay.
Source: `04-calculus.tex:95–109,185–241,315–354,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open Joint

variable {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- Intersect the actual ordinary domains named by the analytic leaves
after pulling them back along the retained ordinary coordinates. -/
def recipeOrdinaryDomain (ord : Fin n ↪ Fin N) : RootExpression C → Set (ComplexSpace N)
  | .analytic _ _ U .. => (fun z => z ∘ ord) ⁻¹' U
  | .polynomial _ fs => ⋂ i, recipeOrdinaryDomain ord (fs i)
  | _ => univ

/-- The pullbacks of the finitely many leaf domains have a common open
neighbourhood of the refined ordinary point. -/
theorem recipeOrdinaryDomain_open_center (ord : Fin n ↪ Fin N) {c : Space N}
    (base : (fun i => c (ord i)) = b) (f : RootExpression C) :
    IsOpen (recipeOrdinaryDomain ord f) ∧ complexify c ∈ recipeOrdinaryDomain ord f := by
  induction f with
  | primitive => exact ⟨isOpen_univ, mem_univ _⟩
  | coordinate => exact ⟨isOpen_univ, mem_univ _⟩
  | monomial => exact ⟨isOpen_univ, mem_univ _⟩
  | analytic g G U hg op center hol germ =>
    let selector : ComplexSpace N →L[ℂ] ComplexSpace n := coordinateSelector ord
    have same : selector (complexify c) = complexify b :=
      funext fun i => congrArg Complex.ofReal (congrFun base i)
    exact ⟨op.preimage selector.continuous, show selector (complexify c) ∈ U by rw [same]; exact center⟩
  | polynomial p fs ih =>
    exact ⟨isOpen_iInter_of_finite (fun i => (ih i).1), mem_iInter.mpr fun i => (ih i).2⟩

variable {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)}

end Hilbert16.CleanRoom.Refinement
