import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.FactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolFactors
/-! # A common source factor for finitely many owning-symbol requests -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.IndependentDerivatives
open Hilbert16.CleanRoom.ScaleLoss (exists_positive_floor)
open Hilbert16.RetestCompatibility.DerivativePassive (retainedSymbols_factorsBeforeCeiling)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} (S : RealSquarePacketSystem P)

/-- The owning-symbol factors pay the same lower bound at every request
in each of the represented classes. -/
def ContextSymbolFactorAt {r : ℕ}
    (model : Fin m → Fin q → Bool → Fin r → PacketRequest m (n + q) k (Fin.append b u)) (factor : ℝ) : Prop :=
  ∀ j i im, ∃ theta : PacketRequest m (n + q) k (Fin.append b u) → ℝ,
    OwningSymbolFactorTransport (contextSymbols S j (unknownDerivativeSlot n k i im)) theta ∧
    SymbolBackstepStable (contextSymbols S j (unknownDerivativeSlot n k i im)) ∧
    ∀ p R, (model j i im p).SameBeforeCeiling R → factor ≤ theta R

/-- Choose one positive factor for the request classes of the actual
owning symbols. The finite representatives determine the lower bound
before their angles, and the original symbols retain their transports.
Source: `04-calculus.tex:34–77,356–432,795–855`. -/
theorem exists_contextSymbolFactorFloor {r : ℕ}
    (model : Fin m → Fin q → Bool → Fin r → PacketRequest m (n + q) k (Fin.append b u)) :
    ∃ factor : ℝ, 0 < factor ∧ factor ≤ 1 ∧ ContextSymbolFactorAt S model factor := by
  choose theta positive fixed bounds stable using fun (j : Fin m) (i : Fin q) (im : Bool) =>
    retainedSymbols_factorsBeforeCeiling S.context S.contextData j (unknownDerivativeSlot n k i im)
  let factors (p : Fin m × Fin q × Bool × Fin r) : ℝ :=
    theta p.1 p.2.1 p.2.2.1 (model p.1 p.2.1 p.2.2.1 p.2.2.2)
  obtain ⟨floor, floorPositive, floorLe⟩ :=
    exists_positive_floor factors (fun p => positive p.1 p.2.1 p.2.2.1 _)
  refine ⟨min floor 1, lt_min floorPositive one_pos, min_le_right _ _, fun j i im =>
    ⟨theta j i im, bounds j i im, stable j i im, fun p R same => ?_⟩⟩
  rw [← fixed j i im _ _ same]
  exact (min_le_left _ _).trans (floorLe (j, i, im, p))

#print axioms exists_contextSymbolFactorFloor

end Hilbert16.CleanRoom.Series
