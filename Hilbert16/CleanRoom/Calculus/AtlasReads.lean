import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.SheetReplies
/-! # What the old answer pays for one atlas on the trials through the sheets

For one old atlas, the old answer pays on the served trials the raw functions of all sources at some items, the zero prefixes of the
backgrounds, and at every band the steps of the node: the owning symbols, the labels and budgets of the node and the equations. Then
the sheets at the marks of the free paths are served over the fringes of the inner bands and of the last band.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

namespace SheetService

/-- The atlas of a member or of one of its backgrounds. -/
def memberAtlas (C : PacketCore Tag F (n + q) (Fin.append b u)) : Option (Fin m) → PacketAtlas Tag F (n + q) (Fin.append b u)
  | none => C.toPacketAtlas
  | some l => C.backgroundAtlas l

/-- The cleaning of a member or of one of its backgrounds. -/
def memberClean (clean : Bool) : Option (Fin m) → Bool
  | none => clean
  | some _ => true

end SheetService

end Hilbert16.CleanRoom.Series
