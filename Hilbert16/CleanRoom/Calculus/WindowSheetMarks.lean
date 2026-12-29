import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.WindowSheetService
/-! # The old marks of a window sheet. -/
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {W : PacketRequest m (n + q) k (Fin.append b u)}
  {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι} {N : ℕ}

/-- A trial on a window sheet uses the old marks of the same free path. -/
def WindowSheetService.old (X : WindowSheetService G V mark branch J ρ W A N) (i : X.Index) :
    Bool → Fin m → Tag :=
  V.mark (A.test (X.member i)).path.freeLog

end Hilbert16.CleanRoom.Series
