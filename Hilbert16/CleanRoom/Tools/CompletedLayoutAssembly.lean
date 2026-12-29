import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.BoundedDomain
import Mathlib.Data.Fin.Tuple.Embedding
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.LogPadding
/-! # The whole completed layout at the corresponding reference -/

noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E I' E' : Endpoint source} {B : Segment X I E} {C : Segment X I' E'}

/-- The recorded slots followed by the exogenous slots enumerate
all independent additions in their specified respective orders. -/
def referenceEmbedding (L : Layout B e r) : Fin (r+e) ↪ Fin (I.n+I.k) :=
  ⟨Fin.addCases L.records L.exogenous,by
    intro i j eq
    induction i using Fin.addCases <;> induction j using Fin.addCases
    all_goals simp only [Fin.addCases_left,Fin.addCases_right] at eq
    · exact congrArg (Fin.castAdd e) (L.records.injective eq)
    · exact False.elim (Set.disjoint_left.mp L.disjoint ⟨_,rfl⟩ ⟨_,eq.symm⟩)
    · exact False.elim (Set.disjoint_left.mp L.disjoint ⟨_,eq.symm⟩ ⟨_,rfl⟩)
    · exact congrArg (Fin.natAdd r) (L.exogenous.injective eq)⟩

@[simp] theorem referenceEmbedding_records (L : Layout B e r) (i : Fin r) :
    L.referenceEmbedding (Fin.castAdd e i) = L.records i := by
  change Fin.addCases (motive := fun _ => Fin (I.n+I.k)) (fun j : Fin r => L.records j) (fun j : Fin e => L.exogenous j) (Fin.castAdd e i) = _
  simp only [Fin.addCases_left]

@[simp] theorem referenceEmbedding_exogenous (L : Layout B e r) (i : Fin e) :
    L.referenceEmbedding (Fin.natAdd r i) = L.exogenous i := by
  change Fin.addCases (motive := fun _ => Fin (I.n+I.k)) (fun j : Fin r => L.records j) (fun j : Fin e => L.exogenous j) (Fin.natAdd r i) = _
  simp only [Fin.addCases_right]

end Hilbert16.CleanRoom.Layout
