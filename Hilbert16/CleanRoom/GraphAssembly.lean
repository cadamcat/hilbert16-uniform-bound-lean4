import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.History
/-! # A regular change from the common graph of the old scalars -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

namespace Stage

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B}
  {Z : Fin (d + 1) → PacketCore G.Lift F n b}

/-- Positivity of the old slots passes to their pullbacks by taking
zero as the common lower bound in each sign. All the output lift
functions are the contextual one on the entire independent space.
Source: `04-calculus.tex:1068–1105`. -/
theorem common_of_graphSlots (pos : ∀ i, (Y i).Positive)
    (laws : ∀ i, ComplexDatumLaw (Z i))
    (frame : SharedFrame Z) (slots : ∀ i, PulledSlot G (Y i) (Z i)) : SeparateCommon Z := by
  have domain (i) := (frame i).2.2
  refine ⟨?_, domain, ?_, laws, ?_⟩
  · intro i
    have eq := (frame i).1
    refine ⟨eq, ?_, (frame i).2.1, (slots i).lift.trans (slots 0).lift.symm,
      (domain i).subset, fun r => ⟨r, r.refines_refl, fun t => ?_⟩⟩
    · funext sign j l
      rw [(Z i).background_raw_identity, (Z 0).background_raw_identity, eq]
    · exact Eventually.of_forall fun a => (domain i).symm.subset (t.point_admissible a)
  · intro i sign
    exact ((slots i).leading sign 0 (pos i sign)).1
  · intro i x hx
    rw [((slots i).real x hx).2.1, Complex.ofReal_im]

end Stage
end Hilbert16.CleanRoom
