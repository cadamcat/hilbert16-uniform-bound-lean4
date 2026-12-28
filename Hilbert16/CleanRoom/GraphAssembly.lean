import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A regular change from the common graph of the old scalars -/

set_option autoImplicit false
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

/-- Supply the solution of the exact square using one numerical
branch and one library for all of its old scalar slots. The chosen
data of the old square are unchanged.
Source: `04-calculus.tex:210–241,943–1105`. -/
theorem solve_of_graphSlots
    {room : PacketRealImplicitRoom (system Y indices ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    {graph : LiftedImplicitGraph (system Y indices ready reg) room branch}
    {out : Fin (d + 1) → PacketCore graph.Lift F n b}
    (laws : ∀ i, ComplexDatumLaw (out i)) (frame : SharedFrame out)
    (slots : ∀ i, PulledSlot graph (Y i) (out i))
    (forward : ComparisonGraph graph) :
    (solve Y indices ready reg).isSome := by
  classical
  have h : Nonempty (Solution Y indices ready reg) :=
    ⟨room, branch, graph, out, common_of_graphSlots ready.2.1 laws frame slots, slots, forward⟩
  unfold solve
  rw [dite_eq_left h]
  rfl

/-- After erasing the solved state the selected independent anchors
lie in the graph room on a tail. Source: `04-calculus.tex:675–687,943–953`. -/
theorem Solution.domain_tail (J : Solution Y indices ready reg)
    (W : PacketRegimeWitness (Y 0).core) :
    ∀ᶠ a in atTop, eraseGraphState (W.point a) ∈ (J.scalar 0).core.realDomain := by
  obtain ⟨O, _, targets⟩ :=
    (J.2.2.2.property.2.1 0).cofinal (PacketRequest.nonempty m (n+q) k _).some
  exact packetRegime_eventually_of_targets W O
    (fun x => eraseGraphState x ∈ (J.2.2.2.val 0).realDomain) targets

#print axioms common_of_graphSlots
#print axioms solve_of_graphSlots
#print axioms Solution.domain_tail

end Stage
end Hilbert16.CleanRoom
