import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
/-! # The solved list from its members

The solved members of an old list, with the estimates of their served requests and the columns of the old answers, give
the answered requests of their list over a served chart of the solved frame (`exists_solvedAnswers`). Read over the
first listed member, whose frame is the solved frame, these answers are the answered clause of the law of the finite list
of the members. The other clauses are the service of the solved chart with rooms below one ceiling of the angles, the
marks and the readings of the members at the marks, one coherence order and their trees pruned at their zero prefixes;
with a regime of the first member and its cofinal room the members form a solved list, which has the law of a list. The service of the solved
chart is where the lead of the old laws enters: the old angular estimates are read on served families near their starts.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,210–241,663–673,795–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- The first listed member has the frame of the solved members when its real room lies in theirs. -/
theorem SolvedMembers.sameFrame [NeZero v] (lists : Fin v → ItemDomainLists m n b)
    (domain : (X.atom lists 0).core.realDomain ⊆ C'.realDomain) : SameFrame C' (X.atom lists 0).core :=
  ⟨(X.atom lists 0).backgroundAtlas_frame.symm, (X.atom lists 0).background_frame.symm,
    (X.atom lists 0).logarithm_frame.symm, (X.atom lists 0).realLift_frame.symm,
    (X.atom lists 0).freeDomain_frame.symm, domain⟩

end Hilbert16.CleanRoom.Series
