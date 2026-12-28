import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OtherSign
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.WindowServedBandReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
/-! # Root reads at the marks of the free path

The first sheets of the two signs have a shared germ. The central scalar
therefore transfers across signs. A background is instead read from the
actual flag evaluation and transferred to the path mark at the point
where its germs agree.
Source: `04-calculus.tex:90–109,141–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- Once the old scalar uses its central representative at the root, a
representative of either sign serves the other at the common path mark. -/
theorem windowRootAtlas_read_of_first_marks (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (positive : 0 < m)
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (mark : Bool → Fin m → G.Lift)
    (marks : ∀ sign sign' (j : Fin m), j.val = 0 → mark sign j = mark sign' j) :
    WindowRootRead (rootAtlas A positive) T mark := by
  intro sign j first z _ s sign' s' h
  have root : (⟨j.castSucc, 0⟩ : PacketLabel m).1 = 0 := Fin.ext first
  have sameLift : mark sign' j = mark sign j := marks sign' sign j first
  revert s' h
  rw [sameLift]
  intro s' h
  have e (σ : Bool) : (rootAtlas A positive).raw σ ⟨j.castSucc, 0⟩ = A.central := rootRaw_root A σ root
  rw [e] at h ⊢
  rw [(first_sheets_germ first s s').eq_of_nhds]
  exact h

/-- At a ready root point with common germs, a chosen background seed
pays the background at the path mark. The two marks need only agree
as germs at that point. -/
theorem root_background_at_mark {K : PacketCore G.Lift F n b} {C : PacketCore Tag F (n + q) (Fin.append b u)}
    (backgrounds : ∀ sign j l, K.background sign j l = (G.atDepth sign j.castSucc).pullback G.erase (C.background sign j l))
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (seed : PacketFlagEvaluation K T)
    {sign : Bool} {j l : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {L : G.Lift}
    (same : SameGermAt (K.background sign j l) (seed.lift sign j) L (T.input z))
    (sheet : VectorRepresentativeAt (G.atDepth sign j.castSucc) L (T.input z)) :
    Nonempty (RepresentativeAt ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩) (G.erase L)
      ((G.atDepth sign j.castSucc).graphInput sheet.representative (T.input z))) := by
  obtain ⟨r⟩ := exists_representative (seed.background sign j l) hz
  have literal : RepresentativeAt (K.background sign j l) (seed.lift sign j) (T.input z) :=
    ⟨r.representative, r.contains, r.same_lift.trans (seed.background_lift sign j l)⟩
  have available : Nonempty (RepresentativeAt (K.background sign j l) L (T.input z)) := by
    obtain ⟨atMark, _⟩ := same literal
    exact ⟨atMark⟩
  rw [backgrounds, C.background_raw_identity] at available
  obtain ⟨atMark⟩ := available
  have sameInput := graphInput_germ (atMark.same_lift.trans sheet.same_lift.symm) atMark.contains.1 sheet.contains
  refine ⟨⟨atMark.representative.scalar, ?_, atMark.representative.same_lift.trans (congrArg G.erase atMark.same_lift)⟩⟩
  rw [← sameInput.eq_of_nhds]
  exact atMark.contains.2

#print axioms windowRootAtlas_read_of_first_marks
#print axioms root_background_at_mark

end Hilbert16.CleanRoom.Series
