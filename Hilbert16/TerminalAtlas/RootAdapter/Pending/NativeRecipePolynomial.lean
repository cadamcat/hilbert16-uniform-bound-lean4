import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.ProjectedRetestChart
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptRecipeSquare
/-! # The recorded retests of a polynomial with native primitive replies

A finite polynomial uses the table from each native occurrence. For
each eligible saturation the native dispersals select
one chart, and the same polynomial is tested on its common list.
Source: `04-calculus.tex:95–127,223–241,245–313,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.RawPackets
open Joint JointGrowth

variable {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}

/-- The native replies of the carried occurrences produce recorded
retests for this polynomial on every eligible saturation. -/
theorem recordedEligible_nativePolynomial (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (w : Occurrences (FlagLift F) (.polynomial p fs)) (old : RealizesAt (.polynomial p fs) w P.core)
    (identity : FieldFlagIdentity P C) (frame : RootFrame C P.core)
    (index : ℕ → ℕ) (strict : StrictMono index) (points : ∀ q, A.point q = C.reference (index q))
    (joint : ListedJoint)
    (native : ∀ address : PrimitiveLeaves (.polynomial p fs),
      NativeRecipeReplay (primitiveLeaf (.polynomial p fs) P.core w address).occurrence) :
    Joint.RecordedEligible (P := P) (A := A) rfl ⟨.polynomial p fs, w⟩ := by
  intro Sat keep positive eligible
  obtain ⟨wide, _, _, N, _, _, _, _, _, _, positiveFree, _, oldBg, newBg, wideRefs, wideRates, _⟩ :=
    retest_wide_chart identity Sat keep eligible
  obtain ⟨D, refEq, scaleEq, bgEq, ordinaryInside, projects, sliced, _⟩ :=
    retest_projected_chart eligible wide positiveFree N wideRefs
  have refs (q : ℕ) : D.reference q = point Sat (q + N) :=
    (congrFun refEq q).trans (wideRefs q)
  have rates (q : ℕ) : D.flag.scale q = Sat.flag.sequence.scale (q + N) := by
    rw [D.reference_scale, scaleEq, refEq, ← wide.reference_scale]
    exact wideRates q
  have backgrounds (t) (i) : D.background t (Sat.oldNode i) = C.background (ordinary Sat t) i := by
    rw [bgEq, oldBg]
  have added : ∀ i, i ∉ range Sat.oldNode → i ∉ range Sat.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ Sat.flag.chart,
        (fun j => y (Fin.castAdd Sat.scaleCount j)) = t → Sat.flag.backgroundValue i y = D.background t i := by
    intro i hi hf t ht y hy equal
    rw [bgEq]
    exact newBg i hi hf t (ordinaryInside ht) y hy equal
  let sub := fun q => index (Sat.subsequence (q + N))
  have subStrict : StrictMono sub := strict.comp (Sat.strictMono.comp fun _ _ h => Nat.add_lt_add_right h N)
  have references (q : ℕ) : project Sat keep (D.reference q) = C.reference (sub q) := by
    rw [refs, (retest_chart_projection Sat keep eligible).2]
    exact points _
  have oldMaps := projects.mono_right identity.domain
  have scales := retest_projected_scales eligible D oldMaps backgrounds
  refine recordedTest_of_sweptRecipeReplays p fs w old identity frame positive eligible projects
    backgrounds added N refs rates sub subStrict references sliced joint ?_
  intro expression address leaf replay arguments
  exact native address eligible oldMaps scales sub subStrict references replay arguments sliced

#print axioms recordedEligible_nativePolynomial

end Hilbert16.CleanRoom.Refinement
