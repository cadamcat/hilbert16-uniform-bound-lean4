import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnData
import Hilbert16.CleanRoom.Calculus.PreparedMemberReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedPreparedColumnReply
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Retest.PrefixSupport
/-! # Reading one prepared member at equal names for the marks

The estimates use the same old trials and cleaned transitions after
an equality identifies their path marks.
Source: `04-calculus.tex:90–109,494–537,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open SheetService (memberClean memberAtlas)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {law : ListAnswers (V.restrict frameCut) old g} {a : law.Answer}
  {Gx : SheetGraph Xw L weight} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {d : ℕ} {ρ : ℝ} {e : Fin v} {clean : Bool} {equation : Fin q → Fin v}
  {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
  {Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1)}

section EqualMarks

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift}
  (trial : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1))
  (same : mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
  (read : PreparedMemberReads (trial.withEqualMarks same) clean e equation need)

include read in
/-- The old ordinary reply reads the identical marked test. -/
theorem PreparedMemberReads.ordinaryAtMarks : law.RepliesOnTrials a trial.serving.actual := by
  subst mark
  exact read.ordinary

include read in
/-- The cleaned finite steps keep their exact marks after a change of
the name of those marks. -/
theorem PreparedMemberReads.trimmedAtMarks
    (symbols : Fin m → Fin q → Bool → List (TransitionRequest m)) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar trial.serving.actual H ∧
      ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
        TrimmedAt (memberClean clean s) j src (prefixOf j.castSucc ν) →
        (∃ h ∈ (packetAtlas (contextSymbols S) (memberAtlas (rootCore (old e).core) s) src).tree.children
          sign j (prefixOf j.castSucc ν), h < 0) →
        OldStepAsked need e equation symbols s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
        ∃ next : trial.Index → Bool → Fin m → Tag,
          (∀ i (h : j.val + 1 < m), next i sign j = trial.old i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt trial.serving.actual trial.trials.point trial.trialOwner trial.old next
            (fun sign j => S.context.logarithm sign j j)
            (packetAtlas (contextSymbols S) (memberAtlas (rootCore (old e).core) s) src) true
            [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H K := by
  subst mark
  exact read.trimmed symbols

include read in
/-- The cleaned finite steps keep their exact marks after a change of
the name of those marks. -/
theorem PreparedMemberReads.trimmedOriginalAtMarks
    (symbols : Fin m → Fin q → Bool → List (TransitionRequest m)) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar trial.serving.actual H ∧
      ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
        TrimmedAt (memberClean clean s) j src (prefixOf j.castSucc ν) →
        (∃ h ∈ (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src).tree.children
          sign j (prefixOf j.castSucc ν), h < 0) →
        OldStepAsked need e equation symbols s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
        ∃ next : trial.Index → Bool → Fin m → Tag,
          (∀ i (h : j.val + 1 < m), next i sign j = trial.old i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt trial.serving.actual trial.trials.point trial.trialOwner trial.old next
            (fun sign j => S.context.logarithm sign j j)
            (packetAtlas (contextSymbols S) (memberAtlas (old e).core s) src) true
            [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H K := by
  subst mark
  refine trial.exists_trimmed_steps_of_cleaned (C := (old e).core) need e equation symbols d ?_ ?_
  · intro active
    exact (read.main active).of_zeroPrefixTransitions
  · intro i
    exact (read.equations i).of_zeroPrefixTransitions

include read in
/-- The paired column read uses the seed marks received by the actual
member and the roots of its selected primary sheet. -/
theorem PreparedMemberReads.quietWithinAtMarks
    {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
    (anchors : PacketRegimeWitness C₀)
    (on : law.On a Set.univ) (erased : ∀ φ sign j, Gx.graph.erase (mark φ sign j) = V.mark φ sign j)
    (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    {ctx : Fin v} (contextRoom : Hilbert16.OrdinaryPacketPackages.ProductRoom S.context)
    (context : (old ctx).core = contextRoom.core)
    {t : Finset (OldItem m q)} (request : MemberColumnDemands (S := S) old (law.working a) g e ctx equation clean t d)
    {Hs Hp : RateThreshold m} (commonSheet : CommonFar A Hs) (commonPrior : CommonFar A Hp)
    (marked : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      Hs.Ready (A.test i).path z.re → Nonempty (MarkedColumnSheet trial i sign j z))
    {c K p : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := Gx.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => mark (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p))
    (seedLift : ι → Bool → Fin m → Gx.graph.Lift) {δ width : ℝ} (δ0 : 0 < δ) :
    SolvedSafeReadWithin (G := Gx.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := mark) law (A := A) (a := a) Gx.wide.value seedLift δ width := by
  subst mark
  obtain ⟨columns⟩ := read.columns
  exact PreparedMemberColumnCase.replyWithin law columns anchors on erased equation atlas contextRoom context request commonSheet commonPrior
    marked K0 prior seedLift δ0

include read in
/-- The paired column read uses the seed marks received by the actual
member and the roots of its selected primary sheet. -/
theorem PreparedMemberReads.quietAtMarks
    {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
    (anchors : PacketRegimeWitness C₀)
    (on : law.On a Set.univ) (erased : ∀ φ sign j, Gx.graph.erase (mark φ sign j) = V.mark φ sign j)
    (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    {ctx : Fin v} (contextRoom : Hilbert16.OrdinaryPacketPackages.ProductRoom S.context)
    (context : (old ctx).core = contextRoom.core)
    {t : Finset (OldItem m q)} (request : MemberColumnDemands (S := S) old (law.working a) g e ctx equation clean t d)
    {Hs Hp : RateThreshold m} (commonSheet : CommonFar A Hs) (commonPrior : CommonFar A Hp)
    (marked : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      Hs.Ready (A.test i).path z.re → Nonempty (MarkedColumnSheet trial i sign j z))
    {c K p : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := Gx.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => mark (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p))
    (seedLift : ι → Bool → Fin m → Gx.graph.Lift) {δ : ℝ} (δ0 : 0 < δ) :
    SolvedSafeRead (G := Gx.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := mark) law (A := A) (a := a) Gx.wide.value seedLift δ :=
  PreparedMemberReads.quietWithinAtMarks trial same read anchors on erased atlas contextRoom context request
    commonSheet commonPrior marked K0 prior seedLift δ0

end EqualMarks

#print axioms PreparedMemberReads.trimmed
#print axioms PreparedMemberReads.ordinaryAtMarks
#print axioms PreparedMemberReads.trimmedAtMarks
#print axioms PreparedMemberReads.trimmedOriginalAtMarks
#print axioms PreparedMemberReads.quietWithinAtMarks
#print axioms PreparedMemberReads.quietAtMarks

end Hilbert16.CleanRoom.Series
