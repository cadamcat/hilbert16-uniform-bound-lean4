import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Tools.JointLawSampleCutoffSeeds
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # An evaluation which reads the atoms of another test at one point

Two tests with the same independent input at a point read the same local functions there, when the functions of the
bands in use have the same germs at the marks of both tests. The raw functions of the nonterminal labels, the backgrounds and the logarithms have the mark of
their band. The terminal raw functions are ordinary coefficients, which are read at any mark.
Source: `03-separation.tex:78–112`; `04-calculus.tex:90–158,223–241,695–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b W}

private def atMark {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (e : LiftedEvaluation g D input) (t : Tag)
    (free : ∀ r : g.Representative, ∃ r' : g.Representative, g.tag r' = t ∧ g.domain r' = g.domain r ∧
      g.value r' = g.value r) : LiftedEvaluation g D input where
  lift := t
  jet := e.jet
  locally_represented z here := by
    obtain ⟨V, r, opened, inside, _, read⟩ := e.locally_represented z here
    obtain ⟨r', tag, domain, value⟩ := free r
    refine ⟨V, r', opened, inside, tag, fun w hw => ?_⟩
    rw [domain, value]
    exact read w hw

private theorem leafFree {K : PacketAtlas Tag F n b} (free : TerminalMarksFree K) (sign : Bool) {α : PacketLabel m}
    (leaf : α.1 = Fin.last m) (t : Tag) (r : (K.raw sign α).Representative) :
    ∃ r' : (K.raw sign α).Representative, (K.raw sign α).tag r' = t ∧
      (K.raw sign α).domain r' = (K.raw sign α).domain r ∧ (K.raw sign α).value r' = (K.raw sign α).value r := by
  obtain ⟨j, ν⟩ := α
  subst leaf
  exact free sign ν r t

private theorem not_leaf (j : Fin m) (α : Space j.val) : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = Fin.last m :=
  (Fin.castSucc_lt_last j).ne

variable (main : TerminalMarksFree C.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))

/-- The same evaluation with other marks of its terminal raw functions.
Source: `03-separation.tex:106–109`; `04-calculus.tex:90–109,141–158`. -/
def evaluationAtTerminalMarks (E : PacketEvaluation C T) (t : Bool → Tag) : PacketEvaluation C T :=
  { E with
    raw := fun sign α =>
      if leaf : α.1 = Fin.last m then atMark (E.raw sign α) (t sign) (leafFree main sign leaf (t sign)) else E.raw sign α
    raw_lift := fun sign j α => by
      rw [dif_neg (not_leaf j α)]
      exact E.raw_lift sign j α
    backgroundRaw := fun l sign α =>
      if leaf : α.1 = Fin.last m then
        atMark (E.backgroundRaw l sign α) (t sign) (leafFree (backgrounds l) sign leaf (t sign))
      else E.backgroundRaw l sign α
    backgroundRaw_lift := fun l sign j α => by
      rw [dif_neg (not_leaf j α)]
      exact E.backgroundRaw_lift l sign j α
    background_zero_value := fun l sign j word z here => by
      rw [dif_neg (not_leaf j 0)]
      exact E.background_zero_value l sign j word z here
    terminalLift := t
    raw_terminal_lift := fun sign ν => by
      rw [dif_pos (show (PacketLabel.leaf m ν).1 = Fin.last m from rfl)]
      rfl
    backgroundRaw_terminal_lift := fun l sign ν => by
      rw [dif_pos (show (PacketLabel.leaf m ν).1 = Fin.last m from rfl)]
      rfl }

/-- The bands whose mark an atom reads. Source: `04-calculus.tex:90–109,141–158`. -/
def UsesBand (a : PacketAtom C) (sign : Bool) (j : Fin m) : Prop :=
  match a with
  | .raw s α | .backgroundRaw _ s α => s = sign ∧ α.1.val = j.val
  | .background s i _ | .logarithm s i _ => s = sign ∧ i = j
  | .cutoff _ => False

/-- The evaluation of the second test, with the cutoff marks and the terminal marks of the first one, on all local
representatives of its raw functions along its own input. Source: `04-calculus.tex:90–158,223–241,695–713`. -/
def evaluationAtSample (new : PacketEvaluation C U) (old : PacketEvaluation C T) : PacketEvaluation C U :=
  evaluationWithLocalRawDomains
    (evaluationAtTerminalMarks main backgrounds (evaluationWithMatchedCutoffs new old) old.terminalLift)

/-- The function which an atom reads in a band has the same germs at two marks when the functions of the scalar have.
Source: `04-calculus.tex:90–109,141–158,223–241`. -/
theorem SameGerms.atom {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)} (h : SameGerms C sign j t t' y)
    (a : PacketAtom C) (uses : UsesBand a sign j) : SameGermAt a.function t t' y := by
  cases a with
  | raw s α =>
    obtain ⟨rfl, same⟩ := uses
    exact h.raw α same
  | backgroundRaw l s α =>
    obtain ⟨rfl, same⟩ := uses
    exact h.backgroundRaw l α same
  | background s i l =>
    obtain ⟨rfl, rfl⟩ := uses
    exact h.background l
  | logarithm s i l =>
    obtain ⟨rfl, rfl⟩ := uses
    exact h.logarithm l
  | cutoff c => exact uses.elim

/-- Every atom has the same germs at its marks in both tests, once the functions of the bands in use have. The terminal
raw functions and the cutoffs have the marks of the first test.
Source: `03-separation.tex:106–109`; `04-calculus.tex:90–158,223–241`. -/
theorem evaluationAtSample_germ (new : PacketEvaluation C U) (old : PacketEvaluation C T) (a : PacketAtom C)
    {y : ComplexSpace (n + k)}
    (germs : ∀ sign j, UsesBand a sign j → SameGermAt a.function (old.lift sign j) (new.lift sign j) y) :
    SameGermAt a.function (a.evaluation old).lift (a.evaluation (evaluationAtSample main backgrounds new old)).lift y := by
  let E := evaluationAtSample main backgrounds new old
  cases a with
  | raw sign α =>
    obtain ⟨j, α⟩ := α
    induction j using Fin.lastCases with
    | last => exact .of_eq _ ((old.raw_terminal_lift sign α).trans (E.raw_terminal_lift sign α).symm) _
    | cast j =>
      have h := germs sign j ⟨rfl, rfl⟩
      rw [← old.raw_lift sign j α, ← show (E.raw sign ⟨j.castSucc, α⟩).lift = new.lift sign j from E.raw_lift sign j α] at h
      exact h
  | backgroundRaw l sign α =>
    obtain ⟨j, α⟩ := α
    induction j using Fin.lastCases with
    | last => exact .of_eq _ ((old.backgroundRaw_terminal_lift l sign α).trans (E.backgroundRaw_terminal_lift l sign α).symm) _
    | cast j =>
      have h := germs sign j ⟨rfl, rfl⟩
      rw [← old.backgroundRaw_lift l sign j α,
        ← show (E.backgroundRaw l sign ⟨j.castSucc, α⟩).lift = new.lift sign j from E.backgroundRaw_lift l sign j α] at h
      exact h
  | background sign j l =>
    have h := germs sign j ⟨rfl, rfl⟩
    rw [← old.background_lift sign j l, ← show (E.background sign j l).lift = new.lift sign j from E.background_lift sign j l] at h
    exact h
  | logarithm sign j l =>
    have h := germs sign j ⟨rfl, rfl⟩
    rw [← old.logarithm_lift sign j l, ← show (E.logarithm sign j l).lift = new.lift sign j from E.logarithm_lift sign j l] at h
    exact h
  | cutoff c => exact .refl _ _ _

private theorem germ_through {d : ℕ} {g : LiftedFunction Tag d} {t : Tag} {x y : ComplexSpace d} (at_x : x = y)
    (r : RepresentativeAt g t x) (r' : RepresentativeAt g t y) :
    g.value r.representative =ᶠ[𝓝 x] g.value r'.representative := by
  subst at_x
  exact r.same_germ r'

private theorem representative_moves {d : ℕ} {g : LiftedFunction Tag d} {t : Tag} {x y : ComplexSpace d}
    (at_x : x = y) (r : RepresentativeAt g t x) : Nonempty (RepresentativeAt g t y) := by
  subst at_x
  exact ⟨r⟩

/-- At a point with the same independent input every atom of the first test is read by the second one with the same
germ, once the functions of the bands in use have the same germs at the marks of both tests. Source: `03-separation.tex:78–112`; `04-calculus.tex:90–158,223–241,695–713`. -/
theorem evaluationAtSample_reads (new : PacketEvaluation C U) (old : PacketEvaluation C T) (a : PacketAtom C)
    {z : ℂ} (germs : ∀ sign j, UsesBand a sign j → SameGermAt a.function (old.lift sign j) (new.lift sign j) (T.input z))
    (input : T.input z = U.input z) (ordinary : z ∈ U.ordinary.domain) (path : z ∈ U.path.domain)
    (bands : ∀ sign j, z ∈ (T.geometry.room sign j).domain → z ∈ (U.geometry.room sign j).domain)
    (held : z ∈ a.domain old) :
    z ∈ a.domain (evaluationAtSample main backgrounds new old) ∧
      ∀ (r : RepresentativeAt a.function (a.evaluation old).lift (T.input z))
        (r' : RepresentativeAt a.function (a.evaluation (evaluationAtSample main backgrounds new old)).lift (U.input z)),
        a.function.value r.representative =ᶠ[𝓝 (T.input z)] a.function.value r'.representative := by
  have moves := evaluationAtSample_germ main backgrounds new old a germs
  refine ⟨?_, fun r r' => ?_⟩
  swap
  · obtain ⟨r₁, same⟩ := moves r
    exact same.trans (germ_through input r₁ r')
  have continuous : ContinuousAt U.input z := U.input_continuousOn.continuousAt
    ((U.ordinary.domain_open.inter U.path.domain_open).mem_nhds ⟨ordinary, path⟩)
  obtain ⟨q, _⟩ := (a.evaluation old).sample_representative held
  obtain ⟨q₁, _⟩ := moves q
  obtain ⟨q'⟩ := representative_moves input q₁
  cases a with
  | raw sign α => exact evaluationWithLocalRawDomains_raw _ sign α continuous q'
  | backgroundRaw l sign α => exact evaluationWithLocalRawDomains_backgroundRaw _ l sign α continuous q'
  | background sign j l => exact bands sign j held
  | logarithm sign j l => exact bands sign j held
  | cutoff c => exact (cutoffSeedsOnMatchedInput_covers new.flag old c held input ordinary path).1

/-- An atom of a band which occurs at a point lies in the room of that band.
Source: `04-calculus.tex:95–109,141–158`. -/
theorem band_of_occurrence {a : PacketAtom C} {E : PacketEvaluation C T} {z : ℂ} (held : z ∈ a.domain E)
    (occurs : a.OccursAt T z) {sign : Bool} {j : Fin m} (uses : UsesBand a sign j) :
    z ∈ (T.geometry.room sign j).domain := by
  have read {s : Bool} {level : Fin (m + 1)} (here : T.RawSampleOccurrence s level z) (at_band : s = sign)
      (same : level.val = j.val) : z ∈ (T.geometry.room sign j).domain := by
    subst at_band
    rcases here with terminal | ⟨i, ⟨own, inside⟩ | ⟨before, inside⟩⟩
    · exact absurd (same.symm.trans terminal) j.isLt.ne
    · rwa [show i = j from Fin.ext (own.trans same)] at inside
    · have next : i.val + 1 = j.val := before.trans same
      have moved := T.geometry.fringe_overlap s i (next ▸ j.isLt) inside
      rwa [show (⟨i.val + 1, next ▸ j.isLt⟩ : Fin m) = j from Fin.ext next] at moved
  cases a with
  | raw s α => exact read occurs uses.1 uses.2
  | backgroundRaw l s α => exact read occurs uses.1 uses.2
  | background s i l =>
    obtain ⟨rfl, rfl⟩ := uses
    exact held
  | logarithm s i l =>
    obtain ⟨rfl, rfl⟩ := uses
    exact held
  | cutoff c => exact uses.elim

#print axioms evaluationAtSample
#print axioms evaluationAtSample_germ
#print axioms evaluationAtSample_reads
#print axioms band_of_occurrence

end Hilbert16.CleanRoom.JointGrowth
