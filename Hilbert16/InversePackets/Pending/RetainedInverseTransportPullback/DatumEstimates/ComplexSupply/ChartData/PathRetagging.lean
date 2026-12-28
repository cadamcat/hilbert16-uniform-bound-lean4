import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FlagAtomBranch
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.OneRateLayers.Pending.FlagLogUnique
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Retained logarithm determinations under changes of path references -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- The ambient logarithm domain and every logarithm value are unchanged
when the free functions, their smallest node and their domain are retained.
Reference backgrounds, reference starts and dependent real logarithms may
change. Source: 02-flags.tex:338–364; 04-calculus.tex:93–100,223–241. -/
theorem flagBandLogarithms_retained (source target : FreePath F)
    (free : source.freeLog = target.freeLog)
    (smallest : source.smallestNode = target.smallestNode)
    (domain : source.domain = target.domain) (j : Fin m) :
    flagLogDomain (n := n) E (flagBandLift source j) =
        flagLogDomain E (flagBandLift target j) ∧
      flagLogarithms (n := n) E (flagBandLift source j) =
        flagLogarithms E (flagBandLift target j) := by
  have index : pathSmallestFree source = pathSmallestFree target :=
    F.freeNode.injective ((freeNode_pathSmallestFree source).trans
      (smallest.trans (freeNode_pathSmallestFree target).symm))
  constructor
  · simp only [flagLogDomain, flagBandLift]
    split_ifs <;> simp only [flagFreeLogDomain, pathSlowCoordinate, index, free, domain]
  · funext x
    simp only [flagLogarithms, flagBandLift]
    split_ifs <;> simp only [flagFreeLog, pathSlowCoordinate, index, free]

private def evaluationRetag {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (ev : LiftedEvaluation g D input)
    (target : Tag)
    (representations : ∀ r : g.Representative, g.tag r = ev.lift →
      ∃ s : g.Representative, g.tag s = target ∧
        (∀ z ∈ D, input z ∈ g.domain r → input z ∈ g.domain s) ∧
        g.value s = g.value r) : LiftedEvaluation g D input where
  lift := target
  jet := ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, openW, member, tag, represented⟩ := ev.locally_represented z hz
    obtain ⟨s, newTag, domain, value⟩ := representations r tag
    refine ⟨W, s, openW, member, newTag, ?_⟩
    intro w hw
    refine ⟨domain w hw.2 (represented w hw).1, ?_⟩
    rw [value]
    exact (represented w hw).2

/-- A full evaluation with new band tags and the same atom domains and jets.
Terminal and cutoff tags stay fixed. Source: 04-calculus.tex:93–122,223–241. -/
structure PathRetaggedEvaluation (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (target : FreePath F) where
  evaluation : PacketEvaluation Q.core t
  band_lifts : evaluation.lift = fun _ j => flagBandLift target j
  terminal_lifts : evaluation.terminalLift = base.terminalLift
  cutoff_lifts : ∀ c, (evaluation.cutoff c).lift = (base.cutoff c).lift
  atom_domains : ∀ atom : PacketAtom Q.core, atom.domain evaluation = atom.domain base
  atom_jets : ∀ atom : PacketAtom Q.core,
    (atom.evaluation evaluation).jet = (atom.evaluation base).jet

/-- An actual chart evaluation covers its own tagged logarithm
determination at every point of each band.
Source: 04-calculus.tex:90–122,141–173. -/
theorem chartFramePacket_logDomain_of_evaluation (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (ev : PacketEvaluation Q.core t) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (t.geometry.room sign j).domain) :
    t.input z ∈ flagLogDomain E (ev.lift sign j) := by
  have cover {g : LiftedFunction (FlagLift F) (n + k)}
      (hg : g = flagFrameLogarithm E Q.regular j)
      (eval : LiftedEvaluation g (t.geometry.room sign j).domain t.input) :
      t.input z ∈ flagLogDomain E eval.lift := by
    subst g
    obtain ⟨r, _⟩ := eval.sample_representative hz
    have tag : r.representative = eval.lift := r.same_lift
    have h : t.input z ∈ flagLogDomain E r.representative := r.contains
    exact tag ▸ h
  rw [← ev.logarithm_lift sign j j]
  exact cover (congrFun (congrFun (congrFun Q.logarithm_frame sign) j) j)
    (ev.logarithm sign j j)

/-- The full chart evaluation at a supplied flag uses the covered raw
domains and raw jets of the base evaluation. Copy the raw representatives
to the flag's tags on those domains. The flag supplies its own logarithms
and cutoffs.
Source: 03-separation.tex:106–112; 04-calculus.tex:93–122,141–173. -/
def chartFramePacket_evaluation_with_flag (Q : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (flag : PacketFlagEvaluation Q.core t)
    (terminal : Bool → FlagLift F) : PacketEvaluation Q.core t := by
  classical
  let tag (sign : Bool) (depth : Fin (m + 1)) : FlagLift F :=
    if h : depth.val < m then flag.lift sign ⟨depth.val, h⟩ else terminal sign
  have tagBand (sign : Bool) (j : Fin m) : tag sign j.castSucc = flag.lift sign j := by
    simp only [tag, Fin.val_castSucc, dite_eq_left j.isLt]
  have tagTerminal (sign : Bool) : tag sign (Fin.last m) = terminal sign := by
    simp [tag]
  let raw (sign : Bool) (α : PacketLabel m) :=
    evaluationRetag (base.raw sign α) (tag sign α.1) (by
      intro r _
      obtain ⟨s, htag, hdomain, hvalue⟩ := representations sign α (tag sign α.1) r
      exact ⟨s, htag, fun _ _ hz => hdomain.symm ▸ hz, hvalue⟩)
  let bgRaw (l : Fin m) (sign : Bool) (α : PacketLabel m) :=
    evaluationRetag (base.backgroundRaw l sign α) (tag sign α.1) (by
      intro r hr
      clear hr
      revert r
      rw [Q.backgroundAtlas_frame]
      intro r
      exact ⟨tag sign α.1, rfl, fun _ _ hz => hz, rfl⟩)
  exact {
    base with
    raw := raw
    lift := flag.lift
    root_lifts := flag.root_lifts
    raw_lift := fun sign j _ => tagBand sign j
    backgroundRaw := bgRaw
    backgroundRaw_lift := fun _ sign j _ => tagBand sign j
    terminalLift := terminal
    raw_terminal_lift := fun sign _ => tagTerminal sign
    backgroundRaw_terminal_lift := fun _ sign _ => tagTerminal sign
    background := flag.background
    logarithm := flag.logarithm
    background_lift := flag.background_lift
    logarithm_lift := flag.logarithm_lift
    background_identity := flag.background_identity
    logarithm_identity := flag.logarithm_identity
    background_zero_value := fun l sign j w z hz =>
      (base.background_zero_value l sign j w z hz).trans
        (ControlledResponse.bandBackground_jet_eq Q sign j l
          (base.background sign j l) (flag.background sign j l) hz w)
    cutoffDomain := flag.cutoffDomain
    cutoff := flag.cutoff
  }

private def chartFramePacket_retag_background (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (sign : Bool) (j l : Fin m) (tag : FlagLift F) :
    LiftedEvaluation (Q.core.background sign j l) (t.geometry.room sign j).domain t.input :=
  evaluationRetag (base.background sign j l) tag (by
    intro r hr
    clear hr
    revert r
    rw [Q.core.background_raw_identity, Q.backgroundAtlas_frame]
    intro r
    exact ⟨tag, rfl, fun _ _ hz => hz, rfl⟩)

private def chartFramePacket_retag_cutoff (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (c : Q.core.Cutoff) (tag : FlagLift F) :
    LiftedEvaluation (Q.core.cutoff c) (base.cutoffDomain c) t.input :=
  evaluationRetag (base.cutoff c) tag (by
    intro r _
    obtain ⟨s, htag, hdomain⟩ := Q.cutoff_tags c tag
    exact ⟨s, htag, fun _ _ hz => hdomain r hz, Q.cutoff_values c s r⟩)

/-- Retain chosen chart atom tags on an actual evaluation. The tagged
logarithms need coverage on the actual bands, where their independent jets
are those of the same free branch. Raw representatives and cutoffs keep
their evaluation domains and jets.
Source: 02-flags.tex:338–364; 04-calculus.tex:93–100,223–241. -/
theorem chartFramePacket_retag_covered_bands (Q : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (bands : Bool → Fin m → FlagLift F)
    (terminal : Bool → FlagLift F) (cutoffs : Q.core.Cutoff → FlagLift F)
    (root : bands true Q.core.firstBand = bands false Q.core.firstBand)
    (branches : ∀ sign j,
      (base.lift sign j).map FreePath.freeLog = (bands sign j).map FreePath.freeLog)
    (covered : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      t.input z ∈ flagLogDomain E (bands sign j)) :
    ∃ Ev : PacketEvaluation Q.core t, Ev.lift = bands ∧ Ev.terminalLift = terminal ∧
      (∀ c, (Ev.cutoff c).lift = cutoffs c) ∧
      (∀ atom : PacketAtom Q.core, atom.domain Ev = atom.domain base) ∧
      ∀ atom : PacketAtom Q.core, (atom.evaluation Ev).jet = (atom.evaluation base).jet := by
  classical
  let background (sign : Bool) (j l : Fin m) :=
    chartFramePacket_retag_background Q base sign j l (bands sign j)
  have logRep (sign : Bool) (j l : Fin m) :
      ∀ r : (Q.core.logarithm sign j l).Representative,
        (Q.core.logarithm sign j l).tag r = base.lift sign j →
        ∃ s, (Q.core.logarithm sign j l).tag s = bands sign j ∧
          (∀ z ∈ (t.geometry.room sign j).domain,
            t.input z ∈ (Q.core.logarithm sign j l).domain r →
            t.input z ∈ (Q.core.logarithm sign j l).domain s) ∧
          (Q.core.logarithm sign j l).value s = (Q.core.logarithm sign j l).value r := by
    rw [Q.logarithm_frame]
    intro r sourceTag
    change r = base.lift sign j at sourceTag
    subst r
    exact ⟨bands sign j, rfl, fun z hz _ => covered sign j z hz,
      congrArg (fun f => fun x => f x l)
        (flagLogarithms_of_sameFreeBranch E _ _ (branches sign j)).symm⟩
  let logarithm (sign : Bool) (j l : Fin m) :=
    evaluationRetag (base.logarithm sign j l) (bands sign j) (by
      intro r hr
      exact logRep sign j l r (hr.trans (base.logarithm_lift sign j l)))
  let cutoff (c : Q.core.Cutoff) := chartFramePacket_retag_cutoff Q base c (cutoffs c)
  let flag : PacketFlagEvaluation Q.core t := {
    lift := bands
    root_lifts := root
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := base.background_identity
    logarithm_identity := base.logarithm_identity
    cutoffDomain := base.cutoffDomain
    cutoff := cutoff
  }
  let ev := chartFramePacket_evaluation_with_flag Q representations base flag terminal
  refine ⟨ev, rfl, rfl, (fun _ => rfl), ?_, ?_⟩
  · intro atom
    cases atom <;> rfl
  · intro atom
    cases atom <;> rfl

private theorem flagLogDomain_of_freePart_eq {s : FlagLift F}
    {x y : ComplexSpace (n + k)}
    (free : (complexFreePart x : ComplexSpace k) = complexFreePart y)
    (hx : x ∈ flagLogDomain E s) (hy : complexOrdinaryPart y ∈ E.domain) :
    y ∈ flagLogDomain E s := by
  have coordinate (l : Fin k) : x (Fin.natAdd n l) = y (Fin.natAdd n l) :=
    congrFun free l
  have freeDomain : y ∈ flagFreeLogDomain s := by
    have old : x ∈ flagFreeLogDomain s := hx.1
    cases s with
    | none =>
      intro l
      exact coordinate l ▸ old l
    | some P =>
      have slow : pathSlowCoordinate P x = pathSlowCoordinate P y := by
        unfold pathSlowCoordinate
        rw [coordinate]
      change y (Fin.natAdd n (pathSmallestFree P)) ∈ Complex.slitPlane ∧
        Complex.log (y (Fin.natAdd n (pathSmallestFree P))) ∈ Complex.slitPlane ∧
        pathSlowCoordinate P y ∈ P.domain ∧
        ∀ l, y (Fin.natAdd n l) /
          Complex.exp (P.freeLog (pathSlowCoordinate P y) l) ∈ Complex.slitPlane
      simpa only [flagFreeLogDomain, Set.mem_setOf_eq, ← coordinate, ← slow] using old
  exact ⟨freeDomain, hy⟩

/-- On subrooms of an evaluated chart test, the same free functions and
ordinary chart coverage give actual representatives for the original band
tags. The terminal and cutoff tags can be retained on the same evaluation.
Source: 02-flags.tex:338–364; 04-calculus.tex:90–122,223–241. -/
theorem chartFramePacket_retag_from_old_rooms (Q : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {R S : PacketRequest m n k b} {old : PacketTest F n b R} {t : PacketTest F n b S}
    (original : PacketEvaluation Q.core old) (base : PacketEvaluation Q.core t)
    (free : old.path.freeLog = t.path.freeLog)
    (rooms : ∀ sign j, (t.geometry.room sign j).domain ⊆ (old.geometry.room sign j).domain)
    (range : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain)
    (branches : ∀ sign j,
      (base.lift sign j).map FreePath.freeLog = (original.lift sign j).map FreePath.freeLog) :
    ∃ Ev : PacketEvaluation Q.core t, Ev.lift = original.lift ∧
      Ev.terminalLift = original.terminalLift ∧
      (∀ c, (Ev.cutoff c).lift = (original.cutoff c).lift) ∧
      (∀ atom : PacketAtom Q.core, atom.domain Ev = atom.domain base) ∧
      ∀ atom : PacketAtom Q.core, (atom.evaluation Ev).jet = (atom.evaluation base).jet := by
  refine chartFramePacket_retag_covered_bands Q representations base
    original.lift original.terminalLift (fun c => (original.cutoff c).lift)
    original.root_lifts branches ?_
  intro sign j z hz
  have oldCoverage := chartFramePacket_logDomain_of_evaluation Q original sign j (rooms sign j hz)
  refine flagLogDomain_of_freePart_eq (x := old.input z) ?_ oldCoverage ?_
  · funext l
    simp only [complexFreePart, PacketTest.input, Fin.append_right, free]
  · change complexOrdinaryPart (chartInput t.path t.ordinary.value z) ∈ E.domain
    rw [complexOrdinaryPart_chartInput]
    exact range sign j z hz

private theorem flagFreeLog_of_freePart_eq (tag : FlagLift F)
    {x y : ComplexSpace (n + k)}
    (free : (complexFreePart x : ComplexSpace k) = complexFreePart y) :
    flagFreeLog tag x = flagFreeLog tag y := by
  have coordinate (l : Fin k) : x (Fin.natAdd n l) = y (Fin.natAdd n l) :=
    congrFun free l
  funext l
  cases tag <;> simp only [flagFreeLog, pathSlowCoordinate, coordinate]

private theorem chartFramePacket_logJet_zero (Q : ChartFramePacket A word E V)
    (sign : Bool) (j l : Fin m)
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)} {z : ℂ}
    (ev : LiftedEvaluation (Q.core.logarithm sign j l) D input) (member : z ∈ D)
    (covered : input z ∈ flagLogDomain E ev.lift) :
    ev.jet [] z = flagLogarithms E ev.lift (input z) l := by
  have atFrame {g : LiftedFunction (FlagLift F) (n + k)}
      (hg : g = flagFrameLogarithm E Q.regular l)
      (ev : LiftedEvaluation g D input) (covered : input z ∈ flagLogDomain E ev.lift) :
      ev.jet [] z = flagLogarithms E ev.lift (input z) l := by
    subst g
    exact Hilbert16.PacketCalculus.evaluation_jet_at_representative ev member
      ⟨ev.lift, covered, rfl⟩ []
  exact atFrame (congrFun (congrFun (congrFun Q.logarithm_frame sign) j) l) ev covered

/-- On subrooms of an evaluated chart, rebuild the independent flag jets at
the original tags. The old evaluations identify the free logarithm values
there, and the new ordinary function supplies the current backgrounds.
Raw and cutoff domains come from the covered evaluation of the new test.
Source: 02-flags.tex:338–364; 03-separation.tex:106–112; 04-calculus.tex:90–122,141–173. -/
theorem chartFramePacket_retag_nested_bands (Q : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {R S : PacketRequest m n k b} {old : PacketTest F n b R} {t : PacketTest F n b S}
    (original : PacketEvaluation Q.core old) (base : PacketEvaluation Q.core t)
    (free : old.path.freeLog = t.path.freeLog)
    (nested : ∀ sign j, (t.geometry.room sign j).domain ⊆ (old.geometry.room sign j).domain)
    (rooms : ChartTestRooms E t)
    (backgrounds : ChartFrameBackgroundEvaluation E Q.regular base) :
    ∃ Ev : PacketEvaluation Q.core t, Ev.lift = original.lift ∧
      Ev.terminalLift = original.terminalLift ∧
      (∀ c, (Ev.cutoff c).lift = (original.cutoff c).lift) ∧
      (∀ atom : PacketAtom Q.core, atom.domain Ev = atom.domain base) ∧
      ChartFrameBackgroundEvaluation E Q.regular Ev := by
  have freePart (z : ℂ) :
      (complexFreePart (old.input z) : ComplexSpace k) = complexFreePart (t.input z) := by
    funext l
    simp only [complexFreePart, PacketTest.input, Fin.append_right, free]
  have ordinaryPart (z : ℂ) : complexOrdinaryPart (t.input z) = t.ordinary.value z :=
    complexOrdinaryPart_chartInput t.path t.ordinary.value z
  have covered (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (t.geometry.room sign j).domain) :
      t.input z ∈ flagLogDomain E (original.lift sign j) :=
    flagLogDomain_of_freePart_eq (freePart z)
      (chartFramePacket_logDomain_of_evaluation Q original sign j (nested sign j hz))
      ((ordinaryPart z).symm ▸ (backgrounds.1 sign j hz).2)
  have freeAt (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (t.geometry.room sign j).domain) :
      flagFreeLog (original.lift sign j) (t.input z) = t.path.freeLog z := by
    have oldMember := nested sign j hz
    have oldCovered := chartFramePacket_logDomain_of_evaluation Q original sign j oldMember
    rw [← flagFreeLog_of_freePart_eq (original.lift sign j) (freePart z), ← free]
    funext l
    have oldLift := original.logarithm_lift sign j (F.freeNode l)
    have jet := chartFramePacket_logJet_zero Q sign j (F.freeNode l)
      (original.logarithm sign j (F.freeNode l)) oldMember (oldLift.symm ▸ oldCovered)
    rw [oldLift] at jet
    calc
      _ = flagLogarithms E (original.lift sign j) (old.input z) (F.freeNode l) :=
        (flagLogVector_free F _ _ l).symm
      _ = (original.logarithm sign j (F.freeNode l)).jet [] z := jet.symm
      _ = (old.geometry.determination sign j).logarithm (F.freeNode l) z :=
        original.logarithm_identity sign j (F.freeNode l) z oldMember
      _ = old.path.freeLog z l :=
        (old.geometry.determination sign j).free_identity z
          (old.geometry.domain_inside sign j oldMember) l
  let logarithm (sign : Bool) (j l : Fin m) :
      LiftedEvaluation (Q.core.logarithm sign j l) (t.geometry.room sign j).domain t.input :=
    Hilbert16.PacketCalculus.evaluationOfLocalCoverage _ _ _ (original.lift sign j) (by
      rw [Q.logarithm_frame]
      intro z _
      exact ⟨univ, original.lift sign j, isOpen_univ, mem_univ _, rfl,
        fun w hw => covered sign j w hw.2⟩)
  let flag : PacketFlagEvaluation Q.core t := {
    lift := original.lift
    root_lifts := original.root_lifts
    background := fun sign j l => chartFramePacket_retag_background Q base sign j l (original.lift sign j)
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := base.background_identity
    logarithm_identity := by
      intro sign j l z hz
      rw [chartFramePacket_logJet_zero Q sign j l (logarithm sign j l) hz (covered sign j z hz)]
      change flagLogarithms E (original.lift sign j) (t.input z) l =
        (t.geometry.determination sign j).logarithm l z
      unfold flagLogarithms
      rw [ordinaryPart, freeAt sign j z hz]
      let D := t.geometry.determination sign j
      have inside : z ∈ D.domain := t.geometry.domain_inside sign j hz
      have formula : (fun i => D.logarithm i z) =
          flagLogVector F (E.background (t.ordinary.value z)) (t.path.freeLog z) :=
        flagLogVector_unique F _ _ _ (D.free_identity z inside)
          (fun i hi => by rw [D.dependency_identity z inside i hi, rooms.1 sign j z hz i])
      exact (congrFun formula l).symm
    cutoffDomain := base.cutoffDomain
    cutoff := fun c => chartFramePacket_retag_cutoff Q base c ((original.cutoff c).lift)
  }
  let ev := chartFramePacket_evaluation_with_flag Q representations base flag original.terminalLift
  refine ⟨ev, rfl, rfl, fun _ => rfl, fun atom => ?_, ⟨backgrounds.1, ?_⟩⟩
  · cases atom <;> rfl
  · exact backgrounds.2

/-- Changing the reference path independently in each band preserves a flag
evaluation on its original test when the logarithm domains and functions
are retained. The independent jets and cutoff evaluations are preserved.
Source: 02-flags.tex:338–364; 04-calculus.tex:93–122,223–241. -/
def chartFramePacket_retag_flag_bands (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketFlagEvaluation Q.core t) (source target : Bool → Fin m → FreePath F)
    (canonical : ∀ sign j, base.lift sign j = flagBandLift (source sign j) j)
    (free : ∀ sign j, (source sign j).freeLog = (target sign j).freeLog)
    (smallest : ∀ sign j, (source sign j).smallestNode = (target sign j).smallestNode)
    (domain : ∀ sign j, (source sign j).domain = (target sign j).domain) :
    PacketFlagEvaluation Q.core t := by
  let tag (sign : Bool) (j : Fin m) := flagBandLift (target sign j) j
  let background (sign : Bool) (j l : Fin m) :=
    evaluationRetag (base.background sign j l) (tag sign j) (by
      intro r hr
      clear hr
      revert r
      rw [Q.core.background_raw_identity, Q.backgroundAtlas_frame]
      intro r
      exact ⟨tag sign j, rfl, fun _ _ hz => hz, rfl⟩)
  let logarithm (sign : Bool) (j l : Fin m) :=
    evaluationRetag (base.logarithm sign j l) (tag sign j) (by
      have sourceTag : (base.logarithm sign j l).lift = flagBandLift (source sign j) j :=
        (base.logarithm_lift sign j l).trans (canonical sign j)
      rw [sourceTag]
      rw [Q.logarithm_frame]
      intro r originalTag
      change r = flagBandLift (source sign j) j at originalTag
      subst r
      have retained := flagBandLogarithms_retained (E := E) (source sign j) (target sign j)
        (free sign j) (smallest sign j) (domain sign j) j
      refine ⟨tag sign j, rfl, ?_, congrArg (fun f => fun x => f x l) retained.2.symm⟩
      intro z _ hz
      change t.input z ∈ flagLogDomain E (flagBandLift (source sign j) j) at hz
      change t.input z ∈ flagLogDomain E (flagBandLift (target sign j) j)
      rw [← retained.1]
      exact hz)
  exact {
    base with
    lift := tag
    root_lifts := by simp only [tag, flagBandLift, Q.core.firstBand_zero, ite_true]
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := base.background_identity
    logarithm_identity := base.logarithm_identity }

theorem chartFramePacket_retag_flag_bands_lift (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketFlagEvaluation Q.core t) (source target : Bool → Fin m → FreePath F)
    (canonical : ∀ sign j, base.lift sign j = flagBandLift (source sign j) j)
    (free : ∀ sign j, (source sign j).freeLog = (target sign j).freeLog)
    (smallest : ∀ sign j, (source sign j).smallestNode = (target sign j).smallestNode)
    (domain : ∀ sign j, (source sign j).domain = (target sign j).domain) :
    (chartFramePacket_retag_flag_bands Q base source target canonical free smallest domain).lift =
      fun sign j => flagBandLift (target sign j) j :=
  rfl

/-- A full evaluation with new band tags and the same atom domains and jets.
Terminal and cutoff tags stay fixed. Source: 04-calculus.tex:93–122,223–241. -/
structure BandRetaggedEvaluation (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (target : Bool → Fin m → FreePath F) where
  evaluation : PacketEvaluation Q.core t
  band_lifts : evaluation.lift = fun sign j => flagBandLift (target sign j) j
  terminal_lifts : evaluation.terminalLift = base.terminalLift
  cutoff_lifts : ∀ c, (evaluation.cutoff c).lift = (base.cutoff c).lift
  atom_domains : ∀ atom : PacketAtom Q.core, atom.domain evaluation = atom.domain base
  atom_jets : ∀ atom : PacketAtom Q.core,
    (atom.evaluation evaluation).jet = (atom.evaluation base).jet

/-- Transport every atom using the path of its sign and band. Each pair of
paths shares its free functions and domain. The terminal and cutoff
determinations retain their original tags.
Source: 02-flags.tex:338–364; 04-calculus.tex:93–122,223–241. -/
theorem chartFramePacket_retag_bands (Q : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (source target : Bool → Fin m → FreePath F)
    (canonical : ∀ sign j, base.lift sign j = flagBandLift (source sign j) j)
    (free : ∀ sign j, (source sign j).freeLog = (target sign j).freeLog)
    (smallest : ∀ sign j, (source sign j).smallestNode = (target sign j).smallestNode)
    (domain : ∀ sign j, (source sign j).domain = (target sign j).domain) :
    Nonempty (BandRetaggedEvaluation Q base target) := by
  let flag := chartFramePacket_retag_flag_bands Q base.flag source target canonical free smallest domain
  let ev := chartFramePacket_evaluation_with_flag Q representations base flag base.terminalLift
  refine ⟨⟨ev, rfl, rfl, (fun _ => rfl), ?_, ?_⟩⟩
  · intro atom
    cases atom <;> rfl
  · intro atom
    cases atom <;> rfl

/-- Two paths with the same free functions, smallest node and domain
give interchangeable tags in the chart evaluation.
Source: 02-flags.tex:338–364; 04-calculus.tex:93–100,223–241. -/
theorem chartFramePacket_retag_path (Q : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (source target : FreePath F)
    (canonical : base.lift = fun _ j => flagBandLift source j)
    (free : source.freeLog = target.freeLog)
    (smallest : source.smallestNode = target.smallestNode)
    (domain : source.domain = target.domain) :
    Nonempty (PathRetaggedEvaluation Q base target) := by
  have branches (sign : Bool) (j : Fin m) :
      (base.lift sign j).map FreePath.freeLog = (flagBandLift target j).map FreePath.freeLog := by
    simp only [canonical, flagBandLift]
    split_ifs
    · rfl
    · exact congrArg some free
  have covered (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ (t.geometry.room sign j).domain) : t.input z ∈ flagLogDomain E (flagBandLift target j) := by
    have h := chartFramePacket_logDomain_of_evaluation Q base sign j hz
    rw [canonical, (flagBandLogarithms_retained source target free smallest domain j).1] at h
    exact h
  obtain ⟨ev, bands, terminal, cutoff, domains, jets⟩ :=
    chartFramePacket_retag_covered_bands Q representations base
      (fun _ j => flagBandLift target j) base.terminalLift (fun c => (base.cutoff c).lift)
      rfl branches covered
  exact ⟨⟨ev, bands, terminal, cutoff, domains, jets⟩⟩

#print axioms chartFramePacket_logDomain_of_evaluation
#print axioms chartFramePacket_evaluation_with_flag
#print axioms chartFramePacket_retag_covered_bands
#print axioms chartFramePacket_retag_from_old_rooms
#print axioms chartFramePacket_retag_nested_bands
#print axioms chartFramePacket_retag_path

end Hilbert16.InversePackets.DatumEstimates
