import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.GraphSampleGerms
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.InverseGraphContract
import Hilbert16.CleanRoom.Calculus.PulledBackRaws
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
/-!
# The transition series of old raws pulled back to the inverse graph

On the fixed comparison graph, every finite list of old raw expressions of the stage,
each formula evaluated on the old chart before the graph equation is imposed, is pulled
back to the regular branch. The new backgrounds, the solved coordinates and the pulled-back
raws are packet cores with the formal pulled-back trees, the old real values and the
ordinary coefficients on the limiting analytic branch. Their packet data have uniform
packet estimates on controlled families, with a common far threshold in the request's
rate and gap inequalities.

Each finite demand chooses its working request and the truncation of each transition
before the family. Its compact box fits the graph, every requested operand, and the
terminal coefficients that the calculation actually uses. At every paid forward target
of an admitted family, the new raw is the composition of the old coefficient tail,
read with the old determination, with the graph sheet at the label's depth. On each
prepared owning fringe, at the
same samples, the composed prefix minus the truncated sum of the composed children, with the
current extracted factors of the inner sheet, has every requested derivative bounded by the
transition's exponential precision.
Source: `04-calculus.tex:46–77,95–122,210–241,971–1105`; `05-elimination.tex:710–735`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open scoped Topology


section Composition

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system}

/-- The member's mark at a depth: the band mark, or the terminal mark at the last depth. -/
def depthMark {Lift : Type} (marks : Fin m → Lift) (terminal : Lift) (depth : Fin (m + 1)) :
    Lift :=
  Fin.lastCases (motive := fun _ => Lift) terminal marks depth

/-- The exact truncations of a request, chosen before its family. A finite cutoff can be
chosen at any depth beyond the requested error budget.
Source: `03-separation.tex:132–147`; `04-calculus.tex:1018–1048,1049–1072`. -/
def RequestTruncations {Lift : Type} (Z : PacketCore Lift F n b) (W : PacketRequest m n k b) :
    Type :=
  ∀ t ∈ W.transitions, PrefixTruncation Z.tree t.sign t.band t.prefixValues t.budget

/-- The ordinary argument domains of one main raw, including its analytic coefficient
when this is a terminal label. Source: `04-calculus.tex:46–50,1068–1075`. -/
def MainRawArgument {Lift : Type} (C : PacketCore Lift F n b) (x : Bool × PacketLabel m)
    (z : ComplexSpace n) : Prop :=
  (∀ U ∈ C.labelDomains x, z ∈ U) ∧
    ∀ h : x.2.1 = Fin.last m, z ∈ (C.coefficient x.1 (x.2.terminalExponent h)).domain

/-- The argument domains of one use, including its analytic coefficient when terminal.
Source: `04-calculus.tex:46–50,95–109,1068–1075`. -/
def RawUseArgument {Lift : Type} (C : PacketCore Lift F n b) (use : PacketDomainUse m)
    (z : ComplexSpace n) : Prop :=
  (∀ U ∈ C.useDomains use, z ∈ U) ∧
    ∀ h : use.label.1 = Fin.last m, z ∈
      (match use.backgroundNode with
      | none => (C.coefficient use.sign (use.label.terminalExponent h)).domain
      | some l => ((C.backgroundAtlas l).coefficient use.sign (use.label.terminalExponent h)).domain)

/-- The ordinary arguments of the exact calculation. A transition reads its prefix and
the children in its fixed cutoff. Source: `03-separation.tex:91–98,132–147`,
`04-calculus.tex:46–50,1018–1030,1068–1075`. -/
def RequestArguments {Lift : Type} (C : PacketCore Lift F n b) (W : PacketRequest m n k b)
    (cut : RequestTruncations C W) : Set (ComplexSpace n) :=
  {z | (∀ U ∈ W.ordinaryDomainRequirements, z ∈ U) ∧
    (∀ x ∈ W.labels, MainRawArgument C x z) ∧
    (∀ use ∈ W.domainUses, Refinement.owned use → RawUseArgument C use z) ∧
    ∀ t ht, MainRawArgument C (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) z ∧
      ∀ a ∈ (cut t ht).terms,
        MainRawArgument C (t.sign, PacketLabel.child t.band t.prefixValues a) z}

/-- The compact ordinary box fits the exact finite calculation.
Source: `03-separation.tex:91–98,132–147`, `04-calculus.tex:46–50,1018–1030,1068–1075`. -/
def RoomFits {Lift : Type} (C : PacketCore Lift F n b) (W : PacketRequest m n k b)
    (cut : RequestTruncations C W) : Prop :=
  closure W.ordinary.larger ⊆ RequestArguments C W cut

/-- The compact ordinary box of a request lies in the real domain of an old operand along the
limiting analytic branch: each real point of the box, with its limiting root, is an ordinary
point of the operand's real chart. Source: `04-calculus.tex:46–50,675–687,1068–1087`. -/
def OperandBoxFits {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (W : PacketRequest m n k b) {Lift : Type}
    (O : PacketCore Lift F (n + q) (Fin.append b u)) : Prop :=
  ∀ x : Space n, (fun l => (x l : ℂ)) ∈ closure W.ordinary.larger →
    graph.ordinary.realInput x ∈ O.ordinaryDomain

/-- The old raw at a label: the root raw of the old coefficient tail that the finite raw
Taylor rule assigns to the label's prefix. Source: `04-calculus.tex:1012–1048,1068–1105`. -/
def pulledOldRaw {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    (library : OldImplicitTailLibrary system tails basis)
    (first : {j : library.Index // library.start j = 0}) (sign : Bool) (label : PacketLabel m) :
    LiftedFunction Tag ((n + q) + k) :=
  let tail := (implicitTailAtPrefix library first label.1.val
    (Nat.le_of_lt_succ label.1.isLt) label.2).val
  (library.atlas tail).raw sign ⟨library.start tail, 0⟩

/-- An explicit main raw is paid on its own usable band. A domain use pays for the same
raw on the declared usable region of its owner, including a terminal read with an earlier
owner. Source: `03-separation.tex:114–147`; `04-calculus.tex:95–109,1068–1076`. -/
def MainRawTarget {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (label : PacketLabel m) (z : ℂ) : Prop :=
  ((sign, label) ∈ W.labels ∧ ∃ j : Fin m, label.1 = j.castSucc ∧ z ∈ usablePacketBand T sign j) ∨
    ∃ use ∈ W.domainUses, use.backgroundNode = none ∧ use.sign = sign ∧ use.label = label ∧
      Refinement.owned use ∧ z ∈ Refinement.region T use ∧ z ∈ usablePacketBand T sign use.owner

/-- Each paid forward raw is represented on the graph sheet at its own depth. Its germ is
the old coefficient tail at that prefix, composed with the graph, read by an old sheet with the
primitive determination of the mark (the erased mark itself in the first band).
Source: `04-calculus.tex:95–109,816–817,839–846,971–1004,1068–1087`. -/
def CompositionServed {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (far : RateThreshold m)
    (marks : ι → Bool → Fin m → graph.Lift) (terminal : ι → Bool → graph.Lift)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    (library : OldImplicitTailLibrary system tails basis)
    (first : {j : library.Index // library.start j = 0}) (Z : PacketCore graph.Lift F n b) :
    Prop :=
  ∀ i sign (label : PacketLabel m) z,
    MainRawTarget (A.test i) sign label z → 0 ≤ signedHeight sign z → ChartTarget system.context.freeDomain A far i z →
    let mark := depthMark (marks i sign) (terminal i sign) label.1
    ∃ (rep : VectorRepresentativeAt (graph.atDepth sign label.1) mark ((A.test i).input z))
      (new : RepresentativeAt (Z.raw sign label) mark ((A.test i).input z)) (old : Tag),
      system.context.primitiveLift old = graph.primitiveLift mark ∧
        (label.1 = system.context.firstBand.castSucc → old = graph.erase mark) ∧
        RawGermOnGraph (fun _ => old) (pulledOldRaw library first sign label) (Z.raw sign label) rep new

/-- At one sample the transition compares the composed prefix with the composed children
on the next sheet. Every derivative of the error uses the same inner-root exponential
symbol. The old raws and the old logarithm are read by old sheets with the primitive
determinations of the marks (the erased marks themselves in the first band).
Source: `04-calculus.tex:101–109,816–817,839–846,1006–1009,1033–1076`. -/
def TransitionAt {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι)
    (marks : ι → Bool → Fin m → graph.Lift) (terminal : ι → Bool → graph.Lift)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    (library : OldImplicitTailLibrary system tails basis)
    (first : {j : library.Index // library.start j = 0}) (Z : PacketCore graph.Lift F n b)
    (t : TransitionRequest m) (cut : PrefixTruncation Z.tree t.sign t.band t.prefixValues t.budget)
    (C : ℝ) (i : ι) (z : ℂ) : Prop :=
    let prefixLabel : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
    let nextMark := depthMark (marks i t.sign) (terminal i t.sign) t.band.succ
    ∃ (sheet : VectorRepresentativeAt (graph.atDepth t.sign t.band.castSucc)
        (marks i t.sign t.band) ((A.test i).input z))
      (next : VectorRepresentativeAt (graph.atDepth t.sign t.band.succ) nextMark
        ((A.test i).input z))
      (inner : RepresentativeAt (Z.raw t.sign prefixLabel) (marks i t.sign t.band)
        ((A.test i).input z))
      (child : ∀ a : cut.terms, RepresentativeAt
        (Z.raw t.sign (PacketLabel.child t.band t.prefixValues a)) nextMark ((A.test i).input z))
      (old nextOld : Tag)
      (logarithm : RepresentativeAt (system.context.logarithm t.sign t.band t.band)
        old (ordinaryGraphInput ((A.test i).input z) sheet.value)),
      system.context.primitiveLift old = graph.primitiveLift (marks i t.sign t.band) ∧
      (t.band = system.context.firstBand → old = graph.erase (marks i t.sign t.band)) ∧
      system.context.primitiveLift nextOld = graph.primitiveLift nextMark ∧
      (t.band.succ = system.context.firstBand.castSucc → nextOld = graph.erase nextMark) ∧
      RawGermOnGraph (fun _ => old) (pulledOldRaw library first t.sign prefixLabel)
        (Z.raw t.sign prefixLabel) sheet inner ∧
      (∀ a : cut.terms, RawGermOnGraph (fun _ => nextOld)
        (pulledOldRaw library first t.sign (PacketLabel.child t.band t.prefixValues a))
        (Z.raw t.sign (PacketLabel.child t.band t.prefixValues a)) next (child a)) ∧
      ∀ word ∈ W.derivatives,
        ‖complexIndependentJet word (fun y =>
            (Z.raw t.sign prefixLabel).value inner.representative y -
              ∑ a : cut.terms,
                Complex.exp (-(a.1 : ℂ) * Complex.exp
                  ((system.context.logarithm t.sign t.band t.band).value logarithm.representative
                    (ordinaryGraphInput y
                      ((graph.atDepth t.sign t.band.castSucc).value sheet.representative y)))) *
                (Z.raw t.sign (PacketLabel.child t.band t.prefixValues a)).value
                  (child a).representative y)
            ((A.test i).input z)‖ ≤
          C * Real.exp (-t.budget * (Complex.exp logarithm.value).re)

/-- The same serving supplies its actual transition on every ready point of the prepared
owning fringe of each finite truncation. Source: `04-calculus.tex:46–77,1006–1076`. -/
def TransitionServed {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (far : RateThreshold m)
    (marks : ι → Bool → Fin m → graph.Lift) (terminal : ι → Bool → graph.Lift)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    (library : OldImplicitTailLibrary system tails basis)
    (first : {j : library.Index // library.start j = 0}) (Z : PacketCore graph.Lift F n b)
    (cut : RequestTruncations Z W) (C : ℝ) : Prop :=
  ∀ t (ht : t ∈ W.transitions) i z, z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
    ChartTarget system.context.freeDomain A far i z → TransitionAt graph A marks terminal library first Z t (cut t ht) C i z

/-- The quantitative evaluation reads the retained mark for every paid raw, along with the
prefix and included children at each ready transition point.
Source: `04-calculus.tex:46–77,1006–1105`. -/
structure PulledBackSamples {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (far : RateThreshold m)
    (marks : ι → Bool → Fin m → graph.Lift) (terminal : ι → Bool → graph.Lift)
    (Z : PacketCore graph.Lift F n b) (cut : RequestTruncations Z W)
    extends PacketSampleBounds Z A far system.context.freeDomain marks terminal where
  paid_domain : ∀ i sign label z, MainRawTarget (A.test i) sign label z →
    0 ≤ signedHeight sign z → ChartTarget system.context.freeDomain A far i z → z ∈ (evaluation i).domain sign label
  transition_domain : ∀ t ht i z, z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
    ChartTarget system.context.freeDomain A far i z →
      z ∈ (evaluation i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
      ∀ a ∈ (cut t ht).terms,
        z ∈ (evaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a)

end Composition

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}
  {Tag : Type} {m n k q d size : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}

/-- Each basis entry is the exact old operand chosen by the formula list, with its own
primitive determinations. Source: `04-calculus.tex:95–109,1068–1105`. -/
def OperandBasisMatches (old : SelectedOldOperands H size)
    (basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg))
    (entry : Fin size → basis.Index) : Prop :=
  (∀ i, HEq (basis.atlas (entry i)) (old.field i).core.toPacketAtlas.asLaterTail) ∧
  (∀ i, basis.PrimitiveLift (entry i) = (old.field i).core.PrimitiveLift) ∧
  ∀ i lift, HEq (basis.primitiveLift (entry i) lift) ((old.field i).core.primitiveLift lift)

/-- One finite list of old raw expressions on the fixed graph: the tail library, the
packet cores of the new backgrounds, solved coordinates and pulled-back raws with uniform
packet data, the formal pulled-back trees, and, for every later request whose box fits the
list, truncations of its transitions fixed with the request. For each admitted reference
family the supplier serves its own evaluation family: the comparison serving, raw
compositions, transitions and estimates use the actual evaluation rooms chosen jointly
with the graph's frame and coordinate reads.
Source: `04-calculus.tex:46–50,971–1105`; `05-elimination.tex:710–735`. -/
def PulledBackListWith {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    (broadOrder identify : ℕ) (marking : ComparisonMarking F b graph.Lift) (old : SelectedOldOperands H size)
    {tails : AmbientCoefficientTails (Stage.system Y indices H.ready reg)}
    {basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg)}
    (entry : Fin size → basis.Index) (starts : ∀ i, basis.start (entry i) = 0)
    (library : OldImplicitTailLibrary (Stage.system Y indices H.ready reg) tails basis)
    {atlas : ImplicitTailAtlases library graph} (packet : ImplicitGraphPacketAtlases atlas)
    (Z : Fin size → PacketCore graph.Lift F n b) : Prop :=
    OperandBasisMatches old basis entry ∧
    UniformDatumLaw packet.context ∧ (∀ j, UniformDatumLaw (packet.coordinate j)) ∧
    (∀ i, UniformDatumLaw (Z i) ∧ Stage.graphSlot packet (old.field i) (Z i) ∧
      (Z i).tree = (atlas.atlas (library.basisIndex (entry i))).tree) ∧
    ∀ (demand : PacketRequest m n k b) (accuracy r : ℕ), OrdinaryRequirementsAtGerm demand →
      ∃ (W : PacketRequest m n k b) (N : ℕ) (cut : ∀ i, RequestTruncations (Z i) W),
        ComparisonRequestPrepared graph identify demand W accuracy N r ∧
        (∀ i, RoomFits (Z i) W (cut i) ∧ OperandBoxFits graph W (old.field i).core) ∧
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι), AdmittedFamily branch A →
          let marks i := marking.band (A.test i)
          let terminal i := marking.terminal (A.test i)
          ∃ (far : RateThreshold m) (broadRadius C c : ℝ) (small : ℝ → VanishingModulus)
            (samples : GraphPacketSamples graph packet A far marks terminal),
            CommonFar A far ∧ 0 < broadRadius ∧ 0 < C ∧ 0 < c ∧
            ComparisonFamilyServed graph broadOrder N r samples.family.actual far marks terminal
              broadRadius C c small ∧
              ∀ i,
                let first : {j : library.Index // library.start j = 0} :=
                  ⟨library.basisIndex (entry i), (library.basis_start _).trans (starts i)⟩
                Nonempty (PulledBackSamples graph samples.family.actual far marks terminal (Z i) (cut i)) ∧
                CompositionServed graph samples.family.actual far marks terminal library first (Z i) ∧
                TransitionServed graph samples.family.actual far marks terminal library first (Z i) (cut i) C

/-- One finite list of old raw expressions on the fixed graph, with its tail library,
atlases and pulled-back cores (`PulledBackListWith`).
Source: `04-calculus.tex:46–50,971–1105`; `05-elimination.tex:710–735`. -/
def PulledBackList {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    (broadOrder identify : ℕ) (marking : ComparisonMarking F b graph.Lift) (old : SelectedOldOperands H size) : Prop :=
  ∃ (tails : AmbientCoefficientTails (Stage.system Y indices H.ready reg))
    (basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg))
    (entry : Fin size → basis.Index) (starts : ∀ i, basis.start (entry i) = 0)
    (library : OldImplicitTailLibrary (Stage.system Y indices H.ready reg) tails basis)
    (atlas : ImplicitTailAtlases library graph) (packet : ImplicitGraphPacketAtlases atlas)
    (Z : Fin size → PacketCore graph.Lift F n b),
    PulledBackListWith graph broadOrder identify marking old entry starts library packet Z

/-- The given graph carries a common continuation and comparison orders for all finite lists
of old raw expressions. Source: `04-calculus.tex:210–241,825–1105`. -/
def PulledBackRawsOn {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch) : Prop :=
  ∃ (previous broadOrder identify : ℕ) (marking : ComparisonMarking F b graph.Lift),
    ComparisonGraphMarked graph previous broadOrder identify marking ∧
    ∀ (size : ℕ) (old : SelectedOldOperands H size),
      PulledBackList graph broadOrder identify marking old

/-- Choose one inverse graph before any finite list of old raw expressions. Each list
is pulled back on that graph, with request-specific working rooms.
Source: `04-calculus.tex:210–241,825–1105`, `05-elimination.tex:710–735`. -/
def PulledBackRawsOnGraph (H : StageHistory origin Y B)
    (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices) : Prop :=
  ∃ (room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg))
    (branch : RealOrdinaryBranch room.problem)
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch),
    PulledBackRawsOn (H := H) graph

/-- The pulled-back raws contain the inverse graph contract.
Source: `04-calculus.tex:210–241,825–1004`. -/
theorem PulledBackRawsOnGraph.inverseGraph {H : StageHistory origin Y B}
    {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}
    (h : PulledBackRawsOnGraph H indices reg) : InverseGraphOnComparisonTubes H indices reg := by
  obtain ⟨room, branch, graph, previous, broadOrder, identify, marking, comparison, lists⟩ := h
  obtain ⟨tails, basis, _, _, library, atlas, packet, _, _, context, coordinates, _, requests⟩ :=
    lists 0 ⟨Fin.elim0, fun i => i.elim0⟩
  refine ⟨room, branch, graph, previous, broadOrder, identify, marking, comparison,
    tails, basis, library, atlas, packet, context, coordinates, ?_⟩
  intro demand accuracy r domains
  obtain ⟨W, N, _, prepared, _, serve⟩ := requests demand accuracy r domains
  refine ⟨W, N, prepared, fun ι A admitted => ?_⟩
  obtain ⟨far, radius, C, c, small, frames, common, hr, hC, hc, sheets, _⟩ := serve ι A admitted
  exact ⟨far, radius, C, c, small, frames, common, hr, hC, hc, sheets⟩

#print axioms depthMark
#print axioms RoomFits
#print axioms OperandBoxFits
#print axioms pulledOldRaw
#print axioms CompositionServed
#print axioms RequestTruncations
#print axioms TransitionServed
#print axioms OperandBasisMatches
#print axioms PulledBackListWith
#print axioms PulledBackList
#print axioms PulledBackRawsOn
#print axioms PulledBackRawsOnGraph
#print axioms PulledBackRawsOnGraph.inverseGraph

end Hilbert16.CleanRoom
