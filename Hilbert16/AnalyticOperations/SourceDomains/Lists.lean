import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorTree
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalSources
import Hilbert16.AnalyticOperations.RawDomainUsePreparation
import Hilbert16.AnalyticOperations.RawSourcePreparation
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Ordinary dependencies of finite analytic raw sources -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- The original base and input packets read by a common source preparation. -/
def analyticDomainBaseCores (A : PacketTuple C s) : List (PacketCore Tag F n b) :=
  C :: (List.finRange s).map A.core

/-- The original label and its finite base and colored-factor sources. -/
def analyticDomainLabelSources (A : PacketTuple C s) (x : Bool × PacketLabel m) :
    List (Bool × PacketLabel m) :=
  x :: (analyticRawInputLabels A x.1 x.2).toList.map fun β => (x.1, β)

/-- Requested source uses retain their original sign, owner and region. -/
def analyticDomainUseSources (A : PacketTuple C s) (u : PacketDomainUse m) :
    List (PacketDomainUse m) :=
  u :: analyticRawSourceDomainUses A [u]

/-- Label dependencies on every original base and input packet. -/
def analyticDomainBaseLabel (A : PacketTuple C s) (x : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  (analyticDomainBaseCores A).flatMap fun Q =>
    ItemDomainLists.baseLabel Q ItemDomainLists.empty x

/-- Use dependencies on every original base and input packet. -/
def analyticDomainBaseUse (A : PacketTuple C s) (u : PacketDomainUse m) :
    List (Set (ComplexSpace n)) :=
  (analyticDomainBaseCores A).flatMap fun Q =>
    ItemDomainLists.baseUse Q ItemDomainLists.empty u

/-- Original transition windows and item dependencies are retained. -/
def analyticDomainBaseTransition (A : PacketTuple C s) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  (analyticDomainBaseCores A).flatMap fun Q =>
    ItemDomainLists.baseTransition Q ItemDomainLists.empty t

/-- A terminal analytic source uses its actual normalized coefficient
domain; a proper prefix adds no terminal ordinary restriction. -/
def analyticTerminalArgumentDomain (H : RegularPacketOperation A B)
    (x : Bool × PacketLabel m) : Set (ComplexSpace n) := by
  classical
  exact if h : x.2.1 = Fin.last m then
    (analyticTerminalCoefficient H x.1 (x.2.terminalExponent h)).domain else univ

/-- Background uses keep their original source. A main terminal use reads
the normalized coefficient of the analytic composition. -/
def analyticTerminalUseArgumentDomain (H : RegularPacketOperation A B)
    (u : PacketDomainUse m) : Set (ComplexSpace n) :=
  match u.backgroundNode with
  | some _ => univ
  | none => analyticTerminalArgumentDomain H (u.sign, u.label)

/-- Actual finite label dependencies, including the selected normalized
terminal domain. Source: `04-calculus.tex:46–77,95–127,623–652`. -/
def analyticSourceLabelDomains (H : RegularPacketOperation A B)
    (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  (analyticDomainLabelSources A x).flatMap (analyticDomainBaseLabel A) ++
    [analyticTerminalArgumentDomain H x]

/-- Actual finite use dependencies on the original retained region.
Source: `04-calculus.tex:46–77,95–127,623–652`. -/
def analyticSourceUseDomains (H : RegularPacketOperation A B)
    (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  (analyticDomainUseSources A u).flatMap (analyticDomainBaseUse A) ++
    [analyticTerminalUseArgumentDomain H u]

/-- The exact finite output child window, before any controlled test. -/
def analyticDomainFringeUses (H : RegularPacketOperation A B)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  (sourcePrefixTruncation (rawAnalyticPacketTree H) t.sign t.band t.prefixValues
    t.budget).terms.toList.map fun a =>
      { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
        backgroundNode := none, owner := t.band, region := .fringe }

/-- Raw source dependencies of a transition's parent and exact child
window, with the original base/input transition domains retained.
Source: `04-calculus.tex:46–77,101–158,623–652`. -/
def analyticSourceTransitionDomains (H : RegularPacketOperation A B)
    (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  analyticDomainBaseTransition A t ++
    analyticSourceLabelDomains H (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ++
      (analyticDomainFringeUses H t).flatMap (analyticSourceUseDomains H)

end Hilbert16.AnalyticOperations
