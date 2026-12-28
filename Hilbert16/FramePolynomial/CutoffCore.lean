import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.BackgroundItems
import Hilbert16.FramePolynomial.Pending.PolyBackgroundDomainsBudget
import Hilbert16.FramePolynomial.Pending.PolyBackgroundDomainsNeighborhood
import Hilbert16.FramePolynomial.Pending.PolyBackgroundDomainsOpen
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.PolynomialInitialSourceDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
/-! # Cutoff rules of a polynomial on a common frame

A polynomial retains the cutoff rules of its context and every input. Its differentiated
defects can therefore retain the mechanism of each term in the Leibniz rule. Its transition
domains also list the fixed background guards and the initial-source item domains used in preparation.
Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:46–77,291–312,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The finite item-domain lists of the initial source plan after the polynomial
source request, chosen for the fixed tuple and polynomial before either request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
def framePolyInitialSourceDomains (A : PacketTuple C s) (p : PacketPolynomial s) :
    ItemDomainLists m n b :=
  Classical.choose (Hilbert16.OrdinaryPacketPackages.polynomialInitialSource_domains_exists A p)

/-- The ordinary-terminal polynomial core with the cutoff rules of its context
and inputs, the background guards, and the initial-source item-domain lists.
Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:46–77,291–312,407–429. -/
def framePolyCore (A : PacketTuple C s) (p : PacketPolynomial s) : PacketCore Tag F n b :=
  let base : PacketCore Tag F n b :=
    { polyOrdinaryTerminalCore A p with
      Cutoff := C.Cutoff ⊕ (Σ e : Fin s, (A.core e).Cutoff)
      cutoff := Sum.elim C.cutoff (fun c => (A.core c.1).cutoff c.2)
      cutoff_real := Sum.rec (fun c => C.cutoff_real c)
        (fun c => (A.core c.1).cutoff_real c.2)
      transitionDomains := fun t => (polyOrdinaryTerminalCore A p).transitionDomains t ++
        framePolyBackgroundTransitionDomains A p t
      transitionDomains_nhds := fun t U hU => (List.mem_append.mp hU).elim
        ((polyOrdinaryTerminalCore A p).transitionDomains_nhds t U)
        (framePolyBackgroundTransitionDomains_nhds A p t U)
      transitionDomains_open := fun t U hU => (List.mem_append.mp hU).elim
        ((polyOrdinaryTerminalCore A p).transitionDomains_open t U)
        (framePolyBackgroundTransitionDomains_open A p t U)
      transitionDomains_budget := fun t B U hB hU => (List.mem_append.mp hU).elim
        (fun h => List.mem_append.mpr (Or.inl
          ((polyOrdinaryTerminalCore A p).transitionDomains_budget t B U hB h)))
        (fun h => List.mem_append.mpr (Or.inr
          (framePolyBackgroundTransitionDomains_budget A p t B U hB h))) }
  let X := framePolyInitialSourceDomains A p
  frameSourceItemCore { base with
    labelDomains := fun x => base.labelDomains x ++ X.label x
    labelDomains_nhds := fun x U hU => (List.mem_append.mp hU).elim
      (base.labelDomains_nhds x U) (X.label_nhds x U)
    labelDomains_open := fun x U hU => (List.mem_append.mp hU).elim
      (base.labelDomains_open x U) (X.label_open x U)
    transitionDomains := fun t => base.transitionDomains t ++ X.transition t
    transitionDomains_nhds := fun t U hU => (List.mem_append.mp hU).elim
      (base.transitionDomains_nhds t U) (X.transition_nhds t U)
    transitionDomains_open := fun t U hU => (List.mem_append.mp hU).elim
      (base.transitionDomains_open t U) (X.transition_open t U)
    transitionDomains_budget := fun t B U hB hU => (List.mem_append.mp hU).elim
      (fun h => List.mem_append.mpr (Or.inl (base.transitionDomains_budget t B U hB h)))
      (fun h => List.mem_append.mpr (Or.inr (X.transition_budget t B U hB h)))
    useDomains := fun u => base.useDomains u ++ X.use u
    useDomains_nhds := fun u U hU => (List.mem_append.mp hU).elim
      (base.useDomains_nhds u U) (X.use_nhds u U)
    useDomains_open := fun u U hU => (List.mem_append.mp hU).elim
      (base.useDomains_open u U) (X.use_open u U) }

/-- The polynomial control plan fixes its child uses from the core and the request.
Its fitted room depends only on the original ordinary room.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,95–127,245–313. -/
def framePolyControlPlan (A : PacketTuple C s) (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b) : PlannedPacketRequest (framePolyCore A p) R :=
  (Hilbert16.OrdinaryPacketPackages.fittedSourcePlan
    (framePolyCore A p) R 1 one_pos).toPlannedPacketRequest

/-- A polynomial evaluation retains each context or input cutoff evaluation under its own
injection into the cutoff rules of the polynomial core.
Source: 03-separation.tex:174–204; 04-calculus.tex:291–312,407–429. -/
def framePolyEvaluation (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (context : PacketEvaluation C T) (source : ∀ e, PacketEvaluation (A.core e) T) :
    PacketEvaluation (framePolyCore A p) T :=
  { E with
    cutoffDomain := Sum.elim context.cutoffDomain (fun c => (source c.1).cutoffDomain c.2)
    cutoff := Sum.rec (fun c => context.cutoff c) (fun c => (source c.1).cutoff c.2) }

end Hilbert16.FramePolynomial
