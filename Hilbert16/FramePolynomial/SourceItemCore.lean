import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.Retest.FormalArray
/-! # Finite item domains closed under initial source planning

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One fixed assignment lists the domains of generated main, background and
own-band uses before either request is chosen.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
def frameSourceItemDomains (C : PacketCore Tag F n b) : ItemDomainLists m n b :=
  Classical.choose (initialSourcePlan_twoCallDomains_exists C)

/-- Retain the entire core and append its fixed source-use domain lists.
The lists refer to the original core, so their definition is finite.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
def frameSourceItemCore (C : PacketCore Tag F n b) : PacketCore Tag F n b :=
  let X := frameSourceItemDomains C
  { C with
    labelDomains := fun x => C.labelDomains x ++ X.label x
    labelDomains_nhds := fun x U hU => (List.mem_append.mp hU).elim
      (C.labelDomains_nhds x U) (X.label_nhds x U)
    labelDomains_open := fun x U hU => (List.mem_append.mp hU).elim
      (C.labelDomains_open x U) (X.label_open x U)
    transitionDomains := fun t => C.transitionDomains t ++ X.transition t
    transitionDomains_nhds := fun t U hU => (List.mem_append.mp hU).elim
      (C.transitionDomains_nhds t U) (X.transition_nhds t U)
    transitionDomains_open := fun t U hU => (List.mem_append.mp hU).elim
      (C.transitionDomains_open t U) (X.transition_open t U)
    transitionDomains_budget := fun t B U hB hU => (List.mem_append.mp hU).elim
      (fun h => List.mem_append.mpr (Or.inl (C.transitionDomains_budget t B U hB h)))
      (fun h => List.mem_append.mpr (Or.inr (X.transition_budget t B U hB h)))
    useDomains := fun u => C.useDomains u ++ X.use u
    useDomains_nhds := fun u U hU => (List.mem_append.mp hU).elim
      (C.useDomains_nhds u U) (X.use_nhds u U)
    useDomains_open := fun u U hU => (List.mem_append.mp hU).elim
      (C.useDomains_open u U) (X.use_open u U) }

end Hilbert16.FramePolynomial
