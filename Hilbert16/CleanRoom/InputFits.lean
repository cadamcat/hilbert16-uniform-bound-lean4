import Hilbert16.AnalyticOperations.SourceDomains.Lists
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputDomains
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # Terminal coefficients demanded by an enlarged analytic request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R R' : PacketRequest M N K c}

variable {Q : PacketCore Tag G N c}
  (base : Q ∈ analyticDomainBaseCores (H.analyticTuple ok adm laws))
  {V : Set (ComplexSpace N)}

private theorem label_domain (Q : PacketCore Tag G N c) (sign : Bool) (α : PacketLabel M)
    (last : α.1 = Fin.last M) :
    (Q.coefficient sign (α.terminalExponent last)).domain ∈
      PacketRequest.labelTerminalDomains Q (sign,α) := by
  simp only [PacketRequest.labelTerminalDomains,dite_eq_left last,List.mem_singleton]

include base in
theorem inputPlan_terminal_domain (sign : Bool) (α : PacketLabel M) (last : α.1 = Fin.last M)
    (new : PacketRequest.NewLabel Q (H.inputPlan ok adm laws R).working
      (H.inputPlan ok adm laws R').working sign α) :
    PacketRequest.NewItemDomain (H.analyticSource ok adm laws) R R'
      (Q.coefficient sign (α.terminalExponent last)).domain := by
  rcases new with ⟨hit,miss⟩ | ⟨u,hit,miss,rfl,rfl⟩ | ⟨t,hit,miss,a,window,child⟩
  · exact H.inputPlan_label_domain ok adm laws base _ hit miss
      (List.mem_append_left _ (List.mem_append_left _ (label_domain Q sign α last)))
  · exact H.inputPlan_use_domain ok adm laws base u hit miss
      (List.mem_append_left _ (List.mem_append_left _ (label_domain Q u.sign u.label last)))
  · refine H.inputPlan_transition_domain ok adm laws (R := R) (R' := R') base t hit miss ?_
    apply List.mem_append_left
    apply List.mem_append_left
    have finite := PacketRequest.transitionWindowDomains_finite Q t
    rw [PacketRequest.transitionWindowDomains,dite_eq_left finite,Finset.mem_toList,finite.mem_toFinset]
    exact ⟨sign,α,last,a,window,child,rfl⟩

/-- Fitting the newly introduced ordinary domains of the
analytic expression pays for the enlarged request on the
context as well as on every calculated input. The original
room is used without a further cut.
Source: `03-separation.tex:91–112,1146–1162`,
`04-calculus.tex:46–77,95–134,623–652`. -/
theorem inputPlan_fits (base : Q ∈ analyticDomainBaseCores (H.analyticTuple ok adm laws))
    (fit : OrdinaryRoomFits (H.analyticSource ok adm laws) R R') :
    OrdinaryRoomFits Q (H.inputPlan ok adm laws R).working
      (H.inputPlan ok adm laws R').working := by
  refine ⟨?_,fit.2.1,?_⟩
  · exact fun sign α last new => fit.2.2 _
      (H.inputPlan_terminal_domain ok adm laws base sign α last new)
  · exact fun _ new => fit.2.2 _ (H.inputPlan_item_domain ok adm laws base new)

theorem inputPlan_context (fit : OrdinaryRoomFits (H.analyticSource ok adm laws) R R') :
    OrdinaryRoomFits (H.analyticContext ok adm) (H.inputPlan ok adm laws R).working
      (H.inputPlan ok adm laws R').working :=
  H.inputPlan_fits ok adm laws List.mem_cons_self fit

theorem inputPlan_argument (i : Fin s)
    (fit : OrdinaryRoomFits (H.analyticSource ok adm laws) R R') :
    OrdinaryRoomFits (H.cutArgument ok adm i) (H.inputPlan ok adm laws R).working
      (H.inputPlan ok adm laws R').working :=
  H.inputPlan_fits ok adm laws
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)) fit

#print axioms inputPlan_terminal_domain
#print axioms inputPlan_fits
#print axioms inputPlan_context
#print axioms inputPlan_argument

end Hilbert16.CleanRoom.RawStack
