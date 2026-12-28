import Hilbert16.AnalyticOperations.SourceDomains.Lists
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.LabelBandDomains
import Hilbert16.CleanRoom.NewInputs
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Ordinary domain lists for the base and every operand -/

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

include base

theorem inputPlan_label_domain (x : Bool × PacketLabel M)
    (has : x ∈ (H.inputPlan ok adm laws R').working.labels)
    (fresh : x ∉ (H.inputPlan ok adm laws R).working.labels)
    (member : V ∈ ItemDomainLists.baseLabel Q .empty x) :
    PacketRequest.NewItemDomain (H.analyticSource ok adm laws) R R' V := by
  obtain ⟨y,hy,miss,pay⟩ := H.inputPlan_new_label ok adm laws x has fresh
  exact .inr (.inl ⟨y,hy,miss,List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨x,pay,List.mem_flatMap.mpr ⟨Q,base,member⟩⟩)⟩)

theorem inputPlan_use_domain (u : PacketDomainUse M)
    (has : u ∈ (H.inputPlan ok adm laws R').working.domainUses)
    (fresh : u ∉ (H.inputPlan ok adm laws R).working.domainUses)
    (member : V ∈ ItemDomainLists.baseUse Q .empty u) :
    PacketRequest.NewItemDomain (H.analyticSource ok adm laws) R R' V := by
  obtain ⟨v,hv,miss,pay⟩ := H.inputPlan_new_use ok adm laws u has fresh
  exact .inr (.inr ⟨v,hv,miss,List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨u,pay,List.mem_flatMap.mpr ⟨Q,base,member⟩⟩)⟩)

theorem inputPlan_transition_domain (t : TransitionRequest M)
    (has : t ∈ R'.transitions) (fresh : t ∉ R.transitions)
    (member : V ∈ ItemDomainLists.baseTransition Q .empty t) :
    PacketRequest.NewItemDomain (H.analyticSource ok adm laws) R R' V :=
  .inl ⟨t,has,fresh,List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨Q,base,member⟩))⟩

/-- All input domains are listed by the output item that
actually introduces them. Source: `03-separation.tex:91–112`,
`04-calculus.tex:95–127,245–285,623–652`. -/
theorem inputPlan_item_domain
    (new : PacketRequest.NewItemDomain Q (H.inputPlan ok adm laws R).working
      (H.inputPlan ok adm laws R').working V) :
    PacketRequest.NewItemDomain (H.analyticSource ok adm laws) R R' V := by
  rcases new with ⟨t,ht,miss,used⟩ | ⟨x,hx,miss,used⟩ | ⟨u,hu,miss,used⟩
  · exact H.inputPlan_transition_domain ok adm laws base t ht miss
      (List.mem_append_left _ (List.mem_append_right _ used))
  · exact H.inputPlan_label_domain ok adm laws base x hx miss
      (List.mem_append_left _ (List.mem_append_right _ used))
  · exact H.inputPlan_use_domain ok adm laws base u hu miss
      (List.mem_append_left _ (List.mem_append_right _ used))

#print axioms inputPlan_item_domain

end Hilbert16.CleanRoom.RawStack
