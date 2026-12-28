import Hilbert16.AnalyticOperations.SourceDomains.Lists
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticWindows
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputFits
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.LaterWindows
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # Ordinary domain inheritance through the analytic windows -/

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

theorem window_item {V : Set (ComplexSpace N)}
    (new : PacketRequest.NewItemDomain (H.analyticSource ok adm laws)
      (H.analyticWindows ok adm laws R).working (H.analyticWindows ok adm laws R').working V) :
    PacketRequest.NewItemDomain (H.analyticSource ok adm laws) R R' V := by
  rcases new with ⟨t,hit,miss,item⟩ | ⟨x,hit,miss,item⟩ | ⟨u,hit,miss,item⟩
  · exact .inl ⟨t,hit,miss,item⟩
  · rcases H.window_new_label ok adm laws x hit miss with ⟨h,n⟩ | ⟨t,h,n,rfl⟩
    · exact .inr (.inl ⟨x,h,n,item⟩)
    · exact .inl ⟨t,h,n,List.mem_append_left _ (List.mem_append_right _ item)⟩
  · rcases H.window_new_use ok adm laws u hit miss with ⟨h,n⟩ | ⟨t,h,n,paid⟩
    · exact .inr (.inr ⟨u,h,n,item⟩)
    · exact .inl ⟨t,h,n,List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,paid,item⟩)⟩

theorem window_terminal (sign : Bool) (α : PacketLabel M) (last : α.1 = Fin.last M)
    (new : PacketRequest.NewLabel (H.analyticSource ok adm laws)
      (H.analyticWindows ok adm laws R).working (H.analyticWindows ok adm laws R').working sign α) :
    PacketRequest.NewLabel (H.analyticSource ok adm laws) R R' sign α := by
  rcases new with ⟨hit,miss⟩ | ⟨u,hit,miss,rfl,rfl⟩ | ⟨t,hit,miss,l,lt,item⟩
  · rcases H.window_new_label ok adm laws _ hit miss with yes | ⟨t,_,_,eq⟩
    · exact .inl yes
    · have eq' : t.band.castSucc = α.1 := congrArg (fun x => x.2.1) eq
      exact False.elim (t.band.isLt.ne (congrArg Fin.val (eq'.trans last)))
  · rcases H.window_new_use ok adm laws _ hit miss with ⟨h,n⟩ | ⟨t,h,n,paid⟩
    · exact .inr (.inl ⟨u,h,n,rfl,rfl⟩)
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp paid
      have inside := ((sourcePrefixTruncation (H.analyticTree ok adm laws)
        t.sign t.band t.prefixValues t.budget).exact_terms l).mp (Finset.mem_toList.mp hl)
      exact .inr (.inr ⟨t,h,n,l,inside.2,.inl ⟨rfl,inside.1,rfl⟩⟩)
  · exact .inr (.inr ⟨t,hit,miss,l,lt,item⟩)

/-- The parent and every fringe child were already budgeted by
the transition in the output domain list. The corresponding
original rooms therefore suffice without shrinking again.
Source: `03-separation.tex:91–112,1146–1162`, `04-calculus.tex:95–109,280–313`. -/
theorem window_fits (fit : OrdinaryRoomFits (H.analyticSource ok adm laws) R R') :
    OrdinaryRoomFits (H.analyticSource ok adm laws)
      (H.analyticWindows ok adm laws R).working (H.analyticWindows ok adm laws R').working :=
  ⟨fun sign α last new => fit.1 sign α last (H.window_terminal ok adm laws sign α last new),
    fit.2.1,fun _ new => fit.2.2 _ (H.window_item ok adm laws new)⟩

theorem window_argument (i : Fin s) (fit : OrdinaryRoomFits (H.analyticSource ok adm laws) R R') :
    OrdinaryRoomFits (H.cutArgument ok adm i)
      (H.inputPlan ok adm laws (H.analyticWindows ok adm laws R).working).working
      (H.inputPlan ok adm laws (H.analyticWindows ok adm laws R').working).working :=
  H.inputPlan_argument ok adm laws i (H.window_fits ok adm laws fit)

#print axioms window_fits
#print axioms window_argument

end Hilbert16.CleanRoom.RawStack
