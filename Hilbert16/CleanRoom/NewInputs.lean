import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.InputSelection
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Dependencies introduced by a later analytic request -/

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

theorem inputPlan_label (x : Bool × PacketLabel M) :
    x ∈ (H.inputPlan ok adm laws R).working.labels ↔
      ∃ y ∈ R.labels, x ∈ completedLabelSources (H.analyticTuple ok adm laws) y := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with old | more
    · exact ⟨x,old,List.mem_cons_self⟩
    obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp more
    obtain ⟨β,member,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y,hy,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨β,Finset.mem_toList.mpr member,rfl⟩)⟩
  · rintro ⟨y,hy,input⟩
    rcases List.mem_cons.mp input with rfl | more
    · exact Finset.mem_union_left _ hy
    obtain ⟨β,member,rfl⟩ := List.mem_map.mp more
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨y,hy,Finset.mem_image.mpr ⟨β,Finset.mem_toList.mp member,rfl⟩⟩)

theorem inputPlan_use (u : PacketDomainUse M) :
    u ∈ (H.inputPlan ok adm laws R).working.domainUses ↔
      ∃ v ∈ R.domainUses, u ∈ completedUseSources (H.analyticTuple ok adm laws) v := by
  constructor
  · intro hu
    rcases List.mem_append.mp hu with old | more
    · exact ⟨u,old,List.mem_cons_self⟩
    obtain ⟨v,hv,src⟩ := List.mem_flatMap.mp more
    exact ⟨v,hv,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,List.mem_singleton_self _,src⟩)⟩
  · rintro ⟨v,hv,input⟩
    rcases List.mem_cons.mp input with rfl | more
    · exact List.mem_append_left _ hv
    obtain ⟨w,member,src⟩ := List.mem_flatMap.mp more
    obtain rfl := List.mem_singleton.mp member
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hv,src⟩)

/-- An input label newly needed by the finite Taylor sum
comes from an output label beyond the previous request.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–109,245–285,623–652`. -/
theorem inputPlan_new_label (x : Bool × PacketLabel M)
    (has : x ∈ (H.inputPlan ok adm laws R').working.labels)
    (fresh : x ∉ (H.inputPlan ok adm laws R).working.labels) :
    ∃ y ∈ R'.labels, y ∉ R.labels ∧
      x ∈ completedLabelSources (H.analyticTuple ok adm laws) y := by
  obtain ⟨y,hy,pay⟩ := (H.inputPlan_label ok adm laws x).mp has
  exact ⟨y,hy,fun seen => fresh ((H.inputPlan_label ok adm laws x).mpr ⟨y,seen,pay⟩),pay⟩

theorem inputPlan_new_use (u : PacketDomainUse M)
    (has : u ∈ (H.inputPlan ok adm laws R').working.domainUses)
    (fresh : u ∉ (H.inputPlan ok adm laws R).working.domainUses) :
    ∃ v ∈ R'.domainUses, v ∉ R.domainUses ∧
      u ∈ completedUseSources (H.analyticTuple ok adm laws) v := by
  obtain ⟨v,hv,pay⟩ := (H.inputPlan_use ok adm laws u).mp has
  exact ⟨v,hv,fun seen => fresh ((H.inputPlan_use ok adm laws u).mpr ⟨v,seen,pay⟩),pay⟩

#print axioms inputPlan_new_label
#print axioms inputPlan_new_use

end Hilbert16.CleanRoom.RawStack
