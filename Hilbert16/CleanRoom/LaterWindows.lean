import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.AnalyticWindows
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Preservation of requests when adding the finite analytic windows -/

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

theorem window_refines (ref : R.Refines R') :
    (H.analyticWindows ok adm laws R).working.Refines
      (H.analyticWindows ok adm laws R').working := by
  classical
  obtain ⟨hl,hj,hd,hu,hw,he,ht,rest⟩ := ref
  refine ⟨?_,hj,hd,?_,hw,he,ht,rest⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with old | more
    · exact Finset.mem_union_left _ (hl old)
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp more)
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht t mem,rfl⟩))
  · intro u item
    rcases List.mem_append.mp item with old | more
    · exact List.mem_append_left _ (hu u old)
    obtain ⟨t,mem,pay⟩ := List.mem_flatMap.mp more
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht t mem,pay⟩)

theorem window_growth (grow : R.GrowthExtension R') :
    (H.analyticWindows ok adm laws R).working.GrowthExtension
      (H.analyticWindows ok adm laws R').working :=
  ⟨H.window_refines ok adm laws grow.refines,grow.retainedJoins,grow.derivatives,
    grow.maximumJoinEpsilon,grow.normalizations,grow.jetOrder,grow.taylorOrder,grow.backstep,
    grow.angularBufferPowers,grow.safeIntervalLength,grow.collarWindowConstant⟩

theorem window_later (later : LaterRequestExtension R R') :
    LaterRequestExtension (H.analyticWindows ok adm laws R).working
      (H.analyticWindows ok adm laws R').working :=
  ⟨H.window_refines ok adm laws later.1,later.2⟩

theorem window_new_label (x : Bool × PacketLabel M)
    (has : x ∈ (H.analyticWindows ok adm laws R').working.labels)
    (fresh : x ∉ (H.analyticWindows ok adm laws R).working.labels) :
    (x ∈ R'.labels ∧ x ∉ R.labels) ∨ ∃ t ∈ R'.transitions, t ∉ R.transitions ∧ parentLabel t = x := by
  classical
  rcases Finset.mem_union.mp has with old | more
  · exact .inl ⟨old,fun h => fresh (Finset.mem_union_left _ h)⟩
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp more)
  exact .inr ⟨t,m,fun h => fresh (Finset.mem_union_right _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨t,h,rfl⟩))),rfl⟩

theorem window_new_use (u : PacketDomainUse M)
    (has : u ∈ (H.analyticWindows ok adm laws R').working.domainUses)
    (fresh : u ∉ (H.analyticWindows ok adm laws R).working.domainUses) :
    (u ∈ R'.domainUses ∧ u ∉ R.domainUses) ∨
    ∃ t ∈ R'.transitions, t ∉ R.transitions ∧ u ∈ H.fringeUses ok adm laws t := by
  rcases List.mem_append.mp has with old | more
  · exact .inl ⟨old,fun h => fresh (List.mem_append_left _ h)⟩
  obtain ⟨t,mem,pay⟩ := List.mem_flatMap.mp more
  exact .inr ⟨t,mem,fun h => fresh (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t,h,pay⟩)),pay⟩

#print axioms window_refines
#print axioms window_growth
#print axioms window_later
#print axioms window_new_label
#print axioms window_new_use

end Hilbert16.CleanRoom.RawStack
