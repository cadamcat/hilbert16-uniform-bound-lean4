import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.CleanDemand
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrimTransition
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The finite list of input children selected before tuning the side -/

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

open Hilbert16.CleanRoom.Calculation

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  (Q : Fin s → PacketRequest M N K c)

open Classical in
/-- The selected input transition can be deeper than the output
window. Add every positive child of its actual truncation to the
current alphabet before setting the side weight.
Source: `03-separation.tex:132–147`, `04-calculus.tex:288–313,632–652`. -/
def growthChildren (u : TransitionRequest M) (i : Fin s) : Finset ℝ :=
  let plan := (laws i).choose.plan (Q i)
  H.positiveChildren ok u i ∪
    if h : deeperInput u ∈ plan.working.transitions then
      (plan.truncation _ h).terms.filter (0 < ·)
    else ∅

theorem growthChildren_parent (u : TransitionRequest M) (i : Fin s) :
    H.positiveChildren ok u i ⊆ H.growthChildren ok adm laws Q u i :=
  Finset.subset_union_left

theorem growthChildren_prepared (u : TransitionRequest M) (i : Fin s)
    (hit : deeperInput u ∈ ((laws i).choose.plan (Q i)).working.transitions) :
    (((laws i).choose.plan (Q i)).truncation _ hit).terms.filter (0 < ·) ⊆
      H.growthChildren ok adm laws Q u i := by
  classical
  simp only [growthChildren,dite_eq_left hit]
  exact Finset.subset_union_right

theorem growthChildren_gap (u : TransitionRequest M) (zero : u.prefixValues = 0)
    (i : Fin s) (a : ℝ) (ha : a ∈ H.growthChildren ok adm laws Q u i) :
    a ∈ (H.argument ok i).core.tree.children u.sign u.band 0 ∧ 0 < a := by
  classical
  rcases Finset.mem_union.mp ha with own | deeper
  · obtain ⟨hit,pos⟩ := Finset.mem_filter.mp own
    exact ⟨(((H.inputTruncation ok u i).exact_terms a).mp hit).1,pos⟩
  let plan := (laws i).choose.plan (Q i)
  by_cases hit : deeperInput u ∈ plan.working.transitions
  · rw [dite_eq_left hit] at deeper
    obtain ⟨member,pos⟩ := Finset.mem_filter.mp deeper
    have read := (((plan.truncation _ hit).exact_terms a).mp member).1
    change a ∈ (H.argument ok i).core.tree.children u.sign u.band u.prefixValues at read
    rw [zero] at read
    exact ⟨read,pos⟩
  · rw [dite_eq_right hit] at deeper
    exact (Finset.notMem_empty _ deeper).elim

#print axioms growthChildren_parent
#print axioms growthChildren_prepared
#print axioms growthChildren_gap

end Hilbert16.CleanRoom.RawStack
