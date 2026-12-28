import Hilbert16.AnalyticOperations.SourceDomains.Lists
import Hilbert16.AnalyticOperations.SourceDomains.Pending.Validity
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputSelection
import Hilbert16.CleanRoom.LabelBandDomains
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The finite ordinary dependencies of a calculated analytic expression -/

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

open private Hilbert16.AnalyticOperations.baseLabel_valid
  Hilbert16.AnalyticOperations.baseUse_valid
  Hilbert16.AnalyticOperations.baseTransition_valid
  Hilbert16.AnalyticOperations.analyticDomainBaseTransition_budget_mono
  Hilbert16.AnalyticOperations.sourcePrefix_terms_budgetMono
  from Hilbert16.AnalyticOperations.SourceDomains.Pending.Validity

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

open Classical in
def terminalRoom (x : Bool × PacketLabel M) : Set (ComplexSpace N) :=
  if last : x.2.1 = Fin.last M then
    (H.terminalCoefficient ok adm x.1 (x.2.terminalExponent last)).domain
  else univ

theorem terminalRoom_valid (x : Bool × PacketLabel M) :
    H.terminalRoom ok adm x ∈ 𝓝 (fun i => (c i : ℂ)) ∧ IsOpen (H.terminalRoom ok adm x) := by
  unfold terminalRoom
  split
  · rename_i last
    let O := H.terminalCoefficient ok adm x.1 (x.2.terminalExponent last)
    exact ⟨O.domain_open.mem_nhds O.contains_germ,O.domain_open⟩
  · exact ⟨univ_mem,isOpen_univ⟩

/-- Use the same letters for the coefficient formula and the
finite request, including positive children after a sequence
of zero choices. Source: `04-calculus.tex:95–109,245–285,623–652`. -/
def completedLabelSources {C : PacketCore Tag G N c} (Z : PacketTuple C s)
    (x : Bool × PacketLabel M) : List (Bool × PacketLabel M) :=
  x :: (completedRawInputLabels Z x.1 x.2).toList.map fun a => (x.1,a)

def completedUseSources {C : PacketCore Tag G N c} (Z : PacketTuple C s)
    (u : PacketDomainUse M) : List (PacketDomainUse M) :=
  u :: completedRawSourceDomainUses Z [u]

def analyticUses (u : PacketDomainUse M) : List (Set (ComplexSpace N)) :=
  let Z := H.analyticTuple ok adm laws
  (completedUseSources Z u).flatMap (analyticDomainBaseUse Z) ++
    if u.backgroundNode = none then [H.terminalRoom ok adm (u.sign,u.label)] else []

/-- Request all original domains needed by this label, including
its own band use and the factors of a nonzero Taylor prefix.
Source: `04-calculus.tex:46–77,95–127,623–652`. -/
def analyticLabels (x : Bool × PacketLabel M) : List (Set (ComplexSpace N)) :=
  let Z := H.analyticTuple ok adm laws
  (completedLabelSources Z x).flatMap (analyticDomainBaseLabel Z) ++
    (H.terminalRoom ok adm x :: labelBandDomains (H.analyticUses ok adm laws) x)

/-- A transition uses its parent and each child in the actual
finite truncation on the owning fringe.
Source: `03-separation.tex:91–112`, `04-calculus.tex:280–313`. -/
def fringeUses (t : TransitionRequest M) : List (PacketDomainUse M) :=
  let tree := H.analyticTree ok adm laws
  (sourcePrefixTruncation tree t.sign t.band t.prefixValues t.budget).terms.toList.map
    (fun a => ⟨t.sign,PacketLabel.child t.band t.prefixValues a,none,t.band,.fringe⟩)

def analyticTransitions (t : TransitionRequest M) : List (Set (ComplexSpace N)) :=
  analyticDomainBaseTransition (H.analyticTuple ok adm laws) t ++
    H.analyticLabels ok adm laws (t.sign,⟨t.band.castSucc,t.prefixValues⟩) ++
      (H.fringeUses ok adm laws t).flatMap (H.analyticUses ok adm laws)

theorem uses_valid (u : PacketDomainUse M) (V) (h : V ∈ H.analyticUses ok adm laws u) :
    V ∈ 𝓝 (fun j => (c j : ℂ)) ∧ IsOpen V := by
  unfold analyticUses at h
  rcases List.mem_append.mp h with base | term
  · obtain ⟨y,_,item⟩ := List.mem_flatMap.mp base
    obtain ⟨Q,_,used⟩ := List.mem_flatMap.mp item
    exact Hilbert16.AnalyticOperations.baseUse_valid Q y V used
  · split at term
    · rw [List.mem_singleton.mp term]
      exact H.terminalRoom_valid ok adm _
    · contradiction

theorem labels_valid (x : Bool × PacketLabel M) (V) (h : V ∈ H.analyticLabels ok adm laws x) :
    V ∈ 𝓝 (fun j => (c j : ℂ)) ∧ IsOpen V := by
  rcases List.mem_append.mp h with base | term
  · obtain ⟨y,_,item⟩ := List.mem_flatMap.mp base
    obtain ⟨Q,_,used⟩ := List.mem_flatMap.mp item
    exact Hilbert16.AnalyticOperations.baseLabel_valid Q y V used
  · rcases List.mem_cons.mp term with rfl | band
    · exact H.terminalRoom_valid ok adm x
    · exact labelBandDomains_valid _ (H.uses_valid ok adm laws) x V band

theorem transitions_valid (t : TransitionRequest M) (V) (h : V ∈ H.analyticTransitions ok adm laws t) :
    V ∈ 𝓝 (fun j => (c j : ℂ)) ∧ IsOpen V := by
  rcases List.mem_append.mp h with parent | children
  · rcases List.mem_append.mp parent with base | label
    · obtain ⟨Q,_,used⟩ := List.mem_flatMap.mp base
      exact Hilbert16.AnalyticOperations.baseTransition_valid Q t V used
    · exact H.labels_valid ok adm laws _ _ label
  · obtain ⟨u,_,used⟩ := List.mem_flatMap.mp children
    exact H.uses_valid ok adm laws u V used

theorem transitions_mono (t : TransitionRequest M) (v : ℝ) (V) (le : t.budget ≤ v)
    (h : V ∈ H.analyticTransitions ok adm laws t) :
    V ∈ H.analyticTransitions ok adm laws {t with budget := v} := by
  rcases List.mem_append.mp h with parent | children
  · apply List.mem_append_left
    rcases List.mem_append.mp parent with base | label
    · exact List.mem_append_left _ (Hilbert16.AnalyticOperations.analyticDomainBaseTransition_budget_mono t v le V base)
    · exact List.mem_append_right _ label
  · obtain ⟨u,hu,used⟩ := List.mem_flatMap.mp children
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,?_,used⟩)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact List.mem_map.mpr ⟨a,Finset.mem_toList.mpr
      (Hilbert16.AnalyticOperations.sourcePrefix_terms_budgetMono le (Finset.mem_toList.mp ha)),rfl⟩

#print axioms labels_valid
#print axioms uses_valid
#print axioms transitions_valid
#print axioms transitions_mono

end Hilbert16.CleanRoom.RawStack
