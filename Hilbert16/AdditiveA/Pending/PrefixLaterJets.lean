import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.Cases
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Jets of the post-lead transitions of the additive jet
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Jets of the post-lead fringe transition remainders (`additiveOuterLeadNode hmodel G < t.band`):
first-index Taylor remainders and retirements at `p₀ = min (l, r)`, `s = σ(i)`, `σ(l)` decay at
the budget on the band's fringe (`06-additive.tex:1366–1434`). -/
theorem additive_laterTransition_jets (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  have hm := t.band.isLt
  by_cases hlast : t.band.val + 1 = m
  · exact later_jets_terminal hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast
  have hlt : t.band.val + 1 < m := by omega
  cases hc : G.clockExpression 0 with
  | ordinary v =>
      rcases lt_trichotomy (t.band.val + 1) (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1)
        with h | h | h
      · exact later_jets_O1O1 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt (by omega)
      · exact later_jets_O1O2 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt (by omega)
      · exact later_jets_O2O2 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt (by omega)
  | primary r0 =>
      set l := (primaryLead (G.primary r0)).val with hldef
      set s := flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) with hsdef
      set r := flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) with hrdef
      set sl := flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) with hsldef
      by_cases h1 : t.band.val ≤ min l r
      · rcases lt_or_eq_of_le h1 with h1' | h1'
        · exact later_jets_P1P1 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt (by omega)
        · exact later_jets_P1ret hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h1'
      have h1' : min l r < t.band.val := by omega
      by_cases h2 : t.band.val ≤ l
      · rcases lt_or_eq_of_le h2 with h2' | h2'
        · exact later_jets_P3P3 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h1' (by omega)
        · exact later_jets_P3ret hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h1' h2'
      have h2' : l < t.band.val := by omega
      by_cases h3 : t.band.val ≤ s
      · rcases lt_or_eq_of_le h3 with h3' | h3'
        · exact later_jets_P2P2 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h2' (by omega)
        · exact later_jets_P2ret hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h2' h3'
      have h3' : s < t.band.val := by omega
      by_cases h4 : t.band.val ≤ sl
      · rcases lt_or_eq_of_le h4 with h4' | h4'
        · exact later_jets_P4P4 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h2' h3'
            (by omega)
        · exact later_jets_P4P5 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h2' h3' h4'
      · exact later_jets_P5P5 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlt h2' h3'
          (by omega)

end Hilbert16.AdditiveA
