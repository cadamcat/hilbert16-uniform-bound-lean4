import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixTransitionAfter
import Hilbert16.AdditiveA.Pending.PrefixTransitionLead
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Planned estimates for additive column certificates -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Zero child retention before the outer leading node (`03-separation.tex:62–76`;
`07-regular.tex:449–451`): the exponent monoid is retained by `supportPacketTree` when the
terminal array vanishes on a nonzero central jet, so `0` is a child of every present label
before the leading node. -/
private theorem additive_zero_mem_children_beforeLead_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m}
    (hj : j < additiveOuterLeadNode hmodel G) {α : Space j.val}
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) sign ⟨j.castSucc, α⟩) :
    (0 : ℝ) ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children sign j α := by
  have hα : α = 0 := by
    by_cases hj0 : j.val = 0
    · rcases j with ⟨jv, hjv⟩
      simp only [Fin.val_mk] at hj0
      subst jv
      exact funext fun q => Fin.elim0 q
    · let p : Fin m := ⟨j.val - 1, by omega⟩
      have hpdepth : p.val + 1 = j.val := by
        dsimp [p]
        omega
      have hpj : p < j := Fin.lt_def.mpr (by omega)
      have hmem : α ⟨p.val, by omega⟩ ∈
          (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children sign p
            (fun i : Fin p.val => α ⟨i.val, by omega⟩) := by
        by_contra hnot
        exact hpres ⟨p, by simpa [Fin.val_castSucc] using hpdepth, hnot⟩
      have hzero := children_subset_zero_before_lead_local hmodel X G word
        (lt_trans hpj hj) (fun i : Fin p.val => α ⟨i.val, by omega⟩) hmem
      funext q
      by_cases hq : q.val < p.val
      · have hqzero := congrFun hzero.2 ⟨q.val, hq⟩
        simpa using hqzero
      · have hqval : q.val = p.val := by omega
        have hq' : q = (⟨p.val, by omega⟩ : Fin j.val) := Fin.ext hqval
        rw [hq']
        exact hzero.1
  have hgeom0 : (0 : Retest.FlagExponent m) ∈ additiveGeomShifts hmodel X G := by
    exact AddSubmonoid.zero_mem _
  have hshift0 : (0 : Retest.FlagExponent m) ∈
      (additivePrefixData_mk hmodel X G word).shifts := by
    change (0 : Retest.FlagExponent m) ∈ additivePrefixShifts hmodel X G word
    exact Or.inl hgeom0
  change (0 : ℝ) ∈ PacketDesign.supportNext
    (Function.support ((additiveATerminalArray X.terminal G word sign).coeff) ∪
      (additivePrefixData_mk hmodel X G word).shifts) j α
  rw [hα]
  refine ⟨0, ?_, ?_, ?_⟩
  · exact Or.inr (by simpa only [exponentOfCoordinates_zero] using hshift0)
  · funext i
    rfl
  · rfl

/-- Assemble the planned transitions with `eventuallyInThreshold_forall_mem_local` over the
finite transition list. An absent label uses `additive_transition_absent`; a present label
before the outer lead uses `additive_transition_beforeLead_of_zero_mem` with
`additive_zero_mem_children_beforeLead`; at the lead use `additive_transition_atLead`, and
after it use `additive_transition_afterLead`. All four estimates keep the same plan truncation.
This is the assembly of `additivePrefix_transitions`, repeated without its column consumer.
Source: `06-additive.tex:1300–1434`; `04-calculus.tex:101–109`. -/
theorem additivePrefix_columnTransitions (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∀ (R' : PacketRequest m n k b) {ι : Type}
      (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
      (seed E' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        (T.test i)),
      T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd)
        (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) →
      PacketFamilyCoverage T seed →
      EventuallyInThreshold T fun K H =>
        ∀ t (ht : t ∈ (additivePrefixPlan hmodel X G word pd R').working.transitions),
          ∃ U : UniformTransition T E' t H K,
            U.truncation =
              (additivePrefixPlan hmodel X G word pd R').truncation t ht := by
  intro pd R' ι T seed E' hT hrooms hE window
  let ts := (additivePrefixPlan hmodel X G word pd R').working.transitions
  have hall : EventuallyInThreshold T fun K H =>
      ∀ t, t ∈ ts → ∀ (ht : t ∈ ts),
        ∃ U : UniformTransition T E' t H K,
          U.truncation = (additivePrefixPlan hmodel X G word pd R').truncation t ht := by
    refine eventuallyInThreshold_forall_mem_local T ts _ fun t ht_mem => ?_
    by_cases habs : labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩
    · obtain ⟨K₀, H₀, hexpr, hev⟩ := additive_transition_absent hmodel X G word R' T seed E' (fun i => (hE i).domain) window t ht_mem habs
      exact ⟨K₀, H₀, hexpr, fun K H hK hH _ => hev K H hK hH⟩
    · rcases lt_trichotomy t.band (additiveOuterLeadNode hmodel G) with hlt | heq | hgt
      · have h0mem := additive_zero_mem_children_beforeLead_local hmodel X G word hlt habs
        obtain ⟨K₀, H₀, hexpr, hev⟩ :=
          additive_transition_beforeLead_of_zero_mem hmodel X G word R' T seed E' (fun i => (hE i).domain) window t ht_mem hlt habs h0mem
        exact ⟨K₀, H₀, hexpr, fun K H hK hH _ => hev K H hK hH⟩
      · obtain ⟨K₀, H₀, hexpr, hev⟩ :=
          additive_transition_atLead hmodel X G word R' T seed E' hT hrooms hE window t ht_mem heq habs
        exact ⟨K₀, H₀, hexpr, fun K H hK hH _ => hev K H hK hH⟩
      · obtain ⟨K₀, H₀, hexpr, hev⟩ :=
          additive_transition_afterLead hmodel X G word R' T seed E' hT hrooms hE window t ht_mem hgt habs
        exact ⟨K₀, H₀, hexpr, fun K H hK hH _ => hev K H hK hH⟩
  obtain ⟨K₀, H₀, hexpr, hev⟩ := hall
  exact ⟨K₀, H₀, hexpr, fun K H hK hH t ht => hev K H hK hH t ht ht⟩

end Hilbert16.AdditiveA
