import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # An output evaluation with differentiated bounds

The window of the output's evaluation is one threshold of the family, listing the window of the
members' zero-prefix control and the thresholds of the members' bounds. It is eventually ready on
every path, since the comparisons of the family diverge, and on it the members cover every label
which a demanded output label reads. So there is an evaluation of the output whose differentiated
bounds hold: from the joint estimates of the frame and the members, a family on which every member
has positive bounds and which reads the window of the members' family, and the members' transition
data.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,245–313,569–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- A threshold with expressions of the family is eventually ready on every path of the family. -/
theorem eventually_ready_of_expressions {R : PacketRequest m n k b} {ι : Type}
    (fam : ControlledPacketTests F b R ι) {Hc : RateThreshold m}
    (hHc : ∀ c ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) (i : ι) :
    ∀ᶠ u in atTop, Hc.Ready (fam.test i).path u := by
  apply (eventually_all_finite (List.finite_toSet Hc.comparisons)).mpr
  intro c hc
  obtain ⟨t, ht, hct⟩ := hHc c hc
  have hdiv := fam.comparisons_diverge i t ht
  rw [← hct] at hdiv
  exact hdiv.eventually (eventually_ge_atTop c.2)

section Closed

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
  (J : AnalyticJointEstimates fam E Em)
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)
  (hlogm : ∀ i e sign j u z, z ∈ ((fam.test i).geometry.room sign j).domain →
    ((Em i e).logarithm sign j j).jet u z = ((E i).logarithm sign j j).jet u z)
  (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant)
  (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength)

include hB hsrc J hwords hlift hterm hlogm hcollar hsafe in
/-- An output evaluation and differentiated bounds from the members' common window and transition data. -/
theorem exists_output_differentiatedBounds_of_window {Hw : RateThreshold m}
    (hHw : ∀ c ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
    (hWc : W.center = ordinaryLimitTuple B (fun j => (b j : ℂ))) (hWr : W.radius = admissionBall H)
    (hdemand : ∀ q, ∀ t ∈ R.transitions,
      ∀ z ∈ ((fam.weaken h htay).test q).ownerRegion t.sign t.band .fringe,
      ((fam.weaken h htay).test q).MainDemandAt R t.sign ⟨t.band.castSucc, t.prefixValues⟩ z ∧
      ∀ c ∈ outputTerms H rm t.sign t.band t.prefixValues t.budget,
        ((fam.weaken h htay).test q).MainDemandAt R t.sign
          (PacketLabel.child t.band t.prefixValues c) z)
    (hinputs : MemberTransitionInputs (fam.weaken h htay) (fun i q => (Em q i).weaken h) H
      (outputTerms H rm) R.transitions) :
    ∃ (window : ι → RateThreshold m)
      (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
      (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
        ((fam.weaken h htay).test i).MainDemandAt R sign α z →
        z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
          (fun e => (Em i e).weaken h) sign α),
      OutputBoundsWith H rm h htay fam E Em window ready covers J := by
  obtain ⟨Hc, hHc, hcW, hcM⟩ : ∃ Hc : RateThreshold m,
      (∀ c ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      (∀ i u, Hc.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u) ∧
      ∀ e i u, Hc.Ready (fam.test i).path u → (J.member e).threshold.Ready (fam.test i).path u := by
    refine ⟨listThreshold (Hw :: (List.finRange s).map fun e => (J.member e).threshold),
      fun c hc => ?_, fun i u hr => ready_of_listThreshold (by simp) hr,
      fun e i u hr => ready_of_listThreshold
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)) hr⟩
    obtain ⟨T, hT, hcT⟩ := exists_of_mem_listThreshold hc
    rcases List.mem_cons.mp hT with rfl | hT
    · exact hHw c hcT
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hT
      exact (J.member e).threshold_expressions c hcT
  have hready : ∀ i, ∀ᶠ u in atTop, Hc.Ready ((fam.weaken h htay).test i).path u :=
    fun i => eventually_ready_of_expressions fam hHc i
  have hcovers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow Hc z.re →
      ((fam.weaken h htay).test i).MainDemandAt R sign α z →
      z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
        (fun e => (Em i e).weaken h) sign α :=
    fun i sign α z hz hd => output_covers H h htay hsrc fam E Em J.member W hlift hterm hcM hcW
      i sign α z hz hd
  obtain ⟨D, hD⟩ := output_differentiatedBounds_spec H rm h hB htay hsrc fam E Em (fun _ => Hc) hready
    hcovers J W hwords hlift hterm hcollar hsafe hHw ⟨Hc, hHc, fun _ _ hr => hr⟩
    (output_transitions_of_inputs H rm h htay fam E Em (fun _ => Hc) hready hcovers W hlift hterm hlogm
      hHw hWc hWr hHc (fun _ _ hr => hr) hdemand hinputs)
  exact ⟨fun _ => Hc, hready, hcovers, Hw, W, D, hHw, hWc, hWr, hD⟩

include hB hsrc J hwords hlift hterm hlogm hcollar hsafe in
/-- **An output evaluation with differentiated bounds.** Its window is one threshold of the family,
eventually ready on every path; its bounds hold from the joint estimates, a family on which every
member has positive bounds and which reads the window of the members' family, and the members'
transition data, with what they are made of (`OutputBoundsWith`). -/
theorem exists_output_differentiatedBounds {O' : PacketRequest m n k b}
    (fam' : ControlledPacketTests F b O' ι) (Em' : ∀ i e, PacketEvaluation (A.core e) (fam'.test i))
    (P : ∀ e, UniformPositivePacketBounds (A.core e) (B e).zero.value fam' (fun i => Em' i e))
    (hwords' : ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ R.derivatives.sup List.length → w ∈ O'.derivatives)
    (hord : ∀ i sign j z, z ∈ ((fam'.test i).geometry.room sign j).domain →
      dist ((fam'.test i).ordinary.value z) (fun j => (b j : ℂ)) ≤ admissionRadius H)
    (hanchor : ∀ i, (fam'.test i).workingAnchor ≤ (fam.test i).workingAnchor - O.backstep)
    (hinput : ∀ i z, (fam.test i).input z = (fam'.test i).input z)
    (hbelow : ∀ i sign j, ((fam.test i).geometry.room sign j).belowSide ⊆
      ((fam'.test i).geometry.room sign j).belowSide)
    (hfringe : ∀ i sign j, ((fam.test i).geometry.room sign j).fringe ⊆
      ((fam'.test i).geometry.room sign j).fringe)
    (hroom : ∀ i sign j, ((fam.test i).geometry.room sign j).domain ⊆
      ((fam'.test i).geometry.room sign j).domain)
    (hdomain : ∀ i e sign d z, (fam.test i).workingAnchor - O.backstep ≤ z.re →
      z ∈ (Em i e).domain sign ⟨d, 0⟩ → z ∈ (Em' i e).domain sign ⟨d, 0⟩)
    (hzlift : ∀ i e sign d, ((Em i e).raw sign ⟨d, 0⟩).lift = ((Em' i e).raw sign ⟨d, 0⟩).lift)
    (hthreshold : ∀ Hx : RateThreshold m,
      (∀ c ∈ Hx.comparisons, ∃ t ∈ fam'.threshold.comparisons, c.1 = t.1) →
      ∃ Hy : RateThreshold m, (∀ c ∈ Hy.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
        ∀ i u, Hy.Ready (fam.test i).path u → Hx.Ready (fam'.test i).path u)
    (hdemand : ∀ q, ∀ t ∈ R.transitions,
      ∀ z ∈ ((fam.weaken h htay).test q).ownerRegion t.sign t.band .fringe,
      ((fam.weaken h htay).test q).MainDemandAt R t.sign ⟨t.band.castSucc, t.prefixValues⟩ z ∧
      ∀ c ∈ outputTerms H rm t.sign t.band t.prefixValues t.budget,
        ((fam.weaken h htay).test q).MainDemandAt R t.sign
          (PacketLabel.child t.band t.prefixValues c) z)
    (hinputs : MemberTransitionInputs (fam.weaken h htay) (fun i q => (Em q i).weaken h) H
      (outputTerms H rm) R.transitions) :
    ∃ (window : ι → RateThreshold m)
      (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
      (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
        ((fam.weaken h htay).test i).MainDemandAt R sign α z →
        z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
          (fun e => (Em i e).weaken h) sign α),
      OutputBoundsWith H rm h htay fam E Em window ready covers J := by
  obtain ⟨Hw, hHw, W, hWc, hWr⟩ := zeroPrefixWindow_of_reading H fam Em fam' Em' P hwords' hord hanchor
    hinput hbelow hfringe hroom hdomain hzlift hthreshold
  exact exists_output_differentiatedBounds_of_window H rm h hB htay hsrc fam E Em J hwords hlift hterm
    hlogm hcollar hsafe hHw W hWc hWr hdemand hinputs

end Closed

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.eventually_ready_of_expressions
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_output_differentiatedBounds

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_output_differentiatedBounds_of_window
