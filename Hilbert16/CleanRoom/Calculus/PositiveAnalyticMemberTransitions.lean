import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The output's transitions from the members' transition data

The members' data for the transitions of a request, on a family: at a requested transition of
zero prefix, a threshold, a deeper budget and truncations of the members at it, the coverage of
their zero prefix, their next zero prefix and their retained children on the admitted owning
fringe, an exponentially small increment of the zero prefixes, bounded transition remainders at
the deeper budget, and, at every loss rate, weighted children which lose at most that rate of
their exponents; at a requested transition of nonzero prefix, finite child sets, the coverage of
the parent and next letters, the increments, the remainders over the fibers, the growth of the
parent letters with a rate whose longest completed word stays below the deeper budget, and the
weighted next letters. These are statements on the members only. With the zero-prefix control of
the members on a window, which bounds and admits their next zero prefixes on the fringes, the
lifts of the members those of the frame and their logarithms the frame's on the rooms, and the
transition labels demanded on the
owning fringes, the output has a uniform transition at every requested transition, at one
threshold and constant.
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## The members' transition data -/

section Inputs

variable {R' : PacketRequest m n k b} {ι : Type} (famT : ControlledPacketTests F b R' ι)
  (Emem : ∀ i q, PacketEvaluation (A.core i) (famT.test q))

/-- The members' data for the owning transition of a band at a budget. The weighted children
lose at most the loss rate `owningLossRate` of the operation, about the members' limiting tuple
in the admission ball. -/
def OwningMemberInputs (H : RegularOperation A B) (sign : Bool) (j : Fin m) (M : ℝ) : Prop :=
  ∃ (Hth : RateThreshold m) (Mb : ℝ) (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb)
    (Cinc gap Kρ : ℝ),
    (∀ e ∈ Hth.comparisons, ∃ t ∈ famT.threshold.comparisons, e.1 = t.1) ∧
    max 0 M + 1 ≤ Mb ∧ 0 < gap ∧ 0 ≤ Kρ ∧
    (∀ q i, (famT.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ q i, (famT.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign (PacketLabel.child j 0 0)) ∧
    (∀ q i, ∀ c ∈ (trunc i).terms, (famT.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign (PacketLabel.child j 0 c)) ∧
    (∀ q, ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe,
      ‖(fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
        ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z)‖ ≤
          Cinc * Real.exp (-gap *
            (((famT.test q).geometry.determination sign j).scale j z).re)) ∧
    (∀ q i, ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
        ‖transitionRemainderJet (Emem i q) ⟨sign, j, 0, Mb⟩
          (insert 0 ((trunc i).terms.filter (0 < ·))) w z‖ ≤
            Kρ * Real.exp (-Mb * (((famT.test q).geometry.determination sign j).scale j z).re)) ∧
    ∃ (Mc : ℝ) (Hc : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ famT.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ c ∈ (trunc i).terms.filter (0 < ·),
        ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe, Hc.Ready (famT.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
          ‖((wordSplits w).map fun qp => transitionWeightJet (Emem i q) sign j c qp.1 z *
            ((Emem i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - owningLossRate H (ordinaryLimitTuple B (fun j => (b j : ℂ)))
                (admissionBall H) M (R'.derivatives.sup List.length) (childrenGap trunc) gap) *
                (((famT.test q).geometry.determination sign j).scale j z).re)

/-- The members' data for the transition of a nonzero prefix of a band at a budget, given the
finite set `S` of child exponents retained above the prefix. The weighted next letters lose at
most the loss rate `nonowningLossRate` of the operation, about the members' limiting tuple in the
admission ball. -/
def NonOwningMemberInputs (H : RegularOperation A B) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (M : ℝ) (S : Finset ℝ) : Prop :=
  ∃ (Hth : RateThreshold m) (termsν : Fin s → Retest.FlagExponent j.val → Finset ℝ)
    (terms0 : Fin s → Finset ℝ) (Cinc gap Kρ Mg γg Mb : ℝ),
    (∀ e ∈ Hth.comparisons, ∃ t ∈ famT.threshold.comparisons, e.1 = t.1) ∧
    (∀ i ν c, c ∈ termsν i ν →
      c ∈ (A.core i).tree.children sign j (exponentCoordinates j.val ν)) ∧
    (∀ i c, c ∈ terms0 i → c ∈ (A.core i).tree.children sign j 0) ∧
    0 < gap ∧ 0 ≤ Kρ ∧ 1 ≤ Mg ∧ 0 ≤ γg ∧
    max 0 M + (maxWordLength A sign j.castSucc μ : ℝ) * γg ≤ Mb ∧
    (∀ q i, (famT.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ q i, (famT.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨⟨j.val + 1, by omega⟩, 0⟩) ∧
    (∀ q i, ∀ ν ∈ parentLetters A sign j μ S i, (famT.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩) ∧
    (∀ q i, ∀ l ∈ nextLetters A sign j μ S termsν terms0 i,
      (famT.test q).admittedRegion Hth sign j .fringe ⊆
        (Emem i q).domain sign ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩) ∧
    (∀ q i, ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
        ‖((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z -
          ((Emem i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
            Cinc * Real.exp (-gap *
              (((famT.test q).geometry.determination sign j).scale j z).re)) ∧
    (∀ q i, ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
        ‖transitionRemainderJet (Emem i q) ⟨sign, j, 0, Mb⟩
          (insert 0 (fiberTerms (nextLetters A sign j μ S termsν terms0 i) 0)) w z‖ ≤
            Kρ * Real.exp (-Mb * (((famT.test q).geometry.determination sign j).scale j z).re)) ∧
    (∀ q i, ∀ ν ∈ parentLetters A sign j μ S i, ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
        ‖transitionRemainderJet (Emem i q) ⟨sign, j, exponentCoordinates j.val ν, Mb⟩
          (fiberTerms (nextLetters A sign j μ S termsν terms0 i) ν) w z‖ ≤
            Kρ * Real.exp (-Mb * (((famT.test q).geometry.determination sign j).scale j z).re)) ∧
    (∀ q i, ∀ ν ∈ parentLetters A sign j μ S i, ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
        ‖((Emem i q).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z‖ ≤
          Mg * Real.exp (γg * (((famT.test q).geometry.determination sign j).scale j z).re)) ∧
    ∃ (Mc : ℝ) (Hc : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ famT.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ l ∈ nextLetters A sign j μ S termsν terms0 i,
        ∀ z ∈ (famT.test q).admittedRegion Hth sign j .fringe, Hc.Ready (famT.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
          ‖weightedJet (Emem i q) sign j l w z‖ ≤
            Mc * Real.exp (-(lastExponent j.val l - nonowningLossRate H S sign j μ M γg
              (R'.derivatives.sup List.length) (ordinaryLimitTuple B (fun j => (b j : ℂ)))
              (admissionBall H) gap) *
              (((famT.test q).geometry.determination sign j).scale j z).re)

/-- **The members' transition data** for a list of transitions, on a family: the owning data at
every transition of zero prefix and the non-owning data, with the child exponents `S` retained
above the prefix, at every other one. -/
def MemberTransitionInputs (H : RegularOperation A B)
    (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ)
    (T : List (TransitionRequest m)) : Prop :=
  ∀ t ∈ T, (t.prefixValues = 0 → OwningMemberInputs famT Emem H t.sign t.band t.budget) ∧
    (t.prefixValues ≠ 0 → NonOwningMemberInputs famT Emem H t.sign t.band t.prefixValues t.budget
      (S t.sign t.band t.prefixValues t.budget))

end Inputs

/-- With no members the transition data hold on every family, for every list of transitions. -/
theorem memberTransitionInputs_of_no_members {A₀ : PacketTuple C 0}
    {B₀ : ∀ i, ZeroCoefficientData (A₀.core i)} {R' : PacketRequest m n k b}
    {ι : Type} (famT : ControlledPacketTests F b R' ι)
    (Emem : ∀ i q, PacketEvaluation (A₀.core i) (famT.test q)) (H : RegularOperation A₀ B₀)
    (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ)
    (T : List (TransitionRequest m)) : MemberTransitionInputs famT Emem H S T := by
  intro t _
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · refine ⟨⟨[]⟩, max 0 t.budget + 1, fun i => i.elim0, 0, 1, 0, fun e he => by simp at he,
      le_rfl, one_pos, le_rfl, fun q i => i.elim0, fun q i => i.elim0, fun q i => i.elim0, ?_,
      fun q i => i.elim0, ⟨0, ⟨[]⟩, le_rfl, fun e he => by simp at he,
        fun q i => i.elim0⟩⟩
    intro q z _
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => i.elim0
  · refine ⟨⟨[]⟩, fun i => i.elim0, fun i => i.elim0, 0, 1, 0, 1, 0,
      max 0 t.budget + (maxWordLength A₀ t.sign t.band.castSucc t.prefixValues : ℝ) * 0,
      fun e he => by simp at he, fun i => i.elim0, fun i => i.elim0, one_pos, le_rfl, le_rfl,
      le_rfl, le_rfl, fun q i => i.elim0, fun q i => i.elim0, fun q i => i.elim0,
      fun q i => i.elim0, fun q i => i.elim0, fun q i => i.elim0, fun q i => i.elim0,
      fun q i => i.elim0, ⟨0, ⟨[]⟩, le_rfl, fun e he => by simp at he,
        fun q i => i.elim0⟩⟩

/-! ## The output's transitions -/

theorem child_zero_zero (j : Fin m) :
    PacketLabel.child j (0 : Space j.val) 0 = ⟨⟨j.val + 1, by omega⟩, 0⟩ := by
  unfold PacketLabel.child
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext x
  induction x using Fin.lastCases with
  | last => simp
  | cast x => simp


section Output

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)
  (hlogm : ∀ i e sign j u z, z ∈ ((fam.test i).geometry.room sign j).domain →
    ((Em i e).logarithm sign j j).jet u z = ((E i).logarithm sign j j).jet u z)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The child exponents retained by the output above a prefix of a band at a budget. -/
def outputTerms (sign : Bool) (j : Fin m) (μ : Space j.val) (M : ℝ) : Finset ℝ :=
  (sourcePrefixTruncation (core H rm).tree sign j μ M).terms

include hlift hterm in
/-- The members' raws have the lifts of the output's raws of the same depth. -/
theorem member_output_lift (q : ι) (i : Fin s) (sign : Bool) (d : Fin (m + 1))
    (ν : Space d.val) (α : PacketLabel m) (hα : α.1 = d) :
    (((Em q i).weaken h).raw sign ⟨d, ν⟩).lift = ((Out q).raw sign α).lift := by
  obtain ⟨d', α'⟩ := α
  simp only at hα
  subst hα
  rw [raw_lift_depth, raw_lift_depth]
  exact depthLift_congr _ _ sign (fun j => hlift q i sign j) (hterm q i sign) d'

include W in
/-- On the window the members' zero-prefix jets through the request's order are bounded. -/
theorem window_jet_bound {q : ι} {sign : Bool} {d : Fin (m + 1)} {z : ℂ}
    (hw : (fam.test q).InWindow Hw z.re) (hr : ZeroPrefixReadAt (fam.test q) (Em q) sign d z)
    (e : Fin s) (w : List (ComplexDerivativeSlot (n + k)))
    (hwr : w.length ≤ R.derivatives.sup List.length) :
    ‖((Em q e).raw sign ⟨d, 0⟩).jet w z‖ ≤ W.jetBound + ‖W.center‖ + W.radius := by
  have hc := norm_nonneg W.center
  have hρ := W.radius_positive
  have hJ := W.jetBound_one
  rcases Nat.eq_zero_or_pos w.length with h0 | h1
  · have hw0 : w = [] := List.length_eq_zero_iff.mp h0
    subst hw0
    have hb := norm_le_of_mem_closedBall (W.admit q sign d z hw hr)
    have he := norm_le_pi_norm (fun e => ((Em q e).raw sign ⟨d, 0⟩).jet [] z) e
    linarith
  · have := W.base q sign d z hw hr e w h1 hwr
    linarith

set_option maxHeartbeats 1600000 in
include W hlift hterm hlogm in
/-- **The output's transition at one requested transition** from the members' data there, the
zero-prefix control of the members on a window, a threshold readying the output's windows, and
the transition labels demanded on the owning fringe; it is cut canonically. -/
theorem output_transition_of_inputs
    (hHw : ∀ c ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (hWc : W.center = ordinaryLimitTuple B (fun j => (b j : ℂ))) (hWr : W.radius = admissionBall H)
    {Hwin : RateThreshold m}
    (hHwin : ∀ c ∈ Hwin.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (hwin : ∀ i u, Hwin.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
    (t : TransitionRequest m)
    (hdemand : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).ownerRegion t.sign t.band .fringe,
      ((fam.weaken h htay).test q).MainDemandAt R t.sign ⟨t.band.castSucc, t.prefixValues⟩ z ∧
      ∀ c ∈ outputTerms H rm t.sign t.band t.prefixValues t.budget,
        ((fam.weaken h htay).test q).MainDemandAt R t.sign
          (PacketLabel.child t.band t.prefixValues c) z)
    (hown : t.prefixValues = 0 → OwningMemberInputs (fam.weaken h htay)
      (fun i q => (Em q i).weaken h) H t.sign t.band t.budget)
    (hnon : t.prefixValues ≠ 0 → NonOwningMemberInputs (fam.weaken h htay)
      (fun i q => (Em q i).weaken h) H t.sign t.band t.prefixValues t.budget
      (outputTerms H rm t.sign t.band t.prefixValues t.budget)) :
    ∃ (Hout : RateThreshold m) (Kout : ℝ),
      (∀ e ∈ Hout.comparisons, ∃ t' ∈ fam.threshold.comparisons, e.1 = t'.1) ∧
      ∃ V : UniformTransition (fam.weaken h htay) Out t Hout Kout,
        V.truncation = sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨sign, j, μ, M⟩ := t
  -- a threshold of the members' data, raised to the zero-prefix window and the output's windows
  have key : ∀ Hth : RateThreshold m,
      (∀ e ∈ Hth.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) →
      (∀ e ∈ (listThreshold [Hth, Hw, Hwin]).comparisons,
        ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      (∀ q, ((fam.weaken h htay).test q).admittedRegion (listThreshold [Hth, Hw, Hwin]) sign j
          .fringe ⊆ ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe) ∧
      ∀ q z, z ∈ ((fam.weaken h htay).test q).admittedRegion (listThreshold [Hth, Hw, Hwin])
          sign j .fringe →
        (fam.test q).InWindow Hw z.re ∧ ((fam.weaken h htay).test q).InWindow (window q) z.re ∧
          z ∈ ((fam.test q).geometry.room sign j).fringe := by
    intro Hth hHth
    refine ⟨?_, fun q z hz => ⟨hz.1, hz.2.1, ready_of_listThreshold (by simp) hz.2.2⟩,
      fun q z hz => ⟨?_, ?_, ?_⟩⟩
    · intro c hc
      obtain ⟨T, hT, hcT⟩ := exists_of_mem_listThreshold hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with hT | hT | hT <;> rw [hT] at hcT
      · exact hHth c hcT
      · exact hHw c hcT
      · exact hHwin c hcT
    · exact inWindow_weaken (T := fam.test q) h (fun u hu => ready_of_listThreshold (by simp) hu)
        hz.2
    · exact ⟨hz.2.1, hwin q z.re (ready_of_listThreshold (by simp) hz.2.2)⟩
    · exact (fam.test q).ownerRegion_weaken_subset h sign j .fringe hz.1
  -- the bound of the members' zero-prefix jets on the window
  have hD1 : 1 ≤ 2 * (W.jetBound + ‖W.center‖ + W.radius) := by
    have := W.jetBound_one
    have := norm_nonneg W.center
    have := W.radius_positive
    linarith
  -- the lifts and logarithms
  have hlog : ∀ q i u z, z ∈ (((fam.weaken h htay).test q).geometry.room sign j).domain →
      (((Em q i).weaken h).logarithm sign j j).jet u z = ((Out q).logarithm sign j j).jet u z :=
    fun q i u z hz => hlogm q i sign j u z ((fam.test q).weaken_domain_subset h hz)
  -- the output's parent and retained children are covered on the admitted fringe
  have hzP : ∀ Hth' : RateThreshold m, (∀ q z, z ∈ ((fam.weaken h htay).test q).admittedRegion
      Hth' sign j .fringe → ((fam.weaken h htay).test q).InWindow (window q) z.re) →
      ∀ q, ((fam.weaken h htay).test q).admittedRegion Hth' sign j .fringe ⊆
        (Out q).domain sign ⟨j.castSucc, μ⟩ :=
    fun Hth' hw q z hz => covers q sign _ z (hw q z hz) (hdemand q z hz.1).1
  have hzS : ∀ Hth' : RateThreshold m, (∀ q z, z ∈ ((fam.weaken h htay).test q).admittedRegion
      Hth' sign j .fringe → ((fam.weaken h htay).test q).InWindow (window q) z.re) →
      ∀ q, ∀ a ∈ (sourcePrefixTruncation (core H rm).tree sign j μ M).terms,
        ((fam.weaken h htay).test q).admittedRegion Hth' sign j .fringe ⊆
          (Out q).domain sign (PacketLabel.child j μ a) :=
    fun Hth' hw q a ha z hz => covers q sign _ z (hw q z hz) ((hdemand q z hz.1).2 a ha)
  by_cases hμ : μ = 0
  · subst hμ
    obtain ⟨Hth, Mb, trunc, Cinc, gap, Kρ, hHth, hMb, hgap, hKρ, hz0, hz00, hzc, hinc, hρm,
      hchild⟩ := hown rfl
    obtain ⟨hHth', hsub, hpt⟩ := key Hth hHth
    have hread0 : ∀ q z, z ∈ ((fam.weaken h htay).test q).admittedRegion
        (listThreshold [Hth, Hw, Hwin]) sign j .fringe →
        ZeroPrefixReadAt (fam.test q) (Em q) sign j.castSucc z := fun q z hz =>
      ⟨fun e => hz0 q e (hsub q hz),
        Or.inl ⟨j.isLt, BandRoom.fringe_subset_belowSide _ (hpt q z hz).2.2⟩⟩
    have hread1 : ∀ q z, z ∈ ((fam.weaken h htay).test q).admittedRegion
        (listThreshold [Hth, Hw, Hwin]) sign j .fringe →
        ZeroPrefixReadAt (fam.test q) (Em q) sign ⟨j.val + 1, by omega⟩ z := by
      intro q z hz
      refine ⟨fun e => ?_, Or.inr (Or.inl ⟨j, rfl, (hpt q z hz).2.2⟩)⟩
      have := hz00 q e (hsub q hz)
      change z ∈ (Em q e).domain sign (PacketLabel.child j 0 0) at this
      rw [child_zero_zero j] at this
      exact this
    have hbase : ∀ q i, ∀ z ∈ ((fam.weaken h htay).test q).admittedRegion
        (listThreshold [Hth, Hw, Hwin]) sign j .fringe,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R.derivatives.sup List.length →
          ‖(((Em q i).weaken h).raw sign (PacketLabel.child j 0 0)).jet w z‖ ≤
              2 * (W.jetBound + ‖W.center‖ + W.radius) ∧
            ‖(((Em q i).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z -
              (((Em q i).weaken h).raw sign (PacketLabel.child j 0 0)).jet w z‖ ≤
                2 * (W.jetBound + ‖W.center‖ + W.radius) := by
      intro q i z hz w hw
      have h1 : ‖(((Em q i).weaken h).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
          W.jetBound + ‖W.center‖ + W.radius :=
        window_jet_bound H fam Em W (hpt q z hz).1 (hread1 q z hz) i w hw
      have h2 : ‖(((Em q i).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤
          W.jetBound + ‖W.center‖ + W.radius :=
        window_jet_bound H fam Em W (hpt q z hz).1 (hread0 q z hz) i w hw
      have h3 := norm_nonneg ((((Em q i).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z)
      rw [child_zero_zero j]
      exact ⟨by linarith, (norm_sub_le _ _).trans (by linarith)⟩
    have hadmit : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).admittedRegion
        (listThreshold [Hth, Hw, Hwin]) sign j .fringe,
        (fun i => (((Em q i).weaken h).raw sign (PacketLabel.child j 0 0)).jet [] z) ∈
          closedBall W.center (W.radius / 2) := by
      intro q z hz
      rw [child_zero_zero j]
      exact W.admit q sign _ z (hpt q z hz).1 (hread1 q z hz)
    have hfin := owning_uniformTransition H rm (fam.weaken h htay) (Out)
      (fun i q => (Em q i).weaken h) sign j M (listThreshold [Hth, Hw, Hwin]) hHth' hMb trunc
      W.radius_positive W.ball
      (fun q i => member_output_lift H rm h htay fam E Em window ready covers hlift hterm q i sign
        j.castSucc 0 _ rfl)
      (fun q i c a => member_output_lift H rm h htay fam E Em window ready covers hlift hterm q i
        sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 c) (PacketLabel.child j 0 a) rfl)
      hlog (hzP _ fun q z hz => (hpt q z hz).2.1) (hzS _ fun q z hz => (hpt q z hz).2.1)
      (fun q i => (hsub q).trans (hz0 q i)) (fun q i => (hsub q).trans (hz00 q i))
      (fun q i c hc => (hsub q).trans (hzc q i c hc)) hD1 hgap hKρ hbase hadmit
      (fun q z hz => hinc q z (hsub q hz)) (fun q i z hz w hw => hρm q i z (hsub q hz) w hw)
    rw [hWc, hWr] at hfin
    obtain ⟨Mc, Hc, hMc, hHc, hcb⟩ := hchild
    exact hfin Mc Hc hMc hHc fun q i c hc z hz => hcb q i c hc z (hsub q hz)
  · obtain ⟨Hth, termsν, terms0, Cinc, gap, Kρ, Mg, γg, Mb, hHth, htermsν, hterms0, hgap, hKρ,
      hMg, hγg, hMb, hz0, hz1, hzb, hza, hinc, hρz, hρν, hgrow, hchild⟩ := hnon hμ
    obtain ⟨hHth', hsub, hpt⟩ := key Hth hHth
    have hread1 : ∀ q z, z ∈ ((fam.weaken h htay).test q).admittedRegion
        (listThreshold [Hth, Hw, Hwin]) sign j .fringe →
        ZeroPrefixReadAt (fam.test q) (Em q) sign ⟨j.val + 1, by omega⟩ z := fun q z hz =>
      ⟨fun e => hz1 q e (hsub q hz), Or.inr (Or.inl ⟨j, rfl, (hpt q z hz).2.2⟩)⟩
    have hbase : ∀ q i, ∀ z ∈ ((fam.weaken h htay).test q).admittedRegion
        (listThreshold [Hth, Hw, Hwin]) sign j .fringe,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R.derivatives.sup List.length →
          ‖(((Em q i).weaken h).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
            2 * (W.jetBound + ‖W.center‖ + W.radius) := by
      intro q i z hz w hw
      have h1 : ‖(((Em q i).weaken h).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
          W.jetBound + ‖W.center‖ + W.radius :=
        window_jet_bound H fam Em W (hpt q z hz).1 (hread1 q z hz) i w hw
      have h3 := norm_nonneg ((((Em q i).weaken h).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z)
      linarith
    have hfin := nonowning_uniformTransition H rm (fam.weaken h htay) (Out)
      (fun i q => (Em q i).weaken h) sign j μ M (listThreshold [Hth, Hw, Hwin]) hHth' termsν
      terms0 htermsν hterms0 _ rfl _ rfl
      (fun q i ν => member_output_lift H rm h htay fam E Em window ready covers hlift hterm q i
        sign j.castSucc ν ⟨j.castSucc, μ⟩ rfl)
      (fun q i lc c => member_output_lift H rm h htay fam E Em window ready covers hlift hterm q i
        sign ⟨j.val + 1, by omega⟩ lc (PacketLabel.child j μ c) rfl)
      hlog (hzP _ fun q z hz => (hpt q z hz).2.1) (hzS _ fun q z hz => (hpt q z hz).2.1)
      (fun q i => (hsub q).trans (hz0 q i)) (fun q i => (hsub q).trans (hz1 q i))
      (fun q i ν hν => (hsub q).trans (hzb q i ν hν))
      (fun q i l hl => (hsub q).trans (hza q i l hl))
      W.radius_positive W.ball hD1 hgap hKρ hMg hγg hMb hbase
      (fun q z hz => W.admit q sign _ z (hpt q z hz).1 (hread1 q z hz))
      (fun q i z hz w hw => hinc q i z (hsub q hz) w hw)
      (fun q i z hz w hw => hρz q i z (hsub q hz) w hw)
      (fun q i ν hν z hz w hw => hρν q i ν hν z (hsub q hz) w hw)
      (fun q i ν hν z hz w hw => hgrow q i ν hν z (hsub q hz) w hw)
    rw [hWc, hWr] at hfin
    obtain ⟨Mc, Hc, hMc, hHc, hcb⟩ := hchild
    exact hfin Mc Hc hMc hHc fun q i l hl z hz => hcb q i l hl z (hsub q hz)

include W hlift hterm hlogm in
/-- **The output's transitions from the members' transition data**, at one threshold and one
constant for all requested transitions, cut canonically. -/
theorem output_transitions_of_inputs
    (hHw : ∀ c ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (hWc : W.center = ordinaryLimitTuple B (fun j => (b j : ℂ))) (hWr : W.radius = admissionBall H)
    {Hwin : RateThreshold m}
    (hHwin : ∀ c ∈ Hwin.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1)
    (hwin : ∀ i u, Hwin.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
    (hdemand : ∀ q, ∀ t ∈ R.transitions,
      ∀ z ∈ ((fam.weaken h htay).test q).ownerRegion t.sign t.band .fringe,
      ((fam.weaken h htay).test q).MainDemandAt R t.sign ⟨t.band.castSucc, t.prefixValues⟩ z ∧
      ∀ c ∈ outputTerms H rm t.sign t.band t.prefixValues t.budget,
        ((fam.weaken h htay).test q).MainDemandAt R t.sign
          (PacketLabel.child t.band t.prefixValues c) z)
    (hinputs : MemberTransitionInputs (fam.weaken h htay) (fun i q => (Em q i).weaken h) H
      (outputTerms H rm) R.transitions) :
    ∃ (Ht : RateThreshold m) (Kt : ℝ),
      (∀ c ∈ Ht.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ t ∈ R.transitions, ∃ V : UniformTransition (fam.weaken h htay) Out t Ht Kt,
        V.truncation = sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget := by
  classical
  have hone : ∀ t : TransitionRequest m, ∃ (Ht : RateThreshold m) (Kt : ℝ),
      (∀ c ∈ Ht.comparisons, ∃ t' ∈ fam.threshold.comparisons, c.1 = t'.1) ∧
      (t ∈ R.transitions → ∃ V : UniformTransition (fam.weaken h htay) Out t Ht Kt,
        V.truncation = sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget) := by
    intro t
    by_cases ht : t ∈ R.transitions
    · obtain ⟨Ht, Kt, hHt, hV⟩ := output_transition_of_inputs H rm h htay fam E Em window ready
        covers W hlift hterm hlogm hHw hWc hWr hHwin hwin t (fun q z hz => hdemand q t ht z hz)
        (hinputs t ht).1 (hinputs t ht).2
      exact ⟨Ht, Kt, hHt, fun _ => hV⟩
    · exact ⟨⟨[]⟩, 0, fun c hc => by simp at hc, fun h' => absurd h' ht⟩
  choose Hx Kx hHx hVx using hone
  refine ⟨listThreshold (R.transitions.map Hx), (R.transitions.map fun t => |Kx t|).sum, ?_, ?_⟩
  · intro c hc
    obtain ⟨T, hT, hcT⟩ := exists_of_mem_listThreshold hc
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hT
    exact hHx t c hcT
  · intro t ht
    obtain ⟨V, hVt⟩ := hVx t ht
    refine ⟨uniformTransition_raise V
      (fun i u hu => ready_of_listThreshold (List.mem_map.mpr ⟨t, ht, rfl⟩) hu) ?_, hVt⟩
    have hnn : ∀ x ∈ R.transitions.map (fun t => |Kx t|), 0 ≤ x := by
      intro x hx
      obtain ⟨t', -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _
    exact (le_abs_self _).trans
      (List.single_le_sum hnn _ (List.mem_map.mpr ⟨t, ht, rfl⟩))

end Output

/-! ## The output's bounds from the members' data -/

section Final

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em)
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)
  (hlogm : ∀ i e sign j u z, z ∈ ((fam.test i).geometry.room sign j).domain →
    ((Em i e).logarithm sign j j).jet u z = ((E i).logarithm sign j j).jet u z)
  (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant)
  (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- Differentiated bounds of the output with what they are made of (`OutputBoundsSpec`), at a zero-prefix window of
the family in the admission ball about the members' limiting tuple. -/
def OutputBoundsWith : Prop :=
  ∃ (Hw : RateThreshold m) (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
    (D : DifferentiatedPacketBounds (fam.weaken h htay) Out),
    (∀ c ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      W.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ W.radius = admissionBall H ∧
      OutputBoundsSpec H rm h htay fam E Em window ready covers J (Hw := Hw) D

include hB hsrc J hwords hlift hterm hlogm hcollar hsafe in
/-- **The differentiated bounds of the output from the members' data.** The bounds of the output
hold with the zero-prefix window given by a family on which every member has positive bounds and
which reads the window of the members' family, and with the output's transitions given by the
members' transition data; with what they are made of (`OutputBoundsWith`). -/
theorem output_differentiatedBounds_of_inputs {O' : PacketRequest m n k b}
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
    (hwindow : ∃ Hwin : RateThreshold m,
      (∀ c ∈ Hwin.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ i u, Hwin.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
    (hdemand : ∀ q, ∀ t ∈ R.transitions,
      ∀ z ∈ ((fam.weaken h htay).test q).ownerRegion t.sign t.band .fringe,
      ((fam.weaken h htay).test q).MainDemandAt R t.sign ⟨t.band.castSucc, t.prefixValues⟩ z ∧
      ∀ c ∈ outputTerms H rm t.sign t.band t.prefixValues t.budget,
        ((fam.weaken h htay).test q).MainDemandAt R t.sign
          (PacketLabel.child t.band t.prefixValues c) z)
    (hinputs : MemberTransitionInputs (fam.weaken h htay) (fun i q => (Em q i).weaken h) H
      (outputTerms H rm) R.transitions) :
    OutputBoundsWith H rm h htay fam E Em window ready covers J := by
  obtain ⟨Hw, hHw, W, hWc, hWr⟩ := zeroPrefixWindow_of_reading H fam Em fam' Em' P hwords' hord
    hanchor
    hinput hbelow hfringe hroom hdomain hzlift hthreshold
  obtain ⟨Hwin, hHwin, hwin⟩ := hwindow
  obtain ⟨D, hD⟩ := output_differentiatedBounds_spec H rm h hB htay hsrc fam E Em window ready covers J W hwords
    hlift hterm hcollar hsafe hHw ⟨Hwin, hHwin, hwin⟩
    (output_transitions_of_inputs H rm h htay fam E Em window ready covers W hlift hterm hlogm hHw
      hWc hWr hHwin hwin hdemand hinputs)
  exact ⟨Hw, W, D, hHw, hWc, hWr, hD⟩

end Final

#print axioms memberTransitionInputs_of_no_members
#print axioms child_zero_zero
#print axioms member_output_lift
#print axioms window_jet_bound
#print axioms output_transition_of_inputs
#print axioms output_transitions_of_inputs
#print axioms output_differentiatedBounds_of_inputs

end Hilbert16.CleanRoom.PositiveAnalytic
