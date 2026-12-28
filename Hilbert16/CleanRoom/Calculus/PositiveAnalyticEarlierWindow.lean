import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The zero-prefix window of a family read by a family with positive bounds

The positive bounds of the members speak from the working anchor of their family on, while the
output's leaves ask the zero-prefix control on the whole admitted window of the members' family,
from the prescribed backstep before its working anchor on. Both agree when the members are also
evaluated on a second family which reads the same points: its working anchor is at most the first
family's cut, its inputs are the same, its rooms contain the first family's rooms with their
band proper and fringes, its evaluations of the zero prefixes have the same lifts and contain the
first family's domains in the window, and every threshold of the second family is readied by one
of the first. This is the case for the family read about an earlier anchor at a backstep raised by
a fixed amount. With the ordinary room inside the admission radius of the operation, the window
control holds on the first family, and the output's differentiated bounds follow from it.
Source: `04-calculus.tex:46–77,197–205,540–605`; `02-flags.tex:288–336,793–805`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Evaluations with the same lift -/

/-- Two evaluations of one lifted function with the same lift agree, with all their jets, at a
point of both domains where their inputs agree. -/
theorem liftedEvaluation_jet_eq {Lift : Type} {d : ℕ} {g : LiftedFunction Lift d} {D D' : Set ℂ}
    {input input' : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    (E' : LiftedEvaluation g D' input') (hlift : E.lift = E'.lift) {z : ℂ} (hz : z ∈ D)
    (hz' : z ∈ D') (hin : input z = input' z) (word : List (ComplexDerivativeSlot d)) :
    E.jet word z = E'.jet word z := by
  obtain ⟨W, r, -, hzW, hr, hloc⟩ := E.locally_represented z hz
  obtain ⟨W', r', -, hzW', hr', hloc'⟩ := E'.locally_represented z hz'
  obtain ⟨hx, hj⟩ := hloc z ⟨hzW, hz⟩
  obtain ⟨hx', hj'⟩ := hloc' z ⟨hzW', hz'⟩
  rw [hj, hj', ← hin]
  have hx'' : input z ∈ g.domain r' := by rw [hin]; exact hx'
  have heq : g.value r =ᶠ[𝓝 (input z)] g.value r' := by
    filter_upwards [((g.domain_open r).inter (g.domain_open r')).mem_nhds ⟨hx, hx''⟩] with y hy
    exact g.overlap r r' (hr.trans (hlift.trans hr'.symm)) hy
  exact (complexIndependentJet_eventuallyEq heq word).eq_of_nhds

/-! ## The admission radius -/

/-- The radius about the limiting tuple of the admission of the operation. -/
def admissionBall (H : RegularOperation A B) : ℝ :=
  Classical.choose (exists_admission H)

/-- The radius about the ordinary point within which the ordinary tests are admitted. -/
def admissionRadius (H : RegularOperation A B) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_admission H))

theorem admission_spec (H : RegularOperation A B) :
    0 < admissionBall H ∧ 0 < admissionRadius H ∧
      closedBall (ordinaryLimitTuple B (fun j => (b j : ℂ))) (admissionBall H) ⊆ H.domain ∧
      (∀ e sign, closedBall (fun j => (b j : ℂ)) (admissionRadius H) ⊆
        ((A.core e).coefficient sign 0).domain) ∧
      ∀ x : ComplexSpace n, dist x (fun j => (b j : ℂ)) ≤ admissionRadius H →
        dist (ordinaryLimitTuple B x) (ordinaryLimitTuple B (fun j => (b j : ℂ))) <
          admissionBall H / 4 ∧
        ∀ e sign, ((A.core e).coefficient sign 0).value x = (B e).zero.value x :=
  Classical.choose_spec (Classical.choose_spec (exists_admission H))

theorem admissionRadius_pos (H : RegularOperation A B) : 0 < admissionRadius H :=
  (admission_spec H).2.1

/-! ## The window read by a family with positive bounds -/

section Reading

variable (H : RegularOperation A B) {O O' : PacketRequest m n k b} {ι : Type}
  (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
  (fam' : ControlledPacketTests F b O' ι) (Em' : ∀ i e, PacketEvaluation (A.core e) (fam'.test i))

include fam' in
/-- **The zero-prefix window from a reading family.** If a family `fam'` on which every member has
positive bounds, with all words through `r` requested and the ordinary tests on its rooms within
the admission radius, reads the window of `fam` (working anchors at most the cuts of `fam`, the
same inputs, rooms containing those of `fam` with their band proper and fringes, the same lifts of
the zero prefixes with domains containing those of `fam` in the window, and every threshold of
`fam'` readied by one of `fam`), then the zero prefixes of `fam` are controlled on a window of
`fam`, in the admission ball about the members' limiting tuple. -/
theorem zeroPrefixWindow_of_reading {r : ℕ}
    (P : ∀ e, UniformPositivePacketBounds (A.core e) (B e).zero.value fam' (fun i => Em' i e))
    (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ O'.derivatives)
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
    (hlift : ∀ i e sign d, ((Em i e).raw sign ⟨d, 0⟩).lift = ((Em' i e).raw sign ⟨d, 0⟩).lift)
    (hthreshold : ∀ Hx : RateThreshold m,
      (∀ c ∈ Hx.comparisons, ∃ t ∈ fam'.threshold.comparisons, c.1 = t.1) →
      ∃ Hy : RateThreshold m, (∀ c ∈ Hy.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
        ∀ i u, Hy.Ready (fam.test i).path u → Hx.Ready (fam'.test i).path u) :
    ∃ Hw : RateThreshold m, (∀ c ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∃ W : ZeroPrefixWindow H fam Em Hw r,
        W.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ W.radius = admissionBall H := by
  obtain ⟨hρ, -, hball, hdom, hnear⟩ := admission_spec H
  obtain ⟨Hp, M, hM, hHp, hctl⟩ := positive_zeroPrefixControl fam' Em' P hwords hρ hdom hnear hord
  obtain ⟨Hw, hHw, hready⟩ := hthreshold Hp hHp
  -- a point read in the window of `fam` is read by `fam'`, with the same zero-prefix jets
  have htransfer : ∀ i sign (d : Fin (m + 1)) z, (fam.test i).InWindow Hw z.re →
      ZeroPrefixReadAt (fam.test i) (Em i) sign d z →
      dist (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z)
          (ordinaryLimitTuple B (fun j => (b j : ℂ))) ≤ admissionBall H / 2 ∧
        ∀ e (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
          ‖((Em i e).raw sign ⟨d, 0⟩).jet w z‖ ≤ M := by
    intro i sign d z hw hr
    have hdom' : ∀ e, z ∈ (Em' i e).domain sign ⟨d, 0⟩ := fun e => hdomain i e sign d z hw.1 (hr.1 e)
    have hr' : ZeroPrefixReadAt (fam'.test i) (Em' i) sign d z := by
      refine ⟨hdom', ?_⟩
      rcases hr.2 with ⟨hd, hz⟩ | ⟨j, hj, hz⟩ | ⟨hdm, sg, j, hz⟩
      · exact Or.inl ⟨hd, hbelow i sign _ hz⟩
      · exact Or.inr (Or.inl ⟨j, hj, hfringe i sign j hz⟩)
      · exact Or.inr (Or.inr ⟨hdm, sg, j, hroom i sg j hz⟩)
    have hjet : ∀ e w, ((Em i e).raw sign ⟨d, 0⟩).jet w z = ((Em' i e).raw sign ⟨d, 0⟩).jet w z :=
      fun e w => liftedEvaluation_jet_eq _ _ (hlift i e sign d) (hr.1 e) (hdom' e) (hinput i z) w
    obtain ⟨h1, h2⟩ := hctl i sign d z ((hanchor i).trans hw.1) (hready i z.re hw.2) hr'
    refine ⟨?_, fun e w hw1 hwr => by rw [hjet e w]; exact h2 e w hw1 hwr⟩
    have hfun : (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z) =
        fun e => ((Em' i e).raw sign ⟨d, 0⟩).jet [] z := funext fun e => hjet e []
    rw [hfun]
    exact h1
  exact ⟨Hw, hHw, ⟨ordinaryLimitTuple B (fun j => (b j : ℂ)), admissionBall H, hρ, hball, M, hM,
    fun i sign d z hw hr => mem_closedBall.mpr (htransfer i sign d z hw hr).1,
    fun i sign d z hw hr e w hw1 hwr => (htransfer i sign d z hw hr).2 e w hw1 hwr⟩, rfl, rfl⟩

end Reading

/-! ## The output's bounds from the reading family -/

section Output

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
  (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant)
  (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

include hB hsrc J hwords hlift hterm hcollar hsafe in
/-- **The differentiated bounds of the output from a reading family.** The bounds of the output
hold with the zero-prefix window of the members given by a family on which every member has
positive bounds and which reads the window of the members' family. -/
theorem output_differentiatedBounds_of_reading {O' : PacketRequest m n k b}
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
    (htransitions : ∃ (Ht : RateThreshold m) (Kt : ℝ),
      (∀ c ∈ Ht.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ t ∈ R.transitions, ∃ V : UniformTransition (fam.weaken h htay) Out t Ht Kt,
        V.truncation = sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget) :
    Nonempty (DifferentiatedPacketBounds (fam.weaken h htay) Out) := by
  obtain ⟨Hw, hHw, W, -, -⟩ := zeroPrefixWindow_of_reading H fam Em fam' Em' P hwords' hord hanchor
    hinput hbelow hfringe hroom hdomain hzlift hthreshold
  exact output_differentiatedBounds H rm h hB htay hsrc fam E Em window ready covers J W hwords
    hlift hterm hcollar hsafe hHw hwindow htransitions

end Output

#print axioms liftedEvaluation_jet_eq
#print axioms admission_spec
#print axioms zeroPrefixWindow_of_reading
#print axioms output_differentiatedBounds_of_reading

end Hilbert16.CleanRoom.PositiveAnalytic
