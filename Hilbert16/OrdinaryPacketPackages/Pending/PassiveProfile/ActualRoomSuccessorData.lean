import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomAvailability
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

private theorem passiveEvaluation_lift_of_family
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {B₁ B₂ : ControlledPacketTests F b R ι}
    {E₁ : ∀ i, PacketEvaluation C (B₁.test i)}
    {E₂ : ∀ i, PacketEvaluation C (B₂.test i)}
    (hB : B₁ = B₂) (hE : HEq E₁ E₂) (i : ι) :
    (E₁ i).lift = (E₂ i).lift := by
  cases hB
  cases hE
  rfl

/-- Supplied actual room copies retain the same successor paths, shift,
joins, comparison expressions, horizontal phase and eventual start floor.
Source: 03-separation.tex:91–112,911–919,1211–1287;04-calculus.tex:46–77. -/
/- Rewrite the two exact family identities and the dependent evaluation
identities. The room copies retain paths, ordinary functions, anchors,
geometry, lifts and thresholds. Copy the successor's retained joins,
contours and collars at the same shift; copy expressions, clock, phase
and StartFloor from those same fields, with the unchanged backstep. -/
theorem passiveActualRoom_successorData
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b}
    (B : SelectedHistoryFamily V rateConstant R)
    (B' : SelectedHistoryFamily V rateConstant R')
    (O O' : OrdinaryRoom n b)
    (values : ∀ a sign j z, z ∈ ((B.family.test a).geometry.room sign j).domain →
      (B.family.test a).ordinary.value z ∈ O.larger)
    (values' : ∀ a sign j z, z ∈ ((B'.family.test a).geometry.room sign j).domain →
      (B'.family.test a).ordinary.value z ∈ O'.larger)
    (S : SelectedHistoryFamily (passiveActualRoomAvailability V) rateConstant (R.withRoom O))
    (S' : SelectedHistoryFamily (passiveActualRoomAvailability V) rateConstant (R'.withRoom O'))
    (family : S.family = passiveFamilyWithOrdinaryRoom B.family O values)
    (family' : S'.family = passiveFamilyWithOrdinaryRoom B'.family O' values')
    (evaluation : HEq S.evaluation
      (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (B.evaluation a)))
    (evaluation' : HEq S'.evaluation
      (fun a => passiveEvaluationWithOrdinaryRoom O' (values' a) (B'.evaluation a)))
    (shift : ℝ) (successor : B.Successor shift B')
    (expressions : ExpressionsKept B.family B'.family)
    (clock : ∃ t ∈ B'.family.threshold.comparisons,
      t.1 = RateExpression.sinceAnchor)
    (phase : UniformHorizontalPhase B'.family) (floor : B'.StartFloor) :
    S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ S'.StartFloor := by
  have htest : ∀ q, S.family.test q = passiveTestWithOrdinaryRoom (B.family.test q) O (values q) :=
    fun q => congr_fun (congr_arg ControlledPacketTests.test family) q
  have htest' : ∀ q, S'.family.test q = passiveTestWithOrdinaryRoom (B'.family.test q) O' (values' q) :=
    fun q => congr_fun (congr_arg ControlledPacketTests.test family') q
  have hsucc : S.Successor shift S' := by
    intro q
    obtain ⟨hpath, hanc, hlift, hgeom⟩ := successor q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htest q, htest' q]
      exact hpath
    · rw [htest q, htest' q]
      exact hanc
    · have hliftS : (S.evaluation q).lift = (B.evaluation q).lift :=
        passiveEvaluation_lift_of_family family evaluation q
      have hliftS' : (S'.evaluation q).lift = (B'.evaluation q).lift :=
        passiveEvaluation_lift_of_family family' evaluation' q
      rw [hliftS', hliftS]
      exact hlift
    · intro sign j hj
      have hgeom_j := hgeom sign j hj
      rw [htest q, htest' q]
      exact hgeom_j
  have hexpr : ExpressionsKept S.family S'.family := by
    rw [family, family']
    exact expressions
  have hclock : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor := by
    rw [family']
    exact clock
  have hphase : UniformHorizontalPhase S'.family := by
    rw [family']
    obtain ⟨c, U, hU⟩ := phase
    refine ⟨c, U, ?_⟩
    intro q sign j z hz hUz
    exact hU q sign j z hz hUz
  have hfloor : S'.StartFloor := by
    apply floor.mono
    intro q hq
    have ht' := htest' q
    have hanc' : (S'.family.test q).workingAnchor = (B'.family.test q).workingAnchor :=
      congr_arg PacketTest.workingAnchor ht'
    have hgeom' : (S'.family.test q).geometry.commonStart = (B'.family.test q).geometry.commonStart :=
      congr_arg (fun T : PacketTest F n b (R'.withRoom O') => T.geometry.commonStart) ht'
    show (S'.family.test q).workingAnchor - (R'.withRoom O').backstep - 2 ≤
      (S'.family.test q).geometry.commonStart
    change (S'.family.test q).workingAnchor - R'.backstep - 2 ≤
      (S'.family.test q).geometry.commonStart
    rw [hanc', hgeom']
    exact hq
  exact ⟨hsucc, hexpr, hclock, hphase, hfloor⟩

end Hilbert16.OrdinaryPacketPackages
