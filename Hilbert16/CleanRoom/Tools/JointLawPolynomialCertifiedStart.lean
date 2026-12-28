import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Family
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
/-! # Prescribed starts of certified polynomial families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {D : DatumFamily Y}
  {X : PacketTuple C s} {p : PacketPolynomial s} {context : Fin t} {input : Fin s → Fin t}

private theorem history_cut_controls {U R : PacketRequest m n k b}
    {T : PacketTest F n b U} {S : PacketTest F n b R} (request : U = R) (test : HEq T S) :
    T.geometry.commonStart = S.geometry.commonStart ∧ T.workingAnchor = S.workingAnchor := by
  subst U
  cases eq_of_heq test
  exact ⟨rfl, rfl⟩

private theorem history_cut_test {U R : PacketRequest m n k b}
    {T T' : PacketTest F n b U} {S S' : PacketTest F n b R} (request : U = R) (test : HEq T S)
    {start anchor : ℝ} (one : PacketTestStartRestriction T T' start anchor)
    (many : PacketTestStartRestriction S S' start anchor) : HEq T' S' := by
  subst U
  cases eq_of_heq test
  exact heq_of_eq (restriction_unique one many)

/-- Prescribed starts of a selected controlled family before its
availability is installed as a full forward production.
Sources: 03-separation.tex:91–112,142–147,191–204; 04-calculus.tex:46–77,95–122. -/
def SelectedStartRestrictions {Out : PacketCore Tag F n b}
    {outPlan : ∀ R, PlannedPacketRequest Out R} (V : PacketAvailability Out outPlan)
    (rate : ℝ) (certified : ∀ R, SelectedHistoryFamily V rate R → Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rate R) (s anchor : ℕ → ℝ),
    certified R S →
    (∀ i, (S.family.test i).geometry.commonStart ≤ s i) →
    (∀ i, (S.family.test i).workingAnchor ≤ anchor i) →
    (∀ i, s i = anchor i - R.backstep) →
    ∃ T : SelectedHistoryFamily V rate R,
      certified R T ∧ (∀ i, PacketTestStartRestriction (S.family.test i) (T.family.test i) (s i) (anchor i)) ∧
      (∀ i, (T.evaluation i).lift = (S.evaluation i).lift) ∧ T.family.threshold = S.family.threshold

/-- Restrict a transported certified family using the independently
restricted state of each of its histories and the same source histories.
Source: 03-separation.tex:91–112,142–147,191–204; 04-calculus.tex:46–77,95–122. -/
theorem selectedStartRestrictions_of_retainedCertificate
    {Out : PacketCore Tag F n b} {basePlan : ∀ R, PlannedPacketRequest C R}
    {outPlan : ∀ R, PlannedPacketRequest Out R}
    {V₀ : PacketAvailability C basePlan} {V : PacketAvailability Out outPlan}
    {rate : ℝ} {growth : PacketRequest m n k b → ℝ}
    (certified : ∀ R, SelectedHistoryFamily V rate R → Prop)
    (labelGrowth : ∀ R S, certified R S → S.LabelGrowth growth)
    (base : V.History → V₀.History)
    (certificates : ∀ R (S T : SelectedHistoryFamily V rate R), certified R S →
      (∀ i, base (T.history i) = base (S.history i)) → T.family.threshold = S.family.threshold →
      T.LabelGrowth growth → certified R T)
    (restrict : ∀ (h : V.History) {s a : ℝ}
      (Q : PacketFamilyStartRestriction (V.state h).family (V.state h).evaluation (V.state h).bounds
        (fun _ => s) (fun _ => a)),
      ((V.state h).family.test ()).geometry.commonStart ≤ s →
      ((V.state h).family.test ()).workingAnchor ≤ a →
      ∃ h' : V.History,
        V.state h' = ⟨(V.state h).request, Q.controlled.family, Q.evaluation, Q.differentiated.bounds⟩ ∧
          base h' = base h) : SelectedStartRestrictions V rate certified := by
  intro R S start anchor cert laterStart laterAnchor backstep
  obtain ⟨Q⟩ := packet_start_restriction_proof Out R ℕ S.family S.evaluation S.bounds
    start anchor laterStart laterAnchor backstep
  have stateStart (i : ℕ) : ((V.state (S.history i)).family.test ()).geometry.commonStart ≤ start i :=
    (history_cut_controls (S.request i) (S.tests i)).1.le.trans (laterStart i)
  have stateAnchor (i : ℕ) : ((V.state (S.history i)).family.test ()).workingAnchor ≤ anchor i :=
    (history_cut_controls (S.request i) (S.tests i)).2.le.trans (laterAnchor i)
  have cut (i : ℕ) : Nonempty (PacketFamilyStartRestriction (V.state (S.history i)).family
      (V.state (S.history i)).evaluation (V.state (S.history i)).bounds
      (fun _ => start i) (fun _ => anchor i)) :=
    packet_start_restriction_proof Out (V.state (S.history i)).request Unit
      (V.state (S.history i)).family (V.state (S.history i)).evaluation (V.state (S.history i)).bounds
      (fun _ => start i) (fun _ => anchor i) (fun _ => stateStart i) (fun _ => stateAnchor i)
      (fun _ => by rw [S.request i]; exact backstep i)
  choose restricted states projected using fun i => restrict (S.history i) (cut i).some (stateStart i) (stateAnchor i)
  have requests (i : ℕ) : (V.state (restricted i)).request = R := by
    rw [states i]
    exact S.request i
  have tests (i : ℕ) : HEq ((V.state (restricted i)).family.test ()) (Q.controlled.family.test i) := by
    rw [states i]
    exact history_cut_test (S.request i) (S.tests i) ((cut i).some.controlled.tests ()) (Q.controlled.tests i)
  have lifts (i : ℕ) : ((V.state (restricted i)).evaluation ()).lift = (Q.evaluation i).lift := by
    rw [states i]
    exact ((cut i).some.agreement ()).lifts.trans ((S.lifts i).trans (Q.agreement i).lifts.symm)
  let moved := restrictedFamily S Q laterStart laterAnchor backstep restricted requests tests lifts
  have movedCert : certified R moved :=
    certificates R S moved cert projected Q.controlled.threshold
      (fun L supports => Q.growth L _ (labelGrowth R S cert L supports))
  exact ⟨moved, movedCert, Q.controlled.tests, fun i => (Q.agreement i).lifts, Q.controlled.threshold⟩

/-- The selected start restrictions serve the installed forward production. -/
theorem certifiedStartRestrictions_of_retainedCertificate
    {Out : PacketCore Tag F n b} {basePlan : ∀ R, PlannedPacketRequest C R}
    {outPlan : ∀ R, PlannedPacketRequest Out R}
    {V₀ : PacketAvailability C basePlan} {V : PacketAvailability Out outPlan}
    (U : UniformForwardAnchorProduction Out outPlan V) (base : V.History → V₀.History)
    (certificates : ∀ R (S T : SelectedHistoryFamily V U.rateConstant R), U.certified R S →
      (∀ i, base (T.history i) = base (S.history i)) → T.family.threshold = S.family.threshold →
      T.LabelGrowth U.growthBound → U.certified R T)
    (restrict : ∀ (h : V.History) {s a : ℝ}
      (Q : PacketFamilyStartRestriction (V.state h).family (V.state h).evaluation (V.state h).bounds
        (fun _ => s) (fun _ => a)),
      ((V.state h).family.test ()).geometry.commonStart ≤ s →
      ((V.state h).family.test ()).workingAnchor ≤ a →
      ∃ h' : V.History,
        V.state h' = ⟨(V.state h).request, Q.controlled.family, Q.evaluation, Q.differentiated.bounds⟩ ∧
          base h' = base h) : CertifiedFamilyStartRestrictions U :=
  selectedStartRestrictions_of_retainedCertificate U.certified U.certified_growth base certificates restrict

/-- Restrict the output starts while retaining the original native family
and its actual cofinal indices.
Source: 03-separation.tex:91–112,142–147,191–204; 04-calculus.tex:46–77,95–122. -/
theorem certifiedStartRestrictions_of_cofinalTransport
    {Out : PacketCore Tag F n b} {basePlan : ∀ R, PlannedPacketRequest C R}
    {outPlan : ∀ R, PlannedPacketRequest Out R}
    {V₀ : PacketAvailability C basePlan} {V : PacketAvailability Out outPlan}
    (B : UniformForwardAnchorProduction C basePlan V₀)
    (U : UniformForwardAnchorProduction Out outPlan V) (base : V.History → V₀.History)
    (certificates : ∀ R S, U.certified R S ↔ B.CofinalTransportCertificate base S U.growthBound)
    (restrict : ∀ (h : V.History) {s a : ℝ}
      (Q : PacketFamilyStartRestriction (V.state h).family (V.state h).evaluation (V.state h).bounds
        (fun _ => s) (fun _ => a)),
      ((V.state h).family.test ()).geometry.commonStart ≤ s →
      ((V.state h).family.test ()).workingAnchor ≤ a →
      ∃ h' : V.History,
        V.state h' = ⟨(V.state h).request, Q.controlled.family, Q.evaluation, Q.differentiated.bounds⟩ ∧
          base h' = base h) : CertifiedFamilyStartRestrictions U := by
  apply certifiedStartRestrictions_of_retainedCertificate U base _ restrict
  intro R S T certificate projected threshold growth
  apply (certificates R T).mpr
  exact UniformForwardAnchorProduction.CofinalTransportCertificate.of_projected_threshold B base
    ((certificates R S).mp certificate) projected threshold growth

#print axioms selectedStartRestrictions_of_retainedCertificate
#print axioms certifiedStartRestrictions_of_cofinalTransport
end Hilbert16.CleanRoom.JointGrowth
