import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmission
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

end Output

end Hilbert16.CleanRoom.PositiveAnalytic
