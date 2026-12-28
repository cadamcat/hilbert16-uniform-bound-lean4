import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite quantitative class before the angular choice -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

/-- The common numerical controls of a class of reference families.
Only the angles are chosen separately. The side weight and full
backstep of the admitted family are bounded. The moduli of small
jets apply on the fixed windows about moving anchors.
Source: `03-separation.tex:91–112,174–205,1335–1354`;
`04-calculus.tex:46–77,407–429`; `08-mixed.tex:1428–1437`. -/
structure ScheduledFamilyBounds (m : ℕ) where
  common : ℝ
  polylog : ℕ
  buffer : ℕ
  start : ℝ
  anchor : ℝ
  threshold : RateThreshold m
  error : VanishingModulus
  smallJets : ℝ → VanishingModulus
  cap : ℝ → ℝ
  jets : ℝ
  drift : ℝ
  taylor : ℝ
  side : ℝ
  backstep : ℝ

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

namespace ScheduledFamilyBounds

/-- Supply the angles for the hard clauses of a controlled family.
Those clauses use the small jets on windows and do not read the extra
modulus for slowness on the entire forward range. -/
def atAngles (K : ScheduledFamilyBounds m) (p : AngularParameters m) : FamilyControls m :=
  ⟨K.common, K.polylog, K.buffer, K.start, K.anchor, p, K.threshold, K.error, K.smallJets, K.cap,
    zeroModulus, K.jets, K.drift, K.taylor⟩

/-- Membership controls both the family and its ordinary Taylor
witness. The bounds apply to the actual side weight and to the
backstep of the earlier reference, including its reserve.
Source: `04-calculus.tex:46–77,223–231`. -/
def Contains (K : ScheduledFamilyBounds m) (A : ControlledPacketTests F b R ι) : Prop :=
  R.backstep ≤ K.backstep ∧ (∃ p : AngularParameters m, p.side ≤ K.side ∧ A.WithinHard (K.atAngles p)) ∧
  ∃ T : OrdinaryTaylorControl A R.taylorOrder, T.constant ≤ K.jets ∧
    ∀ L u, (T.smallJets L).value u ≤ (K.smallJets L).value u

/-- Forget the angles and retain the quantitative controls. -/
def ofControls (backstep : ℝ) (c : FamilyControls m) : ScheduledFamilyBounds m :=
  ⟨c.common, c.polylog, c.buffer, c.start, c.anchor, c.threshold, c.error, c.smallJets, c.cap,
    c.jets, c.drift, c.taylor, c.angles.side, backstep⟩

theorem contains_of_within {c : FamilyControls m} (within : A.WithinControls c) :
    (ofControls R.backstep c).Contains A :=
  ⟨le_rfl, ⟨c.angles, le_rfl, { within.hard with }⟩, within.jets⟩

theorem Contains.bounds {K : ScheduledFamilyBounds m} (within : K.Contains A) :
    R.backstep ≤ K.backstep ∧ R.minimumSideWeight ≤ K.side ∧
      ∀ i, (A.test i).geometry.sideWeight ≤ K.side := by
  obtain ⟨back, ⟨_, side, hard⟩, _⟩ := within
  exact ⟨back, hard.side.trans side, fun i => (hard.rooms i).2.1.trans_le side⟩

/-- Every angular reference family with Taylor control belongs to
some quantitative class. No whole-range slowness or restriction on
its buffer exponent is needed. -/
theorem exists_contains (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A R.taylorOrder)) :
    ∃ K : ScheduledFamilyBounds m, K.Contains A := by
  obtain ⟨c, hard⟩ := ControlledPacketTests.exists_hard angular
  obtain ⟨T⟩ := taylor
  let K := ofControls R.backstep { c with
    smallJets := fun L => addModulus (c.smallJets L) (T.smallJets L)
    jets := T.constant }
  refine ⟨K, le_rfl, ⟨c.angles, le_rfl, { hard with smallJets := ?_ }⟩, T, le_rfl, ?_⟩
  · intro L u
    exact (hard.smallJets L u).trans (le_add_of_nonneg_right ((T.smallJets L).nonnegative u))
  · intro L u
    exact le_add_of_nonneg_left ((c.smallJets L).nonnegative u)

#print axioms contains_of_within
#print axioms Contains.bounds
#print axioms exists_contains

end ScheduledFamilyBounds
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
