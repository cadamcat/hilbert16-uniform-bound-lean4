import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SchurColumn
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CalibrationControl
import Hilbert16.CleanRoom.Tools.PromotionComparableBounds
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The lift of a calibrated member with no consumed records

With no old records, the inverse-record component in the Schur
estimate vanishes for every precision. The actual center profile
supplies the inverse bound at the transverse scale. Source:
`05-elimination.tex:233–249,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e 0}
  (R : LiftRequest X I L)

/-- The selected inverse has no old records to vary in the residual
direction. The same inverse ball pays every requested precision. -/
theorem schur_of_no_records {powers : Powers} {order : ℕ}
    (bounds : L.Bounds R.referenceTransverse order powers none)
    (positive : ∀ᶠ a in atTop, 0 < R.referenceTransverse a) :
    ∀ precision, R.SchurAt powers order precision := by
  intro precision
  cases mode : R.mode with
  | thickness => simp only [SchurAt,mode]
  | promotion d c p ξ =>
    rw [SchurAt,mode]
    obtain ⟨_,r₀,r₁,K,_,hr₀,hr₁,hK,all⟩ := bounds
    refine ⟨r₀,r₁,K,hr₀,hr₁,hK,?_⟩
    filter_upwards [all,positive] with a ha hp
    obtain ⟨_,_,_,_,_,inv,_⟩ := ha
    refine ⟨inv,fun y _ => ?_⟩
    have zero : L.inverseRecords a inv.inverse y (Pi.single ξ 1) = 0 := by
      funext i
      exact i.elim0
    rw [zero,norm_zero]
    exact mul_nonneg hK.le (pow_nonneg hp.le _)

/-- A power comparison transfers a selected inverse ball and the
actual paid factors to the transverse scale. -/
theorem moderate_schur_of_bounds_no_records {order power : ℕ} {σ : ℕ → ℝ} {powers : Powers}
    (regular : L.Regular) (bounds : L.Bounds σ (max order 2+1) powers none)
    (inventory : ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun t => J.field.scale (R.hit t)) σ)
    (comparison : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < σ a ∧ R.referenceTransverse a^power ≤ σ a) :
    R.Moderate (powers.weakenWidth power) order ∧
      ∀ precision, R.SchurAt (powers.weakenWidth power) (max order 2+1) precision := by
  have bounds := bounds.weakenWidth comparison
  refine ⟨⟨regular,bounds,?_⟩, R.schur_of_no_records bounds (comparison.mono fun _ h => h.1)⟩
  intro γ used
  obtain ⟨N,old⟩ := inventory γ used
  refine ⟨power*N,?_⟩
  filter_upwards [old,comparison] with a ha cmp
  have pay := pow_le_pow_left₀ (pow_pos cmp.1 power).le cmp.2.2.2 N
  rw [← pow_mul] at pay
  exact ⟨pay.trans ha.1,pay.trans ha.2⟩

/-- A power comparison of the actual center and transverse scales
pays the moderate lift and every Schur precision from one fixed
regular profile. -/
theorem moderate_schur_no_records {profile : PrefixData J} {order power : ℕ} {ρ : ℕ → ℝ}
    (regular : L.Regular) (controlled : L.Controlled profile ρ (max order 2+1) none)
    (comparison : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < C.hitScale ρ a ∧ R.referenceTransverse a^power ≤ C.hitScale ρ a) :
    let powers := (profile.powers profile.shape.length).weakenWidth power
    R.Moderate powers order ∧ ∀ precision, R.SchurAt powers (max order 2+1) precision :=
  R.moderate_schur_of_bounds_no_records regular controlled.2.2.2.2
    (R.moderate_inventory_of_controlled controlled (comparison.mono fun _ h => h.2.2.1.le)) comparison

/-- Exact signed calibration supplies both the limiting ratio and
all requested accuracy inequalities. -/
theorem calibrated_promotion_of_exact {ℓ d : ℕ} {c : Space ℓ} {p : Promotion ℓ I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c p ξ)
    (equal : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * R.hitScale a)
    (positive : ∀ᶠ a in atTop, 0 < R.hitScale a) :
    R.Calibrated ∧ ∀ accuracy, R.CalibratedAt accuracy := by
  refine ⟨?_,fun a => CalibrationHit.promotion_calibratedAt_of_exact R mode equal
    (positive.mono fun _ hp => hp.le) a⟩
  rw [Calibrated,mode]
  apply tendsto_const_nhds.congr'
  filter_upwards [equal,positive] with a ha hp
  rw [ha,mul_div_cancel_right₀ _ hp.ne']

#print axioms schur_of_no_records
#print axioms moderate_schur_of_bounds_no_records
#print axioms moderate_schur_no_records
#print axioms calibrated_promotion_of_exact

end Hilbert16.CleanRoom.LiftRequest
