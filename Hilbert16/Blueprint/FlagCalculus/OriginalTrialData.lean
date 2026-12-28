import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Actual trial interpolation data from the original ordinary tests -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The prescribed jets are derivatives of the ORIGINAL real ordinary
input, with no solved branch or interpolant as input.
Source: 04-calculus.tex:695–711. -/
def OrdinaryTest.sourceJet {n N : ℕ} {b : Space n} (T : OrdinaryTest n b N)
    (a : ℕ) (u : ℝ) : Space n := fun j =>
  iteratedDeriv a (fun v => T.real_reference v j) u

theorem OrdinaryTest.sourceJet_complex {n N : ℕ} {b : Space n}
    (T : OrdinaryTest n b N) (a : ℕ) (u : ℝ) (j : Fin n) :
    (T.sourceJet a u j : ℂ) = realJet a (fun v => (T.real_reference v j : ℂ)) u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal]
  rfl

/-- An actual original complex value and its Taylor bound produce every
field of the interpolation datum. The coordinatewise common error constant
also bounds the whole finite tuple in its usual supremum norm.
Source: 04-calculus.tex:695–711,751–786. -/
def originalTrialDatum {n N : ℕ} {b : Space n}
    (Q : OrdinaryInterpolationRequest n b) (T : OrdinaryTest n b N) (z : ℂ)
    (height : z.im ≠ 0)
    (room : (fun j => (T.real_reference z.re j : ℂ)) ∈ Q.room.smaller)
    (remainder : ∀ j, ‖T.value z j - realTaylor Q.matchOrder
      (fun v => (T.real_reference v j : ℂ)) z.re z.im‖ ≤
        Q.targetError * |z.im| ^ Q.errorOrder) : OrdinaryInterpolationDatum Q where
  anchor := z.re
  height := z.im
  height_ne := height
  jet := fun a => T.sourceJet a z.re
  value_room := by
    simpa only [OrdinaryTest.sourceJet, iteratedDeriv_zero] using room
  target := T.value z
  target_error := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg Q.targetError_nonnegative (pow_nonneg (abs_nonneg z.im) _))).mpr
    intro j
    simpa only [Pi.sub_apply, OrdinaryTest.sourceJet, realTaylor,
      Hilbert16.ImplicitRoots.realJet_ofReal] using remainder j

@[simp] theorem originalTrialDatum_point {n N : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {T : OrdinaryTest n b N} {z : ℂ}
    {height room remainder} :
    interpolationPoint (originalTrialDatum Q T z height room remainder) = z := by
  apply Complex.ext <;> simp [interpolationPoint, originalTrialDatum]

/-- The selected actual interpolant preserves the old complex input and
all finite identifying real jets; equality concerns the ORIGINAL test.
Source: 04-calculus.tex:663–671,695–711,927–939. -/
theorem LowerJetInterpolant.original_equivalent {n N : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {T : OrdinaryTest n b N} {z : ℂ}
    {height room remainder c c₀ C}
    (I : LowerJetInterpolant Q (originalTrialDatum Q T z height room remainder) c c₀ C) :
    OrdinaryTestsJetEquivalentAt Q.lowerOrder I.test T z := by
  have heq := I.ordinary_equivalent T (by rw [originalTrialDatum_point]; rfl)
    (fun a ha j => T.sourceJet_complex a z.re j)
  simpa only [originalTrialDatum_point] using heq

/-- The old family's finite Taylor controls fix one interpolation request
BEFORE samples: matching M jets gives error M+1, strictly above the finite
identifying order plus two. Source: 04-calculus.tex:695–711,751–786. -/
def sourceTrialRequest {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (H : OrdinaryTaylorControl A R.taylorOrder) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (width : ℝ) (positive : 0 < width) : OrdinaryInterpolationRequest n b where
  room := room
  lowerOrder := lower
  matchOrder := R.taylorOrder
  errorOrder := R.taylorOrder + 1
  derivativeOrder := derivatives
  error_margin := by omega
  matched_remainder := le_rfl
  width := width
  width_positive := positive
  backstep := R.backstep
  backstep_nonnegative := R.backstep_nonnegative
  targetError := H.constant
  targetError_nonnegative := H.constant_positive.le

/-- The common original Taylor estimate supplies the actual trial datum
at every admitted nonreal sample. No new root, interpolant, packet
capability or trial-germ output is assumed.
Source: 04-calculus.tex:695–711,795–855. -/
def originalControlledTrialDatum {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (H : OrdinaryTaylorControl A R.taylorOrder) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (width : ℝ) (positive : 0 < width)
    (i : ι) (z : ℂ) (height : z.im ≠ 0)
    (ordinary_room : (fun j => ((A.test i).ordinary.real_reference z.re j : ℂ)) ∈ room.smaller)
    (sign : Bool) (band : Fin m) (angular_room : z ∈ ((A.test i).geometry.room sign band).domain)
    (forward : (A.test i).workingAnchor - R.backstep ≤ z.re) :
    OrdinaryInterpolationDatum (sourceTrialRequest H room lower order derivatives width positive) :=
  originalTrialDatum _ (A.test i).ordinary z height ordinary_room (by
    intro j
    have hz : (z.re : ℂ) + Complex.I * z.im = z := by
      apply Complex.ext <;> simp
    have h := H.comparison i sign band j z.re z.im (by rwa [hz]) forward
    simpa only [hz, sourceTrialRequest] using h)

#print axioms OrdinaryTest.sourceJet_complex
#print axioms originalTrialDatum
#print axioms LowerJetInterpolant.original_equivalent
#print axioms sourceTrialRequest
#print axioms originalControlledTrialDatum

end Hilbert16.Blueprint
