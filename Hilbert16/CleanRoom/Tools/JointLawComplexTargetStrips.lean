import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawEarlyTargetStrips
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Original
/-! # Strip tests through the ordinary values of a family at points of its rooms

A family with common Taylor control of its ordinary tests is read at points of its rooms of small height by strip tests:
each strip test takes the ordinary value of its member at the point and has the real jets of the member at the column of
the point, below the order of the control. The ordinary room, the least step back and the least height are fixed with the
family, before the points; the tests start as far before the points as asked. They keep every
real affine equation of the ordinary values of their members. Source: `04-calculus.tex:46–57,663–713,729–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Metric Hilbert16.Blueprint
open Hilbert16.InversePackets.DatumEstimates (interpolationRealForm interpolationComplexForm
  interpolationComplexForm_real interpolation_sourceJet_kernel)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The real jets of the ordinary input of a member at a column, as real vectors. -/
def ordinaryJetVector (A : ControlledPacketTests F b R ι) (i : ι) (u : ℝ) (e : ℕ) : Space n :=
  fun j => iteratedDeriv e (fun s => (A.test i).ordinary.real_reference s j) u

theorem ordinaryJetVector_jet (A : ControlledPacketTests F b R ι) (i : ι) (u : ℝ) (e : ℕ) (j : Fin n) :
    (ordinaryJetVector A i u e j : ℂ) = realJet e (fun s => ((A.test i).ordinary.real_reference s j : ℂ)) u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal]
  rfl

/-- A real point of the first room of a member lies in the domain of its ordinary test. -/
theorem real_mem_ordinaryDomain (A : ControlledPacketTests F b R ι) (i : ι) {u : ℝ}
    (started : (A.test i).geometry.commonStart < u) : (u : ℂ) ∈ (A.test i).ordinary.domain := by
  have first : (⟨0, (A.test i).path.smallestNode.pos⟩ : Fin m).val = 0 := rfl
  have here := (A.test i).geometry.root_ray _ first true u (by rw [(A.test i).geometry.common_start]; exact started)
  exact ((A.test i).room_ordinary_range here).1

/-- The column of a room point lies after the start of the rooms and after the forward start of the member. -/
theorem room_point_columns (A : ControlledPacketTests F b R ι) (i : ι) {sign : Bool} {j : Fin m} {z : ℂ}
    (here : z ∈ ((A.test i).geometry.room sign j).domain) :
    (A.test i).geometry.commonStart < z.re ∧ (A.test i).workingAnchor - R.backstep ≤ z.re := by
  refine ⟨?_, (A.test i).cut_le_re_of_mem_room here⟩
  have h := here.1
  rwa [(A.test i).geometry.common_start] at h

/-- The ordinary values of a Taylor-controlled family at points of its rooms of small height, with real inputs in the smaller
part of an ordinary room, are taken by strip tests with values in the larger part, with the real jets of the members at the
columns of the points, and with the real affine equations of their members. When the real jets of positive order of the
members at the points, through the order of the control, are at most one vanishing modulus, and the heights at most
another, the strips are slow after every start, and the derivative of each is at most one vanishing modulus at the
column of its point.
Source: `04-calculus.tex:46–57,660–664,663–713,729–786`. -/
theorem controlledFamily_targetStrips_afterAt (A : ControlledPacketTests F b R ι) {M : ℕ}
    (H : OrdinaryTaylorControl A M) (two : 2 ≤ M) (room : OrdinaryRoom n b) :
    ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
      ∀ (κ : Type) (shift : κ → ℝ), (∀ a, 0 ≤ shift a) → ∀ (member : κ → ι) (point : κ → ℂ) (sign : κ → Bool)
        (band : κ → Fin m),
        (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) →
        (∀ a, point a ∈ ((A.test (member a)).geometry.room (sign a) (band a)).domain) →
        (∀ a, complexify ((A.test (member a)).ordinary.real_reference (point a).re) ∈ room.smaller) →
        ∃ O : StripTests n b κ, O.width = back ∧
          (∀ a, MapsTo (O.value a) (interpolationStrip O.width) room.larger) ∧
          (∀ a, point a ∈ interpolationStrip O.width ∧
            O.value a (point a) = (A.test (member a)).ordinary.value (point a)) ∧
          (∀ a e, e ≤ M - 2 → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re =
            realJet e (fun s => ((A.test (member a)).ordinary.real_reference s j : ℂ)) (point a).re) ∧
          (∀ a, O.start a = (point a).re - back - shift a) ∧
          (∀ a (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test (member a)).ordinary.value z)) →
            ∀ z, OrdinaryConstraint b M (O.value a z)) ∧
          (ShiftReach (fun a => (point a).re) shift (fun a => (A.test (member a)).path.anchor) →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - (A.test (member a)).path.anchor| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re) →
            O.SlowAbout (fun a => (A.test (member a)).path.anchor) O.start) ∧
          (∀ μ : VanishingModulus, (∀ a j e, 0 < e → e ≤ M →
              ‖realJet e (fun v => ((A.test (member a)).ordinary.real_reference v j : ℂ)) (point a).re‖ ≤
                μ.value (point a).re) →
            (∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re) →
            (∀ start : κ → ℝ, O.SlowAfter start) ∧ ∃ slope : VanishingModulus, ∀ a z,
              z ∈ interpolationStrip O.width → ‖deriv (O.value a) z‖ ≤ slope.value (point a).re) := by
  obtain ⟨back, least, backPos, backLe, leastPos, make⟩ := exists_targetStrips_room_after b room (M - 2) H.constant H.constant
    H.constant_positive H.constant_positive.le
  refine ⟨back, least, backPos, backLe, leastPos, ?_⟩
  intro κ shift shiftNonneg member point sign band nonreal low rooms real
  have order : M - 2 + 2 = M := Nat.sub_add_cancel two
  have columns (a : κ) := room_point_columns A (member a) (rooms a)
  have domain (a : κ) : ((point a).re : ℂ) ∈ (A.test (member a)).ordinary.domain :=
    real_mem_ordinaryDomain A (member a) (columns a).1
  let v (a : κ) (e : ℕ) : Space n := ordinaryJetVector A (member a) (point a).re e
  have zero (a : κ) : complexify (v a 0) ∈ room.smaller := by
    change complexify (fun j => iteratedDeriv 0 (fun s => (A.test (member a)).ordinary.real_reference s j) (point a).re) ∈
      room.smaller
    simpa only [iteratedDeriv_zero] using real a
  have bounded (a : κ) (e : ℕ) (_ : 0 < e) (high : e ≤ M - 2 + 2) : ‖v a e‖ ≤ H.constant := by
    refine (pi_norm_le_iff_of_nonneg H.constant_positive.le).mpr fun j => ?_
    have h := H.real_jet_bound (member a) j e (order ▸ high) (point a).re (domain a) (columns a).2
    rw [← ordinaryJetVector_jet] at h
    rwa [Complex.norm_real] at h
  have target (a : κ) : ‖(A.test (member a)).ordinary.value (point a) - (fun j => ∑ l ∈ Finset.range (M - 2 + 2 + 1),
      (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
        H.constant * |(point a).im| ^ (M - 2 + 3) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg H.constant_positive.le (pow_nonneg (abs_nonneg _) _))).mpr fun j => ?_
    have form : ((point a).re : ℂ) + Complex.I * ((point a).im : ℂ) = point a := by
      rw [mul_comm]; exact Complex.re_add_im (point a)
    have h := H.comparison (member a) (sign a) (band a) j (point a).re (point a).im
      (by rw [form]; exact rooms a) (columns a).2
    rw [form] at h
    have power : M - 2 + 3 = M + 1 := by omega
    rw [power]
    refine le_of_eq_of_le ?_ h
    simp only [Pi.sub_apply, realTaylor, order]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ordinaryJetVector_jet]
  obtain ⟨O, width, range, hits, jets, start, affine, slow, slowAfter⟩ := make κ shift shiftNonneg point v
    (fun _ => (A.test (member _)).ordinary.value _) nonreal low zero bounded target
  refine ⟨O, width, range, fun a => (hits a), fun a e small j => ?_, start, fun a d M held z q => ?_, fun reaches heights => ?_,
    fun μ small heights => ?_⟩
  · rw [jets a e small j, ordinaryJetVector_jet]
  · have row (x : ComplexSpace n) : interpolationComplexForm (M q) x = (interpolationRealForm (M q) b : ℂ) ↔
        ∑ i, (M q i : ℂ) * (x i - (b i : ℂ)) = 0 := by
      rw [← sub_eq_zero]
      simp [interpolationComplexForm, interpolationRealForm, mul_sub, Finset.sum_sub_distrib]
    have path (z : ℂ) := (row _).mpr (held z q)
    refine (row _).mp (affine a (M q) ?_ (fun e positive _ =>
      interpolation_sourceJet_kernel _ (M q) path _ (domain a) positive) (path _) z)
    have h := path ((point a).re : ℂ)
    rw [(A.test (member a)).ordinary.real_agreement _ (domain a), interpolationComplexForm_real] at h
    change interpolationRealForm (M q) (fun j => iteratedDeriv 0 (fun s => (A.test (member a)).ordinary.real_reference s j)
      (point a).re) = _
    simp only [iteratedDeriv_zero]
    exact_mod_cast h
  · refine slow _ reaches fun L => ?_
    obtain ⟨height, readHeight⟩ := heights L
    let modulus : VanishingModulus := {
      value := fun u => height.value u + (H.smallJets L).value u
      nonnegative := fun u => add_nonneg (height.nonnegative u) ((H.smallJets L).nonnegative u)
      tends_zero := by simpa using height.tends_zero.add (H.smallJets L).tends_zero }
    refine ⟨modulus, fun a window => ⟨(readHeight a window).trans (le_add_of_nonneg_right ((H.smallJets L).nonnegative _)),
      fun e positive high => ?_⟩⟩
    refine (pi_norm_le_iff_of_nonneg (modulus.nonnegative _)).mpr fun j => ?_
    have h := H.positive_jet_small L (member a) j e positive (order ▸ high) (point a).re (domain a) (columns a).2 window
    rw [← ordinaryJetVector_jet, Complex.norm_real] at h
    exact h.trans (le_add_of_nonneg_left (height.nonnegative _))
  · obtain ⟨height, readHeight⟩ := heights
    let modulus : VanishingModulus := {
      value := fun u => height.value u + μ.value u
      nonnegative := fun u => add_nonneg (height.nonnegative u) (μ.nonnegative u)
      tends_zero := by simpa using height.tends_zero.add μ.tends_zero }
    refine slowAfter ⟨modulus, fun a => ⟨(readHeight a).trans (le_add_of_nonneg_right (μ.nonnegative _)),
      fun e positive high => ?_⟩⟩
    refine (pi_norm_le_iff_of_nonneg (modulus.nonnegative _)).mpr fun j => ?_
    have h := small a j e positive (by omega)
    rw [← ordinaryJetVector_jet, Complex.norm_real] at h
    exact h.trans (le_add_of_nonneg_left (height.nonnegative _))

/-- The strips of `controlledFamily_targetStrips_afterAt` on a family slow on its whole forward range through the order of
the control. Source: `04-calculus.tex:46–57,660–664,663–713,729–786`. -/
theorem controlledFamily_targetStrips_after (A : ControlledPacketTests F b R ι) {M : ℕ}
    (H : OrdinaryTaylorControl A M) (two : 2 ≤ M) (room : OrdinaryRoom n b) :
    ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
      ∀ (κ : Type) (shift : κ → ℝ), (∀ a, 0 ≤ shift a) → ∀ (member : κ → ι) (point : κ → ℂ) (sign : κ → Bool)
        (band : κ → Fin m),
        (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) →
        (∀ a, point a ∈ ((A.test (member a)).geometry.room (sign a) (band a)).domain) →
        (∀ a, complexify ((A.test (member a)).ordinary.real_reference (point a).re) ∈ room.smaller) →
        ∃ O : StripTests n b κ, O.width = back ∧
          (∀ a, MapsTo (O.value a) (interpolationStrip O.width) room.larger) ∧
          (∀ a, point a ∈ interpolationStrip O.width ∧
            O.value a (point a) = (A.test (member a)).ordinary.value (point a)) ∧
          (∀ a e, e ≤ M - 2 → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re =
            realJet e (fun s => ((A.test (member a)).ordinary.real_reference s j : ℂ)) (point a).re) ∧
          (∀ a, O.start a = (point a).re - back - shift a) ∧
          (∀ a (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test (member a)).ordinary.value z)) →
            ∀ z, OrdinaryConstraint b M (O.value a z)) ∧
          (ShiftReach (fun a => (point a).re) shift (fun a => (A.test (member a)).path.anchor) →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - (A.test (member a)).path.anchor| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re) →
            O.SlowAbout (fun a => (A.test (member a)).path.anchor) O.start) ∧
          (SlowForward A → M ≤ R.taylorOrder →
            (∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re) →
            (∀ start : κ → ℝ, O.SlowAfter start) ∧ ∃ slope : VanishingModulus, ∀ a z,
              z ∈ interpolationStrip O.width → ‖deriv (O.value a) z‖ ≤ slope.value (point a).re) := by
  obtain ⟨back, least, backPos, backLe, leastPos, make⟩ := controlledFamily_targetStrips_afterAt A H two room
  refine ⟨back, least, backPos, backLe, leastPos,
    fun κ shift shiftNonneg member point sign band nonreal low rooms real => ?_⟩
  obtain ⟨O, width, range, hits, jets, start, affine, about, after⟩ :=
    make κ shift shiftNonneg member point sign band nonreal low rooms real
  refine ⟨O, width, range, hits, jets, start, affine, about, fun forward taylor heights => ?_⟩
  obtain ⟨μ, small⟩ := forward
  exact after μ (fun a j e positive high => small (member a) j e positive (high.trans taylor) (point a).re
    (room_point_columns A (member a) (rooms a)).2) heights

/-- The ordinary values of a Taylor-controlled family at points of its rooms of small height, with real inputs in the smaller
part of an ordinary room, are taken by strip tests with values in the larger part, with the real jets of the members at the
columns of the points, and with the real affine equations of their members.
Source: `04-calculus.tex:46–57,663–713,729–786`. -/
theorem controlledFamily_targetStrips (A : ControlledPacketTests F b R ι) {M : ℕ}
    (H : OrdinaryTaylorControl A M) (two : 2 ≤ M) (room : OrdinaryRoom n b) :
    ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
      ∀ (κ : Type) (shift : κ → ℝ), (∀ a, 0 ≤ shift a) → ∀ (member : κ → ι) (point : κ → ℂ) (sign : κ → Bool)
        (band : κ → Fin m),
        (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) →
        (∀ a, point a ∈ ((A.test (member a)).geometry.room (sign a) (band a)).domain) →
        (∀ a, complexify ((A.test (member a)).ordinary.real_reference (point a).re) ∈ room.smaller) →
        ∃ O : StripTests n b κ, O.width = back ∧
          (∀ a, MapsTo (O.value a) (interpolationStrip O.width) room.larger) ∧
          (∀ a, point a ∈ interpolationStrip O.width ∧
            O.value a (point a) = (A.test (member a)).ordinary.value (point a)) ∧
          (∀ a e, e ≤ M - 2 → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re =
            realJet e (fun s => ((A.test (member a)).ordinary.real_reference s j : ℂ)) (point a).re) ∧
          (∀ a, O.start a = (point a).re - back - shift a) ∧
          (∀ a (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test (member a)).ordinary.value z)) →
            ∀ z, OrdinaryConstraint b M (O.value a z)) ∧
          (ShiftReach (fun a => (point a).re) shift (fun a => (A.test (member a)).path.anchor) →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - (A.test (member a)).path.anchor| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re) →
            O.SlowAbout (fun a => (A.test (member a)).path.anchor) O.start) := by
  obtain ⟨back, least, backPos, backLe, leastPos, make⟩ := controlledFamily_targetStrips_after A H two room
  refine ⟨back, least, backPos, backLe, leastPos, fun κ shift shiftNonneg member point sign band nonreal low rooms real => ?_⟩
  obtain ⟨O, width, range, hits, jets, start, affine, slow, -⟩ :=
    make κ shift shiftNonneg member point sign band nonreal low rooms real
  exact ⟨O, width, range, hits, jets, start, affine, slow⟩

#print axioms controlledFamily_targetStrips_afterAt
#print axioms controlledFamily_targetStrips_after
#print axioms controlledFamily_targetStrips

end Hilbert16.CleanRoom.JointGrowth
