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
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.FlatTwoPointStrips
import Hilbert16.CleanRoom.Calculus.TwoPointStrips
import Hilbert16.CleanRoom.Calculus.WindowTargetStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawComplexTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawEarlyTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Original
/-! # Two-point strips with ordinary data controlled on anchor windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Metric Hilbert16.Blueprint
open Hilbert16.InversePackets.DatumEstimates (interpolationRealForm interpolationComplexForm
  interpolationComplexForm_real interpolation_sourceJet_kernel)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Bounded Taylor data give a strip at the target, with the original
affine constraints and small jets on the prescribed anchor windows.
Source: `04-calculus.tex:46–57,663–713,729–786`. -/
theorem controlledFamily_windowTargetStrips (A : ControlledPacketTests F b R ι) {M : ℕ}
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
          (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
            |(point a).im| ≤ modulus.value (point a).re ∧
              ∀ j e, 0 < e → e ≤ M →
                ‖realJet e (fun v => ((A.test (member a)).ordinary.real_reference v j : ℂ)) (point a).re‖ ≤
                  modulus.value (point a).re) → ∀ start : κ → ℝ, O.SlowAbout centre start) := by
  obtain ⟨back, least, backPos, backLe, leastPos, make⟩ := exists_windowTargetStrips_room b room (M - 2) H.constant H.constant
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
    simp only [Pi.sub_apply, realTaylor]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ordinaryJetVector_jet]
  obtain ⟨O, width, range, hits, jets, start, affine, slow, _⟩ :=
    make κ point v (fun a => (A.test (member a)).ordinary.value (point a)) nonreal low zero bounded target
  refine ⟨O.earlierBy shift, width, range, hits, fun a e small j => ?_,
    fun a => congrArg (· - shift a) (start a), fun a d M held z q => ?_, fun centre windows begin => ?_⟩
  · change realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = _
    rw [jets a e small j, ordinaryJetVector_jet]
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
  · refine slow centre (fun L => ?_) begin
    obtain ⟨μ, near⟩ := windows L
    refine ⟨μ, fun a closer => ⟨(near a closer).1, fun e positive high => ?_⟩⟩
    refine (pi_norm_le_iff_of_nonneg (μ.nonnegative _)).mpr fun j => ?_
    have h := (near a closer).2 j e positive (order ▸ high)
    rw [← ordinaryJetVector_jet, Complex.norm_real] at h
    exact h

/-- Two ordinary inputs and their identifying column jets are kept by
bounded strips. The small jet comparison is local to the chosen anchors.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–57,695–786`. -/
theorem controlledFamily_twoPointWindowStrips (A : ControlledPacketTests F b R ι) {M : ℕ} (H : OrdinaryTaylorControl A M)
    (N s : ℕ) (order : N + s + 3 ≤ M) (room : OrdinaryRoom n b) {sep : ℝ} (sep0 : 0 < sep) :
    ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
      ∀ (κ : Type) (shift : κ → ℝ), (∀ a, 0 ≤ shift a) → ∀ (member : κ → ι) (point second : κ → ℂ)
        (sign sign' : κ → Bool) (band band' : κ → Fin m),
        (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) →
        (∀ a, point a ∈ ((A.test (member a)).geometry.room (sign a) (band a)).domain) →
        (∀ a, (second a).re = (point a).re) → (∀ a, |(second a).im| ≤ least) →
        (∀ a, second a ∈ ((A.test (member a)).geometry.room (sign' a) (band' a)).domain) →
        (∀ a, second a = point a ∨
          ((second a).im ≠ 0 ∧ sep * |(second a).im| ^ s ≤ |(point a).im ^ 2 - (second a).im ^ 2|)) →
        (∀ a, complexify ((A.test (member a)).ordinary.real_reference (point a).re) ∈ room.smaller) →
        ∃ O : StripTests n b κ, O.width = back ∧
          (∀ a, MapsTo (O.value a) (interpolationStrip O.width) room.larger) ∧
          (∀ a, point a ∈ interpolationStrip O.width ∧
            O.value a (point a) = (A.test (member a)).ordinary.value (point a)) ∧
          (∀ a, second a ∈ interpolationStrip O.width ∧
            O.value a (second a) = (A.test (member a)).ordinary.value (second a)) ∧
          (∀ a e, e < N → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re =
            realJet e (fun s => ((A.test (member a)).ordinary.real_reference s j : ℂ)) (point a).re) ∧
          (∀ a, O.start a = (point a).re - back - shift a) ∧
          (∀ a (d : ℕ) (Mx : Fin d → Fin n → ℝ),
            (∀ z, OrdinaryConstraint b Mx ((A.test (member a)).ordinary.value z)) →
            ∀ z, OrdinaryConstraint b Mx (O.value a z)) ∧
          (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
            |(point a).im| ≤ modulus.value (point a).re ∧ |(second a).im| ≤ modulus.value (point a).re ∧
              ∀ j e, 0 < e → e ≤ M →
                ‖realJet e (fun v => ((A.test (member a)).ordinary.real_reference v j : ℂ)) (point a).re‖ ≤
                  modulus.value (point a).re) → O.SlowAbout centre O.start) := by
  have two : 2 ≤ M := by omega
  obtain ⟨back, least₀, backPos, backLe, leastPos₀, make⟩ := controlledFamily_windowTargetStrips A H two (innerRoom room)
  obtain ⟨Bs, hBs⟩ := (innerRoom room).larger_compact_closure.isBounded.exists_norm_le
  have Hc := H.constant_positive
  set K : ℝ := H.constant + (M - 2 + 1).factorial * max Bs 0 / (back / 2) ^ (M - 2 + 1) + (M + 1) * H.constant
    with hK
  have K0 : 0 ≤ K := by positivity
  set p : ℕ := M - 2 - s - N with hp
  have p0 : 0 < p := by omega
  set C : ℝ := flatConstant N * (n * (2 * K / sep)) with hC
  have C0 : 0 ≤ C := by have := flatConstant_nonneg N; positivity
  have slack0 := room.slack_positive
  set least : ℝ := min least₀ (min (back / 4) (min 1 (room.slack / 2 / (C + 1)))) with hleast
  have leastPos : 0 < least :=
    lt_min leastPos₀ (lt_min (by positivity) (lt_min one_pos (by positivity)))
  refine ⟨back, least, backPos, backLe, leastPos, fun κ shift shift0 member point second sign sign' band band'
    nonreal low rooms vertical low' rooms' cases real => ?_⟩
  have leastLe₀ : least ≤ least₀ := min_le_left _ _
  have leastBack : least ≤ back / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have leastOne : least ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have leastSlack : least ≤ room.slack / 2 / (C + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨O, width, range, hits, stripJets, start, affine, slow⟩ := make κ shift shift0 member point sign band
    nonreal (fun a => (low a).trans leastLe₀) rooms real
  have narrow : O.width ≤ 1 := width ▸ backLe
  set u : κ → ℝ := fun a => (point a).re with hu
  set h : κ → ℝ := fun a => (point a).im with hh
  set h' : κ → ℝ := fun a => (second a).im with hh'
  set target : κ → ComplexSpace n := fun a => (A.test (member a)).ordinary.value (second a) with htarget
  have pointEq (a : κ) : point a = (u a : ℂ) + Complex.I * h a := by
    apply Complex.ext <;> simp [u, h]
  have secondEq (a : κ) : second a = (u a : ℂ) + Complex.I * h' a := by
    apply Complex.ext <;> simp [u, h', vertical a]
  have Bsbound (a : κ) : ∀ z ∈ interpolationStrip O.width, ‖O.value a z‖ ≤ max Bs 0 := fun z hz =>
    (hBs _ (subset_closure (range a hz))).trans (le_max_left _ _)
  have defect (a : κ) (j : Fin n) : ‖secondDefect O u h' target a j‖ ≤ K * |h' a| ^ (p + N + s + 1) := by
    have columns := room_point_columns A (member a) (rooms' a)
    rw [vertical a] at columns
    have dom : ((u a : ℝ) : ℂ) ∈ (A.test (member a)).ordinary.domain :=
      real_mem_ordinaryDomain A (member a) columns.1
    have forward : (A.test (member a)).workingAnchor - R.backstep ≤ u a := columns.2
    have hf := H.comparison (member a) (sign' a) (band' a) j (u a) (h' a) (by rw [← secondEq a]; exact rooms' a)
      forward
    have near : |h' a| ≤ O.width / 4 := by rw [width]; exact (low' a).trans leastBack
    have main := norm_sub_strip_le O a j (fun w => ((A.test (member a)).ordinary.real_reference w j : ℂ))
      (J := M - 2) (M := M) (by omega) ((low' a).trans leastOne) near Hc.le (Bsbound a)
      (fun e he => stripJets a e he j) (fun e he => H.real_jet_bound (member a) j e he (u a) dom forward) hf
    rw [width] at main
    have exps : p + N + s + 1 = M - 2 + 1 := by omega
    rw [exps]
    unfold secondDefect
    simp only [Pi.sub_apply, htarget]
    rw [secondEq a]
    exact main
  have casesF (a : κ) : (sep * |h' a| ^ s ≤ |h a ^ 2 - h' a ^ 2| ∧ h' a ≠ 0 ∧
      ∀ j, ‖secondDefect O u h' target a j‖ ≤ K * |h' a| ^ (p + N + s + 1)) ∨
      (h' a = h a ∧ target a = O.value a (u a + Complex.I * h a)) := by
    rcases cases a with same | ⟨off, apart⟩
    · refine Or.inr ⟨by simp only [h', h, same], ?_⟩
      simp only [htarget]
      rw [same, ← pointEq a]
      exact (hits a).2.symm
    · exact Or.inl ⟨apart, off, defect a⟩
  obtain ⟨ψ, centre, sizeLe, first, secondV, jets, constraint, slowψ⟩ := flatPointStrips_slow O narrow N p0 u h h'
    target (fun a => (low a).trans leastOne) (fun a => (low' a).trans leastOne) sep0 K0 casesF
  refine ⟨correctedStrips O ψ narrow, width, fun a z hz => ?_, fun a => ⟨(hits a).1, ?_⟩, fun a => ⟨?_, ?_⟩,
    fun a e he j => ?_, start, fun a d Mx held => constraint d Mx a (affine a d Mx held) (held (second a)),
    fun centre windows => ?_⟩
  · -- the corrected values stay in the room
    have hz' : z ∈ interpolationStrip O.width := hz
    have im : |z.im| < O.width := hz'
    obtain ⟨y, hy, close⟩ := mem_thickening_iff.mp (range a hz')
    have small : ‖ψ.value a z‖ ≤ room.slack / 2 := by
      refine (ψ.norm_value_le a (by linarith)).trans ((sizeLe a).trans ?_)
      have powLe : |h' a| ^ p ≤ least :=
        (pow_le_of_le_one (abs_nonneg _) ((low' a).trans leastOne) p0.ne').trans (low' a)
      have eq : flatConstant N * (n * (2 * K / sep * |h' a| ^ p)) = C * |h' a| ^ p := by rw [hC]; ring
      rw [eq]
      calc C * |h' a| ^ p ≤ C * (room.slack / 2 / (C + 1)) :=
            mul_le_mul_of_nonneg_left (powLe.trans leastSlack) C0
        _ ≤ room.slack / 2 := by
            rw [mul_div_assoc']
            rw [div_le_iff₀ (by linarith)]
            nlinarith
    refine room.slack_ball y hy (mem_ball.mpr ?_)
    rw [correctedStrips_value]
    calc dist (O.value a z + ψ.value a z) y ≤ dist (O.value a z) y + ‖ψ.value a z‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖O.value a z + ψ.value a z - y‖ = ‖(O.value a z - y) + ψ.value a z‖ := by congr 1; abel
            _ ≤ ‖O.value a z - y‖ + ‖ψ.value a z‖ := norm_add_le _ _
      _ < room.slack / 2 + room.slack / 2 := add_lt_add_of_lt_of_le close small
      _ = room.slack := by ring
  · rw [pointEq a, first a, ← pointEq a]
    exact (hits a).2
  · change |(second a).im| < O.width
    rw [width]
    linarith [low' a, leastBack]
  · rw [secondEq a, secondV a, ← secondEq a]
  · rw [jets a j e he]
    exact stripJets a e (by omega) j
  · refine slowψ centre (slow centre (fun L => ?_) O.start) (fun L => ?_)
    · obtain ⟨μ, atWindow⟩ := windows L
      exact ⟨μ, fun a close => ⟨(atWindow a close).1, (atWindow a close).2.2⟩⟩
    · obtain ⟨μ, atWindow⟩ := windows L
      exact ⟨μ, fun a close => (atWindow a close).2.1⟩

#print axioms controlledFamily_windowTargetStrips
#print axioms controlledFamily_twoPointWindowStrips

end Hilbert16.CleanRoom.JointGrowth
