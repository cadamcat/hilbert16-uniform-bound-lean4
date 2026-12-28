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
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.FlatTwoPointStrips
import Hilbert16.CleanRoom.Calculus.TwoPointStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawComplexTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawEarlyTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawServedLift
/-! # Strip tests through the ordinary values of a family at two points of one vertical line

A family with common Taylor control of its ordinary tests is read at two points of its rooms on one vertical line by
strip tests: each strip test takes the ordinary value of its member at both points and has the real jets of the member
at the column below a given order. The second point is the first or is apart from it relative to a fixed power of its
height. The strip tests through the first points are corrected by flat corrections through the second points; the
defects there are of the order of the Taylor control in the second height, so the corrections are small for small
heights and the corrected tests stay in the ordinary room. The ordinary room, the least step back and the least height
are fixed with the family and the separation, before the points.
Source: `03-separation.tex:78–91`; `04-calculus.tex:46–57,663–713,729–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The ordinary values of a Taylor-controlled family at two points of its rooms on one vertical line, the second equal
to the first or apart from it relative to a power `s` of its height, are taken by strip tests with values in the larger part of an ordinary room, with the real
jets of the members at the column below the order `N`, and with the real affine equations of their members. On a family
slow on its whole forward range through the order of the control, with both heights at most one vanishing modulus, the
strips are slow after every start, and the derivative of each is at most one vanishing modulus at the column of its point.
Source: `03-separation.tex:78–91`; `04-calculus.tex:46–57,663–713,729–786`. -/
theorem controlledFamily_twoPointStrips_after (A : ControlledPacketTests F b R ι) {M : ℕ} (H : OrdinaryTaylorControl A M)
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
          (ShiftReach (fun a => (point a).re) shift (fun a => (A.test (member a)).path.anchor) →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - (A.test (member a)).path.anchor| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re) →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - (A.test (member a)).path.anchor| ≤ L →
              |(second a).im| ≤ modulus.value (point a).re) →
            O.SlowAbout (fun a => (A.test (member a)).path.anchor) O.start) ∧
          (SlowForward A → M ≤ R.taylorOrder →
            (∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re ∧
              |(second a).im| ≤ modulus.value (point a).re) →
            (∀ start : κ → ℝ, O.SlowAfter start) ∧ ∃ slope : VanishingModulus, ∀ a z,
              z ∈ interpolationStrip O.width → ‖deriv (O.value a) z‖ ≤ slope.value (point a).re) := by
  have two : 2 ≤ M := by omega
  obtain ⟨back, least₀, backPos, backLe, leastPos₀, make⟩ := controlledFamily_targetStrips_after A H two (innerRoom room)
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
  obtain ⟨O, width, range, hits, stripJets, start, affine, slow, slowAfter⟩ := make κ shift shift0 member point sign band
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
    fun reaches hp hs => slowψ _ (slow reaches hp) hs, fun forward taylor heights => ?_⟩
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
  · -- one modulus at the centres bounds the corrections
    obtain ⟨ω, heightsω⟩ := heights
    obtain ⟨base, σ, slopeσ⟩ := slowAfter forward taylor ⟨ω, fun a => (heightsω a).1⟩
    have C0' := flatConstant_nonneg N
    have Kc : 0 ≤ 2 * K / sep := by positivity
    let ω' : VanishingModulus := {
      value := fun t => flatConstant N * (n * (2 * K / sep * ω.value t ^ p))
      nonnegative := fun t => by
        have := ω.nonnegative t
        positivity
      tends_zero := by
        have : Tendsto (fun t => ω.value t ^ p) atTop (𝓝 0) := by
          simpa [zero_pow p0.ne'] using ω.tends_zero.pow p
        simpa using ((this.const_mul (2 * K / sep)).const_mul (n : ℝ)).const_mul (flatConstant N) }
    have sizeω (a : κ) : ψ.size a ≤ ω'.value (u a) := by
      refine (sizeLe a).trans ?_
      have hω : |h' a| ≤ ω.value (u a) := (heightsω a).2
      change _ ≤ flatConstant N * (n * (2 * K / sep * ω.value (u a) ^ p))
      have : |h' a| ^ p ≤ ω.value (u a) ^ p := pow_le_pow_left₀ (abs_nonneg _) hω p
      gcongr
    refine ⟨fun start' => slowAfter_correctedStrips narrow (base start') ⟨ω', fun a => by rw [centre]; exact sizeω a⟩,
      ⟨{ value := fun t => σ.value t + 3 * ω'.value t
         nonnegative := fun t => add_nonneg (σ.nonnegative t) (mul_nonneg (by norm_num) (ω'.nonnegative t))
         tends_zero := by simpa using σ.tends_zero.add (ω'.tends_zero.const_mul 3) }, fun a z hz => ?_⟩⟩
    have hz' : z ∈ interpolationStrip O.width := hz
    have im1 : |z.im| ≤ 1 := by
      have : |z.im| < O.width := hz'
      linarith
    have hO : DifferentiableAt ℂ (O.value a) z := by
      have hh := (O.test 0 a).holomorphic z (by rw [O.test_domain]; exact hz')
      rw [O.test_value] at hh
      exact hh.differentiableAt
    have hψ : DifferentiableAt ℂ (ψ.value a) z := differentiableAt_pi.mpr fun j => (ψ.entire a j) z
    change ‖deriv (fun w => O.value a w + ψ.value a w) z‖ ≤ σ.value (point a).re + 3 * ω'.value (point a).re
    have sum : HasDerivAt (fun w => O.value a w + ψ.value a w) (deriv (O.value a) z + deriv (ψ.value a) z) z :=
      hO.hasDerivAt.add hψ.hasDerivAt
    rw [sum.deriv]
    refine (norm_add_le _ _).trans (add_le_add (slopeσ a z hz') ?_)
    refine (ψ.norm_deriv_le a im1).trans ?_
    have := sizeω a
    change 3 * ψ.size a ≤ 3 * ω'.value (u a)
    linarith

/-- The ordinary values of a Taylor-controlled family at two points of its rooms on one vertical line, the second equal
to the first or apart from it relative to a power `s` of its height, are taken by strip tests with values in the larger part of an ordinary room, with the real
jets of the members at the column below the order `N`, and with the real affine equations of their members.
Source: `03-separation.tex:78–91`; `04-calculus.tex:46–57,663–713,729–786`. -/
theorem controlledFamily_twoPointStrips (A : ControlledPacketTests F b R ι) {M : ℕ} (H : OrdinaryTaylorControl A M)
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
          (ShiftReach (fun a => (point a).re) shift (fun a => (A.test (member a)).path.anchor) →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - (A.test (member a)).path.anchor| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re) →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - (A.test (member a)).path.anchor| ≤ L →
              |(second a).im| ≤ modulus.value (point a).re) →
            O.SlowAbout (fun a => (A.test (member a)).path.anchor) O.start) := by
  obtain ⟨back, least, backPos, backLe, leastPos, make⟩ := controlledFamily_twoPointStrips_after A H N s order room sep0
  refine ⟨back, least, backPos, backLe, leastPos, fun κ shift shift0 member point second sign sign' band band'
    nonreal low rooms vertical low' rooms' cases real => ?_⟩
  obtain ⟨O, width, range, first, secondV, jets, start, affine, slow, -⟩ :=
    make κ shift shift0 member point second sign sign' band band' nonreal low rooms vertical low' rooms' cases real
  exact ⟨O, width, range, first, secondV, jets, start, affine, slow⟩

#print axioms controlledFamily_twoPointStrips_after
#print axioms controlledFamily_twoPointStrips

end Hilbert16.CleanRoom.JointGrowth
