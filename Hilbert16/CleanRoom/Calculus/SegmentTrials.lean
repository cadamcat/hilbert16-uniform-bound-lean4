import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.HigherJetTargetTrials
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Trials on the segment between two sheets

At a point of a transition the old raw functions of the deeper band are read on the whole segment between the inner and
the outer sheet. Each condition on a trial target bounds a distance to a centre, so it holds on the segment once it
holds at both ends, with the same constants. The fibres of a comparison tube are convex, so the segment lies in the tube
once both sheets do, and the linearization controls the equation along it. Hence one family of trials runs through all
points of the segments, and its serving has one constant.
Source: `04-calculus.tex:46–77,663–709,825–855,889–925,943–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

section Segment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point at the parameter `t` of the segment from `x₀` to `x₁`. -/
def segmentAt (x₀ x₁ : V) (t : ℝ) : V := x₀ + t • (x₁ - x₀)

theorem segmentAt_zero (x₀ x₁ : V) : segmentAt x₀ x₁ 0 = x₀ := by
  simp only [segmentAt, zero_smul, add_zero]

theorem segmentAt_one (x₀ x₁ : V) : segmentAt x₀ x₁ 1 = x₁ := by
  simp only [segmentAt, one_smul, add_sub_cancel]

theorem segmentAt_apply {d : ℕ} (x₀ x₁ : ComplexSpace d) (t : ℝ) (j : Fin d) :
    segmentAt x₀ x₁ t j = segmentAt (x₀ j) (x₁ j) t := rfl

/-- A bound of the distance to a centre holds on a segment when it holds at its two ends. -/
theorem norm_segmentAt_sub_le {x₀ x₁ c : V} {ρ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h₀ : ‖x₀ - c‖ ≤ ρ)
    (h₁ : ‖x₁ - c‖ ≤ ρ) : ‖segmentAt x₀ x₁ t - c‖ ≤ ρ := by
  have split : segmentAt x₀ x₁ t - c = (1 - t) • (x₀ - c) + t • (x₁ - c) := by
    simp only [segmentAt, smul_sub, sub_smul, one_smul]
    abel
  have low : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [split]
  calc ‖(1 - t) • (x₀ - c) + t • (x₁ - c)‖ ≤ ‖(1 - t) • (x₀ - c)‖ + ‖t • (x₁ - c)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x₀ - c‖ + t * ‖x₁ - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg low, Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * ρ + t * ρ :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ low) (mul_le_mul_of_nonneg_left h₁ ht.1)
    _ = ρ := by ring

end Segment

/-- The real jets of a segment of two functions are the segment of their jets. -/
theorem realJet_segmentAt {f₀ f₁ : ℝ → ℂ} {x : ℝ} {e : ℕ} (h₀ : ContDiffAt ℝ e f₀ x) (h₁ : ContDiffAt ℝ e f₁ x)
    (t : ℝ) : realJet e (fun w => segmentAt (f₀ w) (f₁ w) t) x = segmentAt (realJet e f₀ x) (realJet e f₁ x) t := by
  simp only [realJet, ← iteratedDeriv_eq_iterate, segmentAt]
  rw [iteratedDeriv_fun_add h₀ ((h₁.sub h₀).const_smul t), iteratedDeriv_fun_const_smul (h₁.sub h₀) t,
    iteratedDeriv_fun_sub h₁ h₀]

/-- The conditions of a sheet value along the vertical line through a point: smoothness, a bound of the distance to a
centre at the point, and bounds of the distances of the vertical jets to those of the centre. They hold on the segment
between two values with the same constants. Source: `04-calculus.tex:825–855,943–1004`. -/
theorem segment_vertical {q : ℕ} {φ₀ φ₁ ψ : ℂ → ComplexSpace q} {z : ℂ} {K : ℕ} {ρ σ t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (smooth₀ : ContDiffAt ℝ K (fun w : ℝ => φ₀ ((z.re : ℂ) + Complex.I * w)) z.im)
    (smooth₁ : ContDiffAt ℝ K (fun w : ℝ => φ₁ ((z.re : ℂ) + Complex.I * w)) z.im)
    (near₀ : ‖φ₀ z - ψ z‖ ≤ ρ) (near₁ : ‖φ₁ z - ψ z‖ ≤ ρ)
    (jets₀ : ∀ e, 0 < e → e ≤ K → ∀ l, ‖realJet e (fun w : ℝ => φ₀ ((z.re : ℂ) + Complex.I * w) l) z.im -
      realJet e (fun w : ℝ => ψ ((z.re : ℂ) + Complex.I * w) l) z.im‖ ≤ σ)
    (jets₁ : ∀ e, 0 < e → e ≤ K → ∀ l, ‖realJet e (fun w : ℝ => φ₁ ((z.re : ℂ) + Complex.I * w) l) z.im -
      realJet e (fun w : ℝ => ψ ((z.re : ℂ) + Complex.I * w) l) z.im‖ ≤ σ) :
    ContDiffAt ℝ K (fun w : ℝ => segmentAt (φ₀ ((z.re : ℂ) + Complex.I * w)) (φ₁ ((z.re : ℂ) + Complex.I * w)) t)
        z.im ∧
      ‖segmentAt (φ₀ z) (φ₁ z) t - ψ z‖ ≤ ρ ∧
      ∀ e, 0 < e → e ≤ K → ∀ l, ‖realJet e (fun w : ℝ =>
          segmentAt (φ₀ ((z.re : ℂ) + Complex.I * w)) (φ₁ ((z.re : ℂ) + Complex.I * w)) t l) z.im -
        realJet e (fun w : ℝ => ψ ((z.re : ℂ) + Complex.I * w) l) z.im‖ ≤ σ := by
  refine ⟨smooth₀.add ((smooth₁.sub smooth₀).const_smul t), norm_segmentAt_sub_le ht near₀ near₁,
    fun e e0 eK l => ?_⟩
  have order : ((e : ℕ∞) : WithTop ℕ∞) ≤ ((K : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast eK
  have c₀ := ((contDiffAt_pi.mp smooth₀) l).of_le order
  have c₁ := ((contDiffAt_pi.mp smooth₁) l).of_le order
  have split : realJet e (fun w : ℝ =>
      segmentAt (φ₀ ((z.re : ℂ) + Complex.I * w)) (φ₁ ((z.re : ℂ) + Complex.I * w)) t l) z.im =
      segmentAt (realJet e (fun w : ℝ => φ₀ ((z.re : ℂ) + Complex.I * w) l) z.im)
        (realJet e (fun w : ℝ => φ₁ ((z.re : ℂ) + Complex.I * w) l) z.im) t :=
    realJet_segmentAt c₀ c₁ t
  rw [split]
  exact norm_segmentAt_sub_le ht (jets₀ e e0 eK l) (jets₁ e e0 eK l)

section Targets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The targets on the segments between the targets of one target datum and a second target for each index with the
same bound. Every other datum is that of the end. Source: `04-calculus.tex:46–77,663–709,943–1004`. -/
def TargetData.segment {D : PacketCore Tag F n b} {order J : ℕ} {M E : ℝ} {N : Set (Space n)} {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    (T : TargetData D order J M E N A κ) (other : κ → ComplexSpace n)
    (error : ∀ a j, ‖other a j - realTaylor (J + 2) (fun t => (T.curve a t j : ℂ)) (T.point a).re (T.point a).im‖ ≤
      E * |(T.point a).im| ^ (J + 3)) :
    TargetData D order J M E N A (κ × Icc (0 : ℝ) 1) where
  member a := T.member a.1
  sign a := T.sign a.1
  band a := T.band a.1
  point a := T.point a.1
  curve a := T.curve a.1
  target a := segmentAt (T.target a.1) (other a.1) a.2
  lower a := T.lower a.1
  usable a := T.usable a.1
  upward a := T.upward a.1
  before a := T.before a.1
  after a := T.after a.1
  ray a := T.ray a.1
  smooth a := T.smooth a.1
  value a := T.value a.1
  jets a := T.jets a.1
  error a j := norm_segmentAt_sub_le a.2.2 (T.error a.1 j) (error a.1 j)
  background a := T.background a.1

theorem TargetData.segment_slow {D : PacketCore Tag F n b} {order J : ℕ} {M E : ℝ} {N : Set (Space n)} {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    {T : TargetData D order J M E N A κ} (slow : T.SlowAll) (other : κ → ComplexSpace n)
    (error : ∀ a j, ‖other a j - realTaylor (J + 2) (fun t => (T.curve a t j : ℂ)) (T.point a).re (T.point a).im‖ ≤
      E * |(T.point a).im| ^ (J + 3)) : (T.segment other error).SlowAll := by
  obtain ⟨modulus, bound⟩ := slow
  exact ⟨modulus, fun a => bound a.1⟩

/-- Higher jet trials run through all points of the segments between two targets with the same bounds, with the segments of the two
vertical jets: one family over the indices and the parameters of the segments.
Source: `04-calculus.tex:46–77,663–709,729–786,795–855,927–939,943–1004`. -/
theorem HigherJetTrials.segments {D : PacketCore Tag F n b} {near room : Set (ComplexSpace n)} {N : Set (Space n)}
    (trials : HigherJetTrials D near room N) :
    ∀ (order keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E →
      ∃ least : ℝ, 0 < least ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι) (κ : Type) (T : TargetData D order (higherOrder keep K) M E N A κ),
        T.SlowAll → (∀ a, |(T.point a).im| ≤ least) →
        ∀ (other : κ → ComplexSpace n) (error : ∀ a j, ‖other a j - realTaylor (higherOrder keep K + 2)
            (fun t => (T.curve a t j : ℂ)) (T.point a).re (T.point a).im‖ ≤
              E * |(T.point a).im| ^ (higherOrder keep K + 3))
          (d₀ d₁ : κ → ℕ → ComplexSpace n),
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d₀ a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d₁ a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ X : FrameTrials D near order (A.reindex (T.segment other error).member), X.box ⊆ room ∧
          X.sign = (fun a => T.sign a.1) ∧ X.band = (fun a => T.band a.1) ∧ X.point = (fun a => T.point a.1) ∧
          (∀ a, X.input a = Fin.append (segmentAt (T.target a.1) (other a.1) a.2)
            fun l => Complex.exp ((A.test (T.member a.1)).path.freeLog (T.point a.1) l)) ∧
          (∀ a, X.tests.reference a (T.point a.1).re = T.curve a.1 (T.point a.1).re) ∧
          (∀ a k, 0 < k → k ≤ K → ∀ j,
            realJet k (fun w : ℝ => X.tests.value a (((T.point a.1).re : ℂ) + Complex.I * w) j) (T.point a.1).im =
              segmentAt (d₀ a.1 k) (d₁ a.1 k) a.2 j) ∧
          (∀ a, X.point a ∈ interpolationStrip X.tests.width) ∧ X.start = fun a => T.lower a.1 := by
  intro order keep K orders M E M0 E0
  obtain ⟨least, least0, through⟩ := trials order keep K orders M E M0 E0
  refine ⟨least, least0, fun {n₁ b₁ R₁ ι} A κ T slow low other error d₀ d₁ close₀ close₁ => ?_⟩
  exact through A _ (T.segment other error) (T.segment_slow slow other error) (fun a => low a.1)
    (fun a k => segmentAt (d₀ a.1 k) (d₁ a.1 k) a.2) fun a k k0 hk j =>
      norm_segmentAt_sub_le a.2.2 (close₀ a.1 k k0 hk j) (close₁ a.1 k k0 hk j)

/-- Trials through all points of the segments between two targets with the same bounds, with the segments of the two
vertical jets: one family over the indices and the parameters of the segments.
Source: `04-calculus.tex:46–77,663–709,729–786,795–855,927–939,943–1004`. -/
theorem exists_segmentTrials (D : PacketCore Tag F n b) {near room : Set (ComplexSpace n)} (openNear : IsOpen near)
    (inNear : Blueprint.complexify b ∈ near) (openRoom : IsOpen room) (inRoom : Blueprint.complexify b ∈ room) :
    ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ ∀ (order keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E →
      ∃ least : ℝ, 0 < least ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι) (κ : Type) (T : TargetData D order (higherOrder keep K) M E N A κ),
        T.SlowAll → (∀ a, |(T.point a).im| ≤ least) →
        ∀ (other : κ → ComplexSpace n) (error : ∀ a j, ‖other a j - realTaylor (higherOrder keep K + 2)
            (fun t => (T.curve a t j : ℂ)) (T.point a).re (T.point a).im‖ ≤
              E * |(T.point a).im| ^ (higherOrder keep K + 3))
          (d₀ d₁ : κ → ℕ → ComplexSpace n),
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d₀ a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d₁ a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ X : FrameTrials D near order (A.reindex (T.segment other error).member), X.box ⊆ room ∧
          X.sign = (fun a => T.sign a.1) ∧ X.band = (fun a => T.band a.1) ∧ X.point = (fun a => T.point a.1) ∧
          (∀ a, X.input a = Fin.append (segmentAt (T.target a.1) (other a.1) a.2)
            fun l => Complex.exp ((A.test (T.member a.1)).path.freeLog (T.point a.1) l)) ∧
          (∀ a, X.tests.reference a (T.point a.1).re = T.curve a.1 (T.point a.1).re) ∧
          (∀ a k, 0 < k → k ≤ K → ∀ j,
            realJet k (fun w : ℝ => X.tests.value a (((T.point a.1).re : ℂ) + Complex.I * w) j) (T.point a.1).im =
              segmentAt (d₀ a.1 k) (d₁ a.1 k) a.2 j) ∧
          (∀ a, X.point a ∈ interpolationStrip X.tests.width) ∧ X.start = fun a => T.lower a.1 := by
  obtain ⟨N, openN, inN, trials⟩ := exists_higherJetTargetTrials D openNear inNear openRoom inRoom
  exact ⟨N, openN, inN, trials.segments⟩

end Targets

section Tube

variable {p q : ℕ}

/-- Two points of one fibre of a comparison tube: the segment between them lies in the tube.
Source: `04-calculus.tex:831–855,900–925`. -/
theorem tube_segment_mem (E : ComplexTubeEquation p q) {y : ComplexSpace p} (hy : y ∈ E.sourceDomain)
    {x₀ x₁ : ComplexSpace q} (h₀ : (y, x₀) ∈ E.tube) (h₁ : (y, x₁) ∈ E.tube) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (y, segmentAt x₀ x₁ t) ∈ E.tube :=
  (E.fiber_convex y hy).add_smul_sub_mem h₀ h₁ ht

/-- With both sheets in the tube, the linearization controls the derivative of the equation in the unknowns on the
whole segment between them. Source: `04-calculus.tex:889–925,943–1004`. -/
theorem tube_segment_derivative_close (E : ComplexTubeEquation p q) {y : ComplexSpace p} (hy : y ∈ E.sourceDomain)
    {x₀ x₁ : ComplexSpace q} (h₀ : (y, x₀) ∈ E.tube) (h₁ : (y, x₁) ∈ E.tube) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - E.linearization.symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun v => E.equation (y, v)) (segmentAt x₀ x₁ t))‖ ≤ (1 / 2 : ℝ) :=
  E.derivative_close y hy _ (tube_segment_mem E hy h₀ h₁ ht)

end Tube

#print axioms norm_segmentAt_sub_le
#print axioms realJet_segmentAt
#print axioms segment_vertical
#print axioms TargetData.segment
#print axioms TargetData.segment_slow
#print axioms HigherJetTrials.segments
#print axioms exists_segmentTrials
#print axioms tube_segment_mem
#print axioms tube_segment_derivative_close

end Hilbert16.CleanRoom
