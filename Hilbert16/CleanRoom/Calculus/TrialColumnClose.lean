import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnTaylorClose
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.CurveTrials
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedGeometry
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TrialReadiness
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The column of a trial point

A curve over a trial, with the real background of the chart near the point, has the real jets of the reference
member at the point up to the order of the trials. Its Taylor determination is then close, on the column of the
point, to the determinations of the member, to the power of the height after that order. A determination which
agrees with the Taylor determination off a region, and is closer to it there than a determination whose gap is a
high power of the height, is close to the member's determinations as well.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,663–694,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A determination which agrees with a regular one off a region, and on the region is closer to it than one whose
gap is a high power of the height, is as close as the regular one to any determination, up to that power. -/
theorem closeOff_columnClose {P : FreePath F} {D₀ S D : BandDetermination P} {U : Set ℂ} {p : Fin m}
    (close : CloseOff D₀ S U p D) {Cg : ℝ} {T : ℕ} (Cg0 : 0 ≤ Cg) (deep : 9 ≤ T)
    (gap : ∀ x ∈ U, ∀ i, p ≤ i → ‖S.background x i - D₀.background x i‖ ≤ Cg * |x.im| ^ (T - 1))
    {E : ℂ → ComplexSpace m} {x : ℂ} {i : Fin m} {L₀ : ℝ} (unit : |x.im| ≤ 1)
    (near : ‖D₀.background x i - E x i‖ ≤ L₀ * |x.im| ^ 8) :
    ‖D.background x i - E x i‖ ≤ (Cg + L₀) * |x.im| ^ 8 := by
  have h := close.background_close (f := fun y => Cg * |y.im| ^ (T - 1)) (fun y => by positivity) gap near
  have pw : |x.im| ^ (T - 1) ≤ |x.im| ^ 8 := pow_le_pow_of_le_one (abs_nonneg _) unit (by omega)
  calc _ ≤ Cg * |x.im| ^ (T - 1) + L₀ * |x.im| ^ 8 := h
    _ ≤ Cg * |x.im| ^ 8 + L₀ * |x.im| ^ 8 := add_le_add (mul_le_mul_of_nonneg_left pw Cg0) le_rfl
    _ = _ := by ring

variable {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}

/-- A curve over a trial, with the real background of the chart near the point, has the real jets of the reference
member at the point up to the order of the trials. -/
theorem FrameTrials.curve_jets (Y : FrameTrials C near order A) (i : ι) {g : ℝ → Space m} {lower : ℝ}
    (before : lower < (Y.point i).re)
    (agree : ∀ t, lower ≤ t → g t = C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t))
    (l : Fin m) (r : ℕ) (small : r ≤ order) :
    realJet r (fun t => (g t l : ℂ)) (Y.point i).re =
      realJet r (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (Y.point i).re := by
  rw [← Y.background_jets i l r small]
  have germL : (fun t => (g t l : ℂ)) =ᶠ[𝓝 (Y.point i).re]
      fun t => (C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t) l : ℂ) := by
    filter_upwards [eventually_gt_nhds before] with t ht
    rw [agree t ht.le]
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  exact germL.iteratedDeriv_eq r

/-- The Taylor determination of a curve over a trial is close, on the column of the point, to the determinations of
the reference member. -/
theorem FrameTrials.curve_column_close (Y : FrameTrials C near order A) (seven : 7 ≤ order) (i : ι)
    {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g} {lower M : ℝ} {N : ℕ} (hN : order ≤ N)
    (hK : order ≤ R₁.taylorOrder) (M0 : 0 ≤ M) (before : lower < (Y.point i).re)
    (agree : ∀ t, lower ≤ t → g t = C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t))
    (jets : ∀ t, lower < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun u => g u l) t| ≤ M)
    {sign : Bool} {band : Fin m} {x : ℂ} (col : x.re = (Y.point i).re)
    (room : x ∈ ((A.test i).geometry.room sign band).domain) (unit : |x.im| ≤ 1) (l : Fin m) :
    ‖(curveDetermination (A.test i).path (A.free_rules i) g smooth N).background x l -
        ((A.test i).geometry.determination sign band).background x l‖ ≤
      ((((N - order : ℕ) : ℝ) + ((R₁.taylorOrder - order : ℕ) : ℝ)) * max M A.commonBound + A.commonBound) *
        |x.im| ^ 8 := by
  set B := A.backgroundControl i sign band l
  have inB : (x.re : ℂ) + Complex.I * (x.im : ℂ) ∈ B.domain := by
    rw [vertical_line_eq]
    refine A.background_domain i sign band l ⟨room, ?_⟩
    rw [col]
    exact (Y.start_after i).trans (Y.start_before i).le
  have refEq : B.reference = fun t => ((A.test i).path.referenceBackground t l : ℂ) :=
    funext (A.background_reference i sign band l)
  have same : ∀ e ≤ order, realJet e (fun t => (g t l : ℂ)) x.re = realJet e B.reference x.re := by
    intro e he
    rw [refEq, col]
    exact Y.curve_jets i before agree l e he
  have bound : ∀ e, order < e → e ≤ N → ‖realJet e (fun t => (g t l : ℂ)) x.re‖ ≤ M := by
    intro e _ he
    simp only [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact jets x.re (by rw [col]; exact before) l e (by omega)
  have h := ControlledBackground.close_of_jets B hN hK unit M0 inB same bound
  have da : ((A.test i).geometry.determination sign band).background x l =
      B.value ((x.re : ℂ) + Complex.I * (x.im : ℂ)) := by
    rw [vertical_line_eq]
    exact (A.background_value i sign band l room).symm
  rw [curveDetermination_background, da]
  have hc : B.constant ≤ A.commonBound := A.background_bound i sign band l
  have pw : |x.im| ^ (order + 1) ≤ |x.im| ^ 8 := pow_le_pow_of_le_one (abs_nonneg _) unit (by omega)
  refine h.trans ?_
  have mx : max M B.constant ≤ max M A.commonBound := max_le_max le_rfl hc
  have cnt : 0 ≤ ((N - order : ℕ) : ℝ) + ((R₁.taylorOrder - order : ℕ) : ℝ) := by positivity
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left mx cnt) hc) pw (by positivity)
    (add_nonneg (mul_nonneg cnt (le_max_of_le_left M0)) A.commonBound_positive.le)

/-- A determination which agrees with the Taylor determination of a curve over a trial off the region of a band, and
on the region is closer to it than a solved determination whose gap is a high power of the height, is close on the
column of the point to the determinations of the reference member. -/
theorem FrameTrials.closeOff_column (Y : FrameTrials C near order A) (seven : 7 ≤ order) (i : ι)
    {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g} {lower M : ℝ} {N : ℕ} (hN : order ≤ N)
    (hK : order ≤ R₁.taylorOrder) (M0 : 0 ≤ M) (before : lower < (Y.point i).re)
    (agree : ∀ t, lower ≤ t → g t = C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t))
    (jets : ∀ t, lower < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun u => g u l) t| ≤ M)
    {S D : BandDetermination (curvePath (A.test i).path (A.free_rules i) g smooth)} {U : Set ℂ} {p : Fin m}
    (close : CloseOff (curveDetermination (A.test i).path (A.free_rules i) g smooth N) S U p D)
    {Cg : ℝ} {T : ℕ} (Cg0 : 0 ≤ Cg) (deep : 9 ≤ T)
    (gap : ∀ x ∈ U, ∀ l, p ≤ l → ‖S.background x l -
      (curveDetermination (A.test i).path (A.free_rules i) g smooth N).background x l‖ ≤ Cg * |x.im| ^ (T - 1))
    {L width : ℝ}
    (hL : Cg + ((((N - order : ℕ) : ℝ) + ((R₁.taylorOrder - order : ℕ) : ℝ)) * max M A.commonBound +
      A.commonBound) ≤ L) (narrow : width ≤ 1) (sign : Bool) :
    ∀ band x, x.re = (Y.point i).re → x ∈ ((A.test i).geometry.room sign band).domain → |x.im| < width →
      ∀ l, band ≤ l → ‖D.background x l - ((A.test i).geometry.determination sign band).background x l‖ ≤
        L * |x.im| ^ 8 := by
  intro band x col room thin l _
  have unit : |x.im| ≤ 1 := (thin.trans_le narrow).le
  have near := Y.curve_column_close seven i (smooth := smooth) hN hK M0 before agree jets col room unit l
  have h := closeOff_columnClose close Cg0 deep gap (E := ((A.test i).geometry.determination sign band).background)
    unit near
  exact h.trans (mul_le_mul_of_nonneg_right hL (pow_nonneg (abs_nonneg _) 8))

/-- A geometry of determinations close to the Taylor determination of a curve over a trial, which reads a point as
every such close determination does, has the point of the trial in its usable band, above the collars of the bands
which the point has passed in the reference member, when the trial readings of the reference family hold there.
Source: `02-flags.tex:581–634,659–697,729–774`; `04-calculus.tex:795–855,927–939`. -/
theorem FrameTrials.solved_reads (Y : FrameTrials C near order A) (seven : 7 ≤ order) (i : ι)
    {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g} {lower M : ℝ} {N : ℕ} (hN : order ≤ N)
    (hK : order ≤ R₁.taylorOrder) (M0 : 0 ≤ M) (before : lower < (Y.point i).re)
    (agree : ∀ t, lower ≤ t → g t = C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t))
    (jets : ∀ t, lower < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun u => g u l) t| ≤ M)
    {c : ContourSettings m} {S : Bool → Fin m → BandDetermination (curvePath (A.test i).path (A.free_rules i) g smooth)}
    {U : Bool → Fin m → Set ℂ} {Cg : ℝ} {T : ℕ} (Cg0 : 0 ≤ Cg) (deep : 9 ≤ T)
    (gap : ∀ sign p, ∀ x ∈ U sign p, ∀ l, p ≤ l → ‖(S sign p).background x l -
      (curveDetermination (A.test i).path (A.free_rules i) g smooth N).background x l‖ ≤ Cg * |x.im| ^ (T - 1))
    {G' : AngularGeometry (curvePath (A.test i).path (A.free_rules i) g smooth)} {s : ℝ}
    (reads : ∀ (sign : Bool) (j : Fin m) (z : ℂ) (passed : Set (Fin m)) (join : Fin m → ℝ), s < z.re →
        0 ≤ signedHeight sign z → (∀ i, join i ≤ c.join i) →
        (∀ p, (p = j ∨ p ∈ passed) → ∀ D : BandDetermination (curvePath (A.test i).path (A.free_rules i) g smooth),
          CloseOff (curveDetermination (A.test i).path (A.free_rules i) g smooth N) (S sign p) (U sign p) p D →
          TrialReads D c.weight c.power join sign j z passed) →
        (z ∈ (G'.room sign j).domain ∧ signedHeight sign z ≤ (G'.room sign j).side z.re) ∧
          ∀ p ∈ passed, (G'.room sign p).good z.re + (G'.room sign p).collarWidth z.re < signedHeight sign z)
    {L width : ℝ}
    (hL : Cg + ((((N - order : ℕ) : ℝ) + ((R₁.taylorOrder - order : ℕ) : ℝ)) * max M A.commonBound +
      A.commonBound) ≤ L) (narrow : width ≤ 1)
    (trial : ∀ (Q : FreePath F) (D : BandDetermination Q), (∀ x : ℂ, |x.im| < width → x ∈ D.domain) →
      Q.freeLog = (A.test i).path.freeLog → (∀ l, Q.rate l (Y.point i).re = (A.test i).path.rate l (Y.point i).re) →
      (∀ band x, x.re = (Y.point i).re → x ∈ ((A.test i).geometry.room (Y.sign i) band).domain → |x.im| < width →
        ∀ l, band ≤ l → ‖D.background x l - ((A.test i).geometry.determination (Y.sign i) band).background x l‖ ≤
          L * |x.im| ^ 8) →
      TrialReads D c.weight c.power c.join (Y.sign i) (Y.band i) (Y.point i)
        {p | ((A.test i).geometry.room (Y.sign i) p).good (Y.point i).re -
          ((A.test i).geometry.room (Y.sign i) p).collarWidth (Y.point i).re < signedHeight (Y.sign i) (Y.point i)})
    (late : s < (Y.point i).re) :
    (Y.point i ∈ (G'.room (Y.sign i) (Y.band i)).domain ∧
        signedHeight (Y.sign i) (Y.point i) ≤ (G'.room (Y.sign i) (Y.band i)).side (Y.point i).re) ∧
      ∀ p, ((A.test i).geometry.room (Y.sign i) p).good (Y.point i).re -
          ((A.test i).geometry.room (Y.sign i) p).collarWidth (Y.point i).re < signedHeight (Y.sign i) (Y.point i) →
        (G'.room (Y.sign i) p).good (Y.point i).re + (G'.room (Y.sign i) p).collarWidth (Y.point i).re <
          signedHeight (Y.sign i) (Y.point i) := by
  have rates : ∀ l, (curvePath (A.test i).path (A.free_rules i) g smooth).rate l (Y.point i).re =
      (A.test i).path.rate l (Y.point i).re := fun l =>
    (Y.curve_values (by omega) i (smooth := smooth) before agree l).2
  have h := reads (Y.sign i) (Y.band i) (Y.point i) _ c.join late (Y.upward i) (fun _ => le_rfl)
    (fun p _ D close => trial _ D (fun x _ => by rw [close.1]; exact mem_univ x) rfl rates
      (Y.closeOff_column seven i hN hK M0 before agree jets close Cg0 deep (gap (Y.sign i) p) hL narrow (Y.sign i)))
  exact ⟨h.1, fun p hp => h.2 p hp⟩

end Hilbert16.CleanRoom
