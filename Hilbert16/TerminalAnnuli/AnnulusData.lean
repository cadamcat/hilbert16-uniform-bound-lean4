import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Logarithmic annulus data with local factor rooms

The small-slope analysis of a logarithmic annulus uses the factor only near
the real centers of actual ordinary blocks. Annulus data keep the fields of
an annulus form, but replace the single larger factor ball by a uniform
room around every such center. Every annulus form gives annulus data with a
quarter of its radius. Data of this kind also arise after exchanging the
roles of clock and state, where the factor is inverted and only local rooms
survive.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A bounded analytic factor with a room radius around ordinary centers. -/
structure WeakFactor (a r : ℕ) where
  ordinaryCount : ℕ
  ordinary : Space a → Space ordinaryCount
  radius : ℝ
  radius_positive : 0 < radius
  field : BoundedAnalyticField (ordinaryCount + r + 1)

/-- The factor arguments. -/
def WeakFactor.arguments {a r : ℕ} (f : WeakFactor a r)
    (p : Space a) (X : Space r) (z : ℝ) : Space (f.ordinaryCount + r + 1) :=
  Fin.append (Fin.append (f.ordinary p) X) (fun _ : Fin 1 => z)

/-- The real factor value. -/
def WeakFactor.value {a r : ℕ} (f : WeakFactor a r)
    (p : Space a) (X : Space r) (z : ℝ) : ℝ :=
  f.field.realValue (f.arguments p X z)

/-- Logarithmic annulus data: an annulus form with local factor rooms. -/
structure AnnulusData (P : ScalarIdentityPiece A) (ε : ℝ) where
  profiles : ScalarProfiles a
  factor : WeakFactor a profiles.count
  amplitude : Space a → ℝ
  clockPower : ℚ
  statePower : ℤ
  amplitude_nonzero : ∀ x ∈ P.region, amplitude (fun j => x (Fin.castAdd 2 j)) ≠ 0
  positive_state : ∀ x ∈ P.region, 0 < (P.coordinate x).2
  normalized : ∀ x ∈ P.region, factor.value (fun j => x (Fin.castAdd 2 j)) 0 0 = 1
  room : ∀ x ∈ P.region,
    ball (cellCenter (r := profiles.count) (factor.ordinary (fun j => x (Fin.castAdd 2 j))))
      (2 * factor.radius) ⊆ factor.field.domain
  ordinary_bound : ∃ M : ℝ, ∀ x ∈ P.region,
    ‖factor.ordinary (fun j => x (Fin.castAdd 2 j))‖ ≤ M
  bounds : ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    let X := profiles.value p τ z
    (∀ j, |X j| < ε) ∧
    complexify (factor.arguments p X 0) ∈
      ball (cellCenter (r := profiles.count) (factor.ordinary p)) factor.radius ∧
    |factor.value p X 0 - 1| < ε
  identity : ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    P.scalar p (τ, z) = amplitude p * Real.rpow τ (clockPower : ℝ) *
      z ^ statePower * factor.value p (profiles.value p τ z) 0

/-- Annulus data fit a frame: profile count and powers, argument count,
factor bound and room, and the two annulus powers. -/
def AnnulusData.FitsFrame {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) : Prop :=
  N.profiles.FitsFrame F ∧
    (N.factor.ordinaryCount + N.profiles.count + 1 ≤ F.argumentCountBound ∧
      N.factor.field.bound ≤ F.analyticBound ∧ F.room ≤ N.factor.radius) ∧
    N.clockPower ∈ F.clockPowers ∧ N.statePower ∈ F.statePowers

/-- The profile coefficients as a vector. -/
def annulusChiD {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) (p : Space a) :
    Space N.profiles.count :=
  fun j => N.profiles.coefficient j p

/-- The amplitude in an oriented logarithmic clock. -/
def signedAmpD {P : ScalarIdentityPiece A} (C : LogChartAtlas P) {ε : ℝ}
    (N : AnnulusData P ε) (p : Space a) : ℝ :=
  (C.sign : ℝ) * N.amplitude p

/-- The same frame with a quarter of its room. -/
def frameQuarter (F : TerminalAnalyticFrame) : TerminalAnalyticFrame where
  clockPowers := F.clockPowers
  statePowers := F.statePowers
  profilePowers := F.profilePowers
  profileCountBound := F.profileCountBound
  argumentCountBound := F.argumentCountBound
  analyticBound := F.analyticBound
  analyticBound_positive := F.analyticBound_positive
  room := F.room / 4
  room_positive := by have := F.room_positive; positivity
  regularMargin := F.regularMargin
  regularMargin_positive := F.regularMargin_positive
  rateMargin := F.rateMargin
  rateMargin_positive := F.rateMargin_positive

variable {P : ScalarIdentityPiece A}

set_option maxHeartbeats 1000000 in
/-- At an actual point, the factor arguments of an annulus form lie within
the tolerance of the real ordinary center. -/
theorem form_args_near {ε : ℝ} (N : AnnulusForm P ε) (hε0 : 0 ≤ ε)
    (x : Space (a + 2)) (hx : x ∈ P.region) :
    dist (complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0))
      (cellCenter (r := N.profiles.count) (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) ≤ ε := by
  obtain ⟨hX, -, -⟩ := N.bounds _ hx
  rw [dist_eq_norm]
  have hsub : complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0) -
      cellCenter (r := N.profiles.count) (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) =
      complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2) 0 -
        Fin.append (Fin.append (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))
          (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ))) := by
    ext l
    simp [cellCenter, complexify, Pi.sub_apply, Complex.ofReal_sub]
  rw [hsub, norm_complexify]
  refine (pi_norm_le_iff_of_nonneg hε0).mpr fun l => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
    · simpa [ScalarFactor.arguments] using hε0
    · have h := (hX n).le
      simpa [ScalarFactor.arguments] using h
  · simpa [ScalarFactor.arguments] using hε0

set_option maxHeartbeats 1000000 in
/-- Actual ordinary centers of an annulus form lie within one and a half
radii of the factor center. -/
theorem form_actual_center {ε : ℝ} (N : AnnulusForm P ε) (hε : ε ≤ N.factor.radius / 2)
    (hε0 : 0 ≤ ε) (x : Space (a + 2)) (hx : x ∈ P.region) :
    dist (cellCenter (r := N.profiles.count) (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))))
      N.factor.center ≤ 3 * N.factor.radius / 2 := by
  obtain ⟨-, hball, -⟩ := N.bounds _ hx
  have h1 := form_args_near N hε0 x hx
  have h2 : dist (complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
        (P.coordinate x).2) 0)) N.factor.center < N.factor.radius := hball
  have h3 := dist_triangle (cellCenter (r := N.profiles.count)
    (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))))
    (complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
        (P.coordinate x).2) 0)) N.factor.center
  rw [dist_comm] at h1
  linarith

set_option maxHeartbeats 1000000 in
/-- An annulus form with small tolerance gives annulus data with a quarter
of its radius. -/
def formData {ε : ℝ} (N : AnnulusForm P ε) (hε : ε < N.factor.radius / 4)
    (hε0 : 0 ≤ ε) : AnnulusData P ε where
  profiles := N.profiles
  factor := ⟨N.factor.ordinaryCount, N.factor.ordinary, N.factor.radius / 4,
    by have := N.factor.radius_positive; positivity, N.factor.field⟩
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero := N.amplitude_nonzero
  positive_state := N.positive_state
  normalized := fun x _ => N.normalized _
  room := by
    intro x hx z hz
    have hR := N.factor.radius_positive
    have hc := form_actual_center N (by linarith) hε0 x hx
    apply N.factor.larger_room
    rw [mem_ball] at hz ⊢
    have := dist_triangle z (cellCenter (r := N.profiles.count)
      (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) N.factor.center
    show dist z N.factor.center < 2 * N.factor.radius
    have hz' : dist z (cellCenter (r := N.profiles.count)
      (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) < 2 * (N.factor.radius / 4) := hz
    linarith
  ordinary_bound := by
    refine ⟨‖N.factor.center‖ + 3 * N.factor.radius / 2, fun x hx => ?_⟩
    have hR := N.factor.radius_positive
    have hc := form_actual_center N (by linarith) hε0 x hx
    have hcc : ‖cellCenter (r := N.profiles.count)
        (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))‖ ≤
        3 * N.factor.radius / 2 + ‖N.factor.center‖ := by
      have h := dist_triangle (cellCenter (r := N.profiles.count)
        (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) N.factor.center 0
      simp only [dist_zero_right] at h
      linarith
    have hcomp : ∀ l, ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) l‖ ≤
        ‖cellCenter (r := N.profiles.count)
          (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))‖ := by
      intro l
      have h1 := norm_le_pi_norm (cellCenter (r := N.profiles.count)
        (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))))
        (Fin.castAdd 1 (Fin.castAdd N.profiles.count l))
      simpa [cellCenter, complexify, Complex.norm_real] using h1
    have hM : 0 ≤ 3 * N.factor.radius / 2 + ‖N.factor.center‖ := by positivity
    have := (pi_norm_le_iff_of_nonneg hM).mpr fun l => le_trans (hcomp l) hcc
    show ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j))‖ ≤
      ‖N.factor.center‖ + 3 * N.factor.radius / 2
    linarith
  bounds := by
    intro x hx
    obtain ⟨hX, -, h3⟩ := N.bounds _ hx
    refine ⟨hX, ?_, ?_⟩
    · rw [mem_ball]
      exact lt_of_le_of_lt (form_args_near N hε0 x hx) hε
    · have h4 := abs_nonneg (∑ j, (N.profiles.statePower j : ℝ) *
        N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2 j *
        fderiv ℝ (fun Y => N.factor.value (fun j => x (Fin.castAdd 2 j)) Y 0)
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
            (P.coordinate x).2) (Pi.single j 1))
      show |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2) 0 - 1| < ε
      linarith
  identity := N.identity

theorem formData_fits {ε : ℝ} (N : AnnulusForm P ε) (hε : ε < N.factor.radius / 4)
    (hε0 : 0 ≤ ε) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F) :
    (formData N hε hε0).FitsFrame (frameQuarter F) := by
  obtain ⟨h1, ⟨h2a, h2b, h2c⟩, h3, h4, -⟩ := hfit
  refine ⟨h1, ⟨h2a, h2b, ?_⟩, h3, h4⟩
  show F.room / 4 ≤ N.factor.radius / 4
  linarith

#print axioms formData
#print axioms formData_fits

end Hilbert16.TerminalAnnuli
