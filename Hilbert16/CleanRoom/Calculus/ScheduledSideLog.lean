import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.UniformCollarClears
/-! # The angular coordinate on the full side domain

At nonnegative signed height the original phase lies in its own
quadrant. The unit correction may cross the real ray, but the
change in the argument at such a point is small.
Source: `02-flags.tex:581–630`, `03-separation.tex:315–411,855–886`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open private ec_phase_lt_pi_div_two from Hilbert16.Separation.Pending.UniformCollarClears

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p j : Fin m}
  {a x : ℝ} {s : Bool} {z S : ℂ}

theorem scaleImaginary (le : j ≤ p) (hit : z ∈ (T.geometry.room s j).domain)
    (small : T.geometry.error.value z.re < 1) (up : 0 ≤ signedHeight s z) :
    let Z := (T.geometry.determination s j).scale p z
    (0 ≤ z.im → 0 ≤ Z.im) ∧ (z.im ≤ 0 → Z.im ≤ 0) := by
  let G := T.geometry
  let L := (G.determination s j).logarithm p z
  have axis (h : z.im = 0) : L.im = 0 := by
    have err := G.angular_imaginary s j p z le hit
    change |L.im - z.im * _| ≤ _ at err
    simpa [h] using err
  have atPoint : atHeight s z.re (signedHeight s z) ∈ (G.room s j).domain := by
    rwa [atHeight_signedHeight]
  have low : 0 ≤ lateralSign s * L.im := by
    have h := signedPhase_nonnegative G atPoint le up small.le
    change 0 ≤ lateralSign s * ((G.determination s j).logarithm p (atHeight s z.re (signedHeight s z))).im at h
    rwa [atHeight_signedHeight] at h
  have high : lateralSign s * L.im < Real.pi / 2 := by
    have h := ec_phase_lt_pi_div_two G atPoint le small
    change lateralSign s * ((G.determination s j).logarithm p (atHeight s z.re (signedHeight s z))).im < _ at h
    rwa [atHeight_signedHeight] at h
  change (0 ≤ z.im → 0 ≤ (Complex.exp L).im) ∧ (z.im ≤ 0 → (Complex.exp L).im ≤ 0)
  rw [Complex.exp_im]
  have nonneg : 0 ≤ z.im → 0 ≤ L.im ∧ L.im ≤ Real.pi := by
    intro hz
    rcases hz.eq_or_lt with same|pos
    · rw [axis same.symm]; exact ⟨le_rfl, Real.pi_pos.le⟩
    cases s <;> simp [lateralSign, signedHeight] at up low high <;> constructor <;> linarith [Real.pi_pos]
  have nonpos : z.im ≤ 0 → 0 ≤ -L.im ∧ -L.im ≤ Real.pi := by
    intro hz
    rcases hz.eq_or_lt with same|neg
    · rw [axis same, neg_zero]; exact ⟨le_rfl, Real.pi_pos.le⟩
    cases s <;> simp [lateralSign, signedHeight] at up low high <;> constructor <;> linarith [Real.pi_pos]
  constructor
  · intro hz
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (nonneg hz).1 (nonneg hz).2)
  intro hz
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (nonpos hz).1 (nonpos hz).2
  rw [Real.sin_neg, neg_nonneg] at h
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h

theorem sideArgument (le : j ≤ p) (hit : z ∈ (T.geometry.room s j).domain)
    (small : T.geometry.error.value z.re < 1) (up : 0 ≤ signedHeight s z)
    (close : ‖S - (T.geometry.determination s j).scale p z‖ ≤ 1) (high : 10 ≤ S.re) :
    (0 ≤ z.im → -(1 / 8) ≤ (Complex.log S).im) ∧ (z.im ≤ 0 → (Complex.log S).im ≤ 1 / 8) := by
  obtain ⟨plus, minus⟩ := scaleImaginary (T := T) le hit small up
  have bound := abs_le.mp ((Complex.abs_im_le_norm _).trans close)
  rw [Complex.sub_im] at bound
  have arg := Cleanup.abs_arg_le_of_re_ge S high
  rw [Complex.log_im]
  rcases le_or_gt 0 S.arg with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mp h)] at arg
    exact ⟨fun _ => by linarith, fun hz => by linarith [minus hz]⟩
  rw [abs_of_neg h, abs_of_neg (Complex.arg_neg_iff.mp h)] at arg
  exact ⟨fun hz => by linarith [plus hz], fun _ => by linarith⟩

#print axioms scaleImaginary
#print axioms sideArgument

end Hilbert16.CleanRoom.Route
