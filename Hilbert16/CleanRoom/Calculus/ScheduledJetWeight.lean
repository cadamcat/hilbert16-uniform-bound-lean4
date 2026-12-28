import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryCoefficientFreeJet
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.RateDefects
/-! # The holomorphic weight of a differentiated packet

The ordinary comparison uses the constant one. For a free
derivative use the actual free logarithm on the path. On every
earlier band the modulus of this holomorphic weight and the real
weight agree within a fixed factor.
Source: `02-flags.tex:581–630`, `04-calculus.tex:561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {s : Bool} {j node : Fin m} {z : ℂ} {start : ℝ}

structure JetWeight (F : FlagSignature m k) (node : Fin m) where
  power : ℝ
  factor : FreePath F → ℂ → ℂ
  analytic : ∀ (P : FreePath F) z, z ∈ P.domain → AnalyticAt ℂ (factor P) z
  compare : ∀ {P : FreePath F} (G : AngularGeometry P) s j z,
    j ≤ node → z ∈ (G.room s j).domain → G.error.value z.re ≤ 1 →
    ‖factor P z‖ ≤ Real.exp |power| * Real.exp (power * P.referenceLog node z.re) ∧
    Real.exp (power * P.referenceLog node z.re) ≤ Real.exp |power| * ‖factor P z‖

namespace JetWeight

def ordinary (F : FlagSignature m k) (node : Fin m) : JetWeight F node where
  power := 0
  factor _ _ := 1
  analytic _ _ _ := analyticAt_const
  compare _ _ _ _ _ _ _ := by simp

def free (F : FlagSignature m k) (l : Fin k) (w : ℝ) : JetWeight F (F.freeNode l) where
  power := w
  factor P z := Complex.exp (w * P.freeLog z l)
  analytic P z hz := (analyticAt_const.mul ((analyticAt_pi_iff.mp (P.freeLog_analytic z hz)) l)).cexp'
  compare {P} G s j z retained room small := by
    have err := (G.angular_real s j (F.freeNode l) z retained room).trans small
    rw [(G.determination s j).free_identity z (G.domain_inside s j room) l] at err
    have diff : |w * ((P.freeLog z l).re - P.referenceLog (F.freeNode l) z.re)| ≤ |w| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) err
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← Real.exp_add, Real.exp_le_exp]
    constructor <;> linarith [(abs_le.mp diff).1, (abs_le.mp diff).2]

variable (W : JetWeight F node)

def error (E : PacketEvaluation C T) (s : Bool) (j : Fin m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  W.factor T.path z * jetError E s j w z

theorem error_regular (E : PacketEvaluation C T)
    (room : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (hz : z ∈ (T.geometry.room s j).domain) (read : z ∈ E.domain s ⟨j.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    ContDiffAt ℝ 1 (W.error E s j w) z ∧
      pathDefect (W.error E s j w) z = W.factor T.path z * pathDefect ((E.raw s ⟨j.castSucc, 0⟩).jet w) z := by
  obtain ⟨smooth, defect⟩ := jetError_regular E room hz read w
  have hol := W.analytic T.path z (T.geometry.path_domain s j hz)
  refine ⟨(hol.contDiffAt.restrict_scalars ℝ).mul smooth, ?_⟩
  unfold error
  rw [pathDefect_mul (hol.differentiableAt.restrictScalars ℝ) (smooth.differentiableAt (by simp)),
    defect, pathDefect_eq_zero_of_differentiableAt hol.differentiableAt, mul_zero, add_zero]

theorem factor_le (time : BandClock T z.re start) (hz : z ∈ (T.geometry.room s j).domain)
    (retained : j ≤ node) :
    ‖W.factor T.path z‖ ≤ Real.exp (2 * |W.power|) *
      Real.exp (|W.power| * ((T.geometry.determination s j).logarithm j z).re) := by
  refine (W.compare T.geometry s j z retained hz time.accurate.le).1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have atNode := T.geometry.reference_positive s j node z.re hz.1
  have ordered : T.path.referenceLog node z.re ≤ T.path.referenceLog j z.re := time.ordered retained
  have diff := (abs_le.mp (time.log_le hz le_rfl)).1
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self W.power) (zero_le_one.trans atNode.le),
    mul_le_mul_of_nonneg_left (show T.path.referenceLog node z.re ≤
      ((T.geometry.determination s j).logarithm j z).re + 1 by linarith) (abs_nonneg W.power)]

theorem free_terminal_zero (E : PacketEvaluation C T) {w : List (ComplexDerivativeSlot (n + k))}
    {l : Fin k} (first : EarliestFreeDerivative (F := F) w l) (s : Bool) (j : Fin m) (z : ℂ) :
    jetError E s j w z = (E.raw s ⟨j.castSucc, 0⟩).jet w z := by
  obtain ⟨im, mem⟩ := first.1
  have free : ∃ slot ∈ w, n ≤ slot.1.val :=
    ⟨(Fin.natAdd n l, im), mem, by simp⟩
  rw [jetError, terminalJet, ordinaryCoefficientExtension_jet_eq_zero_of_free _ _ free, Pi.zero_apply, sub_zero]

#print axioms free
#print axioms error_regular
#print axioms factor_le
#print axioms free_terminal_zero

end JetWeight
end Hilbert16.CleanRoom.Route
