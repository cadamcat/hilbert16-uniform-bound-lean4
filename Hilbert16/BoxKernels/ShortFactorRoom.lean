import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.NozeroLength
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.BoxKernels.ScaledBranch
import Hilbert16.Challenge
/-!
# Spare room for the initial factor read

A scale-free passage argument stores the ordinary factor coordinates, the
profile at the initial clock, the logarithmic length, the slope, and the
input state. The factor reads only the ordinary coordinates, that profile,
and the state. On a terminal box every region point lies in the open factor
ball of radius `radius`, while the factor is analytic on the ball of radius
`2 * radius`. The initial read is 1-Lipschitz, so every scale-free argument
within distance `radius` of a subarc's packed argument has its initial read
inside the analytic domain.
Source: 09-subdivision.tex:69–76,384–401 and 10-terminal.tex:160–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric
open scoped Topology

variable {n r : ℕ}

/-- Drop the logarithmic length and the slope, leaving the factor argument. -/
def packedPassageBody (x : Space ((n + (r + 2)) + 1)) : Space (n + (r + 2)) :=
  fun j => x j.castSucc

def packedInitialRead (x : Space ((n + (r + 2)) + 1)) : Space (n + r + 1) :=
  parameterFactorPoint (scaledOrdinary (packedPassageBody x))
    (scaledStartProfile (scaledTail (packedPassageBody x)))
    (x (Fin.last (n + (r + 2))))

@[simp] theorem packedPassageBody_snoc (body : Space (n + (r + 2))) (z : ℝ) :
    packedPassageBody (Fin.snoc body z) = body := by
  funext j
  simp [packedPassageBody, Fin.snoc_castSucc]

/-- The scale-free packing reads the ordinary block, the initial profile, and
the input state. -/
theorem scaledPassageArgument_initial_read (ordinary0 : Space n) (c : Space r)
    (exponent : Fin r → ℝ) (amplitude u v zIn : ℝ) :
    packedInitialRead
        (scaledPassageArgument ordinary0 c exponent amplitude u v zIn) =
      parameterFactorPoint ordinary0 (fun j => c j * Real.exp (exponent j * u)) zIn := by
  unfold packedInitialRead scaledPassageArgument
  rw [packedPassageBody_snoc, scaledOrdinary_append, scaledTail_append, Fin.snoc_last]
  congr 1
  funext j
  exact scaledStartProfile_snoc
    (fun i => c i * Real.exp (exponent i * u)) (v - u) (amplitude * (v - u)) j

theorem castSucc_eq_castAdd_one {m : ℕ} (i : Fin m) : i.castSucc = Fin.castAdd 1 i :=
  Fin.ext rfl

theorem packedInitialRead_apply_ordinary (x : Space ((n + (r + 2)) + 1)) (j : Fin n) :
    packedInitialRead x (Fin.castAdd 1 (Fin.castAdd r j)) =
      x (Fin.castAdd (r + 2) j).castSucc := by
  unfold packedInitialRead parameterFactorPoint packedPassageBody scaledOrdinary
  rw [Fin.append_left, Fin.append_left]

theorem packedInitialRead_apply_profile (x : Space ((n + (r + 2)) + 1)) (j : Fin r) :
    packedInitialRead x (Fin.castAdd 1 (Fin.natAdd n j)) =
      x (Fin.natAdd n (j.castSucc.castSucc)).castSucc := by
  unfold packedInitialRead parameterFactorPoint packedPassageBody scaledTail scaledStartProfile
  rw [Fin.append_left, Fin.append_right]

theorem packedInitialRead_apply_state (x : Space ((n + (r + 2)) + 1)) :
    packedInitialRead x (Fin.last (n + r)) = x (Fin.last (n + (r + 2))) := by
  unfold packedInitialRead parameterFactorPoint
  rw [Fin.append_right_eq_snoc]
  simp [Fin.snoc_last]

/-- Each factor coordinate is a coordinate of the packed argument, so the
initial read does not increase distance. -/
theorem packedInitialRead_dist_le (x y : Space ((n + (r + 2)) + 1)) :
    dist (packedInitialRead x) (packedInitialRead y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [packedInitialRead_apply_state, packedInitialRead_apply_state]
    simpa [Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (x - y) (Fin.last (n + (r + 2)))
  · refine Fin.addCases ?_ ?_ i
    · intro j
      simp_rw [castSucc_eq_castAdd_one (Fin.castAdd r j)]
      rw [packedInitialRead_apply_ordinary, packedInitialRead_apply_ordinary]
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (x - y) (Fin.castAdd (r + 2) j).castSucc
    · intro j
      simp_rw [castSucc_eq_castAdd_one (Fin.natAdd n j)]
      rw [packedInitialRead_apply_profile, packedInitialRead_apply_profile]
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (x - y) (Fin.natAdd n (j.castSucc.castSucc)).castSucc

theorem dist_complexify {m : ℕ} (p q : Space m) :
    dist (complexify p) (complexify q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ j, ‖(complexify p - complexify q) j‖ = ‖(p - q) j‖ := by
    intro j
    simp only [Pi.sub_apply, complexify, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rw [hcoord]
    exact norm_le_pi_norm (p - q) j
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rw [← hcoord]
    exact norm_le_pi_norm (complexify p - complexify q) j

/-- A real factor argument inside the open ball of radius `radius` keeps every
real point within distance `radius` inside the ball of radius `2 * radius`. -/
theorem nearby_initial_read_mem_double_ball {x y : Space ((n + (r + 2)) + 1)}
    {center : ComplexSpace (n + r + 1)} {radius : ℝ}
    (hx : complexify (packedInitialRead x) ∈ ball center radius)
    (hdist : dist y x < radius) :
    complexify (packedInitialRead y) ∈ ball center (2 * radius) := by
  rw [Metric.mem_ball] at hx ⊢
  have hstep : dist (complexify (packedInitialRead y)) (complexify (packedInitialRead x)) <
      radius := by
    rw [dist_complexify]
    exact lt_of_le_of_lt (packedInitialRead_dist_le y x) hdist
  have hle := dist_triangle (complexify (packedInitialRead y))
    (complexify (packedInitialRead x)) center
  have hsum : dist (complexify (packedInitialRead y)) (complexify (packedInitialRead x)) +
      dist (complexify (packedInitialRead x)) center < radius + radius :=
    add_lt_add hstep hx
  have htwo : radius + radius = 2 * radius := by ring
  linarith [hle, hsum, htwo]

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Scale-free packing of one scalar subarc, whether or not its logarithmic
length is bounded. -/
def subarcScaledArgument {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) :
    Space ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1) :=
  scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
    (N.factor.ordinary (A.parameter V))
    (fun j => N.profiles.coefficient j (A.parameter V))
    (fun j => (N.profiles.clockPower j : ℝ))
    (N.amplitude (A.parameter V))
    (Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1)
    (Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1)
    (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2

/-- At the initial endpoint the packed read is the factor argument of the box. -/
theorem subarc_initial_read_eq_arguments {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (subarc : ScalarSubarc P V curve start finish) :
    packedInitialRead (subarcScaledArgument N V curve start finish) =
      N.factor.arguments (A.parameter V)
        (N.profiles.value (A.parameter V)
          (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1 1)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2 := by
  let p := A.parameter V
  let startPoint := Fin.append p (planeCoordinates (curve start))
  let u : ℝ := Real.log (P.coordinate startPoint).1
  have hstart : startPoint ∈ P.region :=
    subarc.admissible start ⟨le_rfl, subarc.ordered.le⟩
  have hτ : 0 < (P.coordinate startPoint).1 := P.positive_clock startPoint hstart
  have hC : (fun j => N.profiles.coefficient j p * Real.exp ((N.profiles.clockPower j : ℝ) * u)) =
      N.profiles.value p (P.coordinate startPoint).1 1 := by
    funext j
    have hzero : (N.profiles.statePower j : ℝ) = 0 := by
      simp [N.pure_time j]
    simp only [ScalarProfiles.value, u]
    rw [hzero]
    simp_rw [Real.rpow_eq_pow]
    rw [Real.rpow_zero, mul_one]
    rw [mul_comm ((N.profiles.clockPower j : ℝ)) (Real.log (P.coordinate startPoint).1),
      ← Real.rpow_def_of_pos hτ]
  rw [subarcScaledArgument, scaledPassageArgument_initial_read, parameterFactorPoint_eq_arguments]
  rw [hC]

/-- The initial read of a subarc lies in the open factor ball. -/
theorem subarc_initial_read_mem_factor_ball {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (subarc : ScalarSubarc P V curve start finish) :
    complexify (packedInitialRead (subarcScaledArgument N V curve start finish)) ∈
      ball N.factor.center N.factor.radius := by
  let startPoint := Fin.append (A.parameter V) (planeCoordinates (curve start))
  have hstart : startPoint ∈ P.region :=
    subarc.admissible start ⟨le_rfl, subarc.ordered.le⟩
  have hp : (fun j => startPoint (Fin.castAdd 2 j)) = A.parameter V := by
    ext j
    simp [startPoint, Fin.append_left]
  rw [subarc_initial_read_eq_arguments N subarc]
  nth_rw 1 [← hp]
  nth_rw 1 [← hp]
  exact N.room startPoint hstart

/-- Every scale-free argument within one factor radius of a subarc packing has
its initial read in the factor's analytic domain. -/
theorem nearby_subarc_initial_read_in_factor_domain {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (subarc : ScalarSubarc P V curve start finish)
    {y : Space ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1)}
    (hdist : dist y (subarcScaledArgument N V curve start finish) < N.factor.radius) :
    complexify (packedInitialRead y) ∈ N.factor.field.domain :=
  N.factor.larger_room
    (nearby_initial_read_mem_double_ball (subarc_initial_read_mem_factor_ball N subarc) hdist)

#print axioms scaledPassageArgument_initial_read
#print axioms packedInitialRead_dist_le
#print axioms dist_complexify
#print axioms nearby_initial_read_mem_double_ball
#print axioms subarc_initial_read_eq_arguments
#print axioms subarc_initial_read_mem_factor_ball
#print axioms nearby_subarc_initial_read_in_factor_domain

end Hilbert16.BoxKernels
