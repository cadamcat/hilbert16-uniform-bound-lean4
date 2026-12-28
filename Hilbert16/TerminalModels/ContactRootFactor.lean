import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.ContactAnalyticFields
import Hilbert16.TerminalModels.ContactBoxFactor
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactChartBoxes
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactFactorRooms
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootChartCover
/-! # The contact chart factor in terms of the original factor

The Euler factor of one contact chart, written out: its ordinary arguments
are the original ordinary arguments and the profiles at the baseline clock,
and for every relative clock `s > -1` its value is `(1 + s) ^ (λ - 1)` times
the original factor at the profiles of the clock `baseline * (1 + s)`. At
relative clock zero the complex field is the original field.
Source: 09-subdivision.tex:130–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The Euler factor of one contact chart. -/
def contactChartFactor {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (c : Space a → ℝ)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain) : ScalarFactor a 1 where
  ordinaryCount := N.factor.ordinaryCount + N.profiles.count
  ordinary := fun p₀ k =>
    boxContactBase N.profiles (N.factor.ordinary p₀)
      (fun j => N.profiles.coefficient j p₀) 0 k.castSucc *
      (c p₀) ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles k.castSucc)
  center := swapLastTwoCLM (N.factor.ordinaryCount + N.profiles.count)
    (Fin.snoc chartCenter (0 : ℂ))
  radius := 2 * room
  radius_positive := mul_pos (by norm_num : (0 : ℝ) < 2) hroom
  field := contactFactorField (o := N.factor.ordinaryCount + N.profiles.count) (p := 0)
    ((N.clockPower : ℝ) - 1) (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
    N.factor.field
  larger_room := by
    intro z hz
    apply contactFactorField_chart_room (o := N.factor.ordinaryCount + N.profiles.count)
      (p := 0) _ _ N.factor.field chartCenter room hroom hball
    change dist z (swapLastTwoCLM _ (Fin.snoc chartCenter (0 : ℂ))) < 2 * (2 * room) at hz
    rw [show (2 : ℝ) * (2 * room) = 4 * room by ring] at hz
    exact hz

section

variable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (c : Space a → ℝ)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain)

theorem contactChartFactor_value_euler (p₀ : Space a) (clock state : ℝ) :
    (contactChartFactor N c chartCenter hroom hball).value p₀ (fun _ : Fin 1 => clock) state =
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles) N.factor.field).realValue
        (Fin.snoc (fun j =>
          boxContactBase N.profiles (N.factor.ordinary p₀)
            (fun k => N.profiles.coefficient k p₀) state j *
            (c p₀) ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles j))
          clock) := by
  rw [← snoc_elim0 clock, ScalarFactor.value, ScalarFactor.arguments,
    factorOrderedArgument_eq_append]
  show (contactFactorField (o := N.factor.ordinaryCount + N.profiles.count) (p := 0)
    ((N.clockPower : ℝ) - 1) (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
    N.factor.field).realValue (factorOrderedArgument
      (o := N.factor.ordinaryCount + N.profiles.count) (p := 0)
      (fun k : Fin (N.factor.ordinaryCount + N.profiles.count) =>
      boxContactBase N.profiles (N.factor.ordinary p₀)
        (fun j => N.profiles.coefficient j p₀) 0 k.castSucc *
        (c p₀) ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles k.castSucc))
      (Fin.elim0 : Fin 0 → ℝ) clock state) = _
  rw [contactFactorField_argument_value (o := N.factor.ordinaryCount + N.profiles.count) (p := 0)
      _ _ N.factor.field _ (Fin.elim0 : Fin 0 → ℝ) clock state]
  exact congrArg _
    (contactOrdered_box_baseline N.profiles (N.factor.ordinary p₀)
      (fun j => N.profiles.coefficient j p₀) state (c p₀) clock)

theorem contactChartFactor_ordinary (p₀ : Space a) :
    (contactChartFactor N c chartCenter hroom hball).ordinary p₀ =
      Fin.append (N.factor.ordinary p₀) (N.profiles.value p₀ (c p₀) 1) := by
  refine funext (fun (k : Fin (N.factor.ordinaryCount + N.profiles.count)) => ?_)
  have h := congr_fun (box_arguments_eq_weighted N.profiles N.pure_time (N.factor.ordinary p₀)
    p₀ (c p₀) 0) (Fin.castAdd 1 k)
  rw [Fin.append_left] at h
  exact h.symm

/-- The contact factor at relative clock `s > -1` is the Euler power times the
original factor at the profiles of the clock `baseline * (1 + s)`. -/
theorem contactChartFactor_value {p₀ : Space a} (hc : 0 < c p₀) {s : ℝ} (hs : 0 < 1 + s)
    (state : ℝ) :
    (contactChartFactor N c chartCenter hroom hball).value p₀ (fun _ : Fin 1 => s) state =
      (1 + s) ^ ((N.clockPower : ℝ) - 1) *
        N.factor.value p₀ (N.profiles.value p₀ (c p₀ * (1 + s)) 1) state := by
  rw [contactChartFactor_value_euler]
  have hlast : 0 < 1 + (Fin.snoc (fun j =>
      boxContactBase N.profiles (N.factor.ordinary p₀)
        (fun k => N.profiles.coefficient k p₀) state j *
        (c p₀) ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles j)) s :
      Space (N.factor.ordinaryCount + N.profiles.count + 1 + 1))
      (Fin.last (N.factor.ordinaryCount + N.profiles.count + 1)) := by
    rw [Fin.snoc_last]; exact hs
  rw [contactEulerField_real_value _ _ _ _ hlast, Fin.snoc_last]
  congr 1
  have hmap : contactRealArgumentMap (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
      (Fin.snoc (fun j =>
        boxContactBase N.profiles (N.factor.ordinary p₀)
          (fun k => N.profiles.coefficient k p₀) state j *
          (c p₀) ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles j)) s) =
      Fin.append (Fin.append (N.factor.ordinary p₀)
        (N.profiles.value p₀ (c p₀ * (1 + s)) 1)) (fun _ : Fin 1 => state) := by
    rw [box_arguments_eq_weighted N.profiles N.pure_time]
    funext j
    simp only [contactRealArgumentMap, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Real.mul_rpow hc.le hs.le]
    ring
  rw [hmap]
  rfl

/-- Joint arguments followed by a relative clock, in contact-field order, are
the swapped scalar-factor arguments. -/
theorem swap_factorArgs_clock {m : ℕ} (β : ComplexSpace m) (Y : ComplexSpace 1) (ζ : ℂ) :
    swapLastTwoCLM m (factorArgs β Y ζ) = Fin.snoc (jointArgs β ζ) (Y 0) := by
  have e1 : ((Fin.last m).castSucc : Fin (m + 1 + 1)) = Fin.castAdd 1 (Fin.natAdd m (0 : Fin 1)) :=
    Fin.ext (by simp)
  have e2 : (Fin.last (m + 1) : Fin (m + 1 + 1)) = Fin.natAdd (m + 1) (0 : Fin 1) :=
    Fin.ext (by simp)
  have e3 : (Fin.last m : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) := Fin.ext (by simp)
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [swapLastTwoCLM_apply, swapLastTwoIndex_last, Fin.snoc_last, e1]
    simp only [factorArgs, Fin.append_left, Fin.append_right]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [swapLastTwoCLM_apply, swapLastTwoIndex_castSucc_last, Fin.snoc_castSucc, e2, e3]
      simp only [factorArgs, jointArgs, Fin.append_right]
    · have hi : swapLastTwoIndex m j.castSucc.castSucc = j.castSucc.castSucc := by
        simp only [swapLastTwoIndex]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega
      have e4 : (j.castSucc.castSucc : Fin (m + 1 + 1)) = Fin.castAdd 1 (Fin.castAdd 1 j) :=
        Fin.ext (by simp)
      have e5 : (j.castSucc : Fin (m + 1)) = Fin.castAdd 1 j := Fin.ext (by simp)
      rw [swapLastTwoCLM_apply, hi, Fin.snoc_castSucc, e4, e5]
      simp only [factorArgs, jointArgs, Fin.append_left]

theorem contactChartFactor_dist (β : ComplexSpace (N.factor.ordinaryCount + N.profiles.count))
    (Y : ComplexSpace 1) (ζ : ℂ) :
    dist (factorArgs β Y ζ) (contactChartFactor N c chartCenter hroom hball).center =
      dist (Fin.snoc (jointArgs β ζ) (Y 0) : ComplexSpace _) (Fin.snoc chartCenter (0 : ℂ)) := by
  show dist (factorArgs β Y ζ) (swapLastTwoCLM _ (Fin.snoc chartCenter (0 : ℂ))) = _
  rw [← swapLastTwo_dist, swapLastTwoCLM_involutive, swap_factorArgs_clock]

/-- At relative clock zero the complex contact field is the original field. -/
theorem contactChartFactor_zero_section
    (β : ComplexSpace (N.factor.ordinaryCount + N.profiles.count)) (ζ : ℂ)
    (h : jointArgs β ζ ∈ N.factor.field.domain) :
    (contactChartFactor N c chartCenter hroom hball).field.value
        (factorArgs β (0 : ComplexSpace 1) ζ) = N.factor.field.value (jointArgs β ζ) := by
  show (contactEulerField _ _ N.factor.field).value
    (swapLastTwoCLM _ (factorArgs β (0 : ComplexSpace 1) ζ)) = _
  rw [swap_factorArgs_clock]
  exact (contactEulerField_zero_section _ _ N.factor.field _ h).2

end

end Hilbert16.TerminalModels
