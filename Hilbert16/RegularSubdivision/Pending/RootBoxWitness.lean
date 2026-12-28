import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Pending.RootBoxField
import Hilbert16.RegularSubdivision.Pending.RootBoxGood
import Hilbert16.RegularSubdivision.Pending.RootBoxSet
import Hilbert16.TerminalModels.BoxDataChoice
/-! # The data of a simple-root box with a state room are admissible

The ordinary inputs and profile coefficients of a terminal box whose simple
root keeps its state room satisfy `RootBoxData` over every parameter, and a
good root gives, for the cut-off factor field, a simple zero with the same
margin and the same state room.
Source: 09-subdivision.tex:370–401.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Filter Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Pure-time profile values in terms of `rootProfileAt`. -/
theorem profiles_value_eq_rootProfileAt (P : ScalarIdentityPiece A) (X : ScalarProfiles a)
    (x : Space (a + 2)) :
    X.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1 =
      rootProfileAt P X.clockPower (fun j => X.coefficient j (fun i => x (Fin.castAdd 2 i))) x := by
  funext j
  simp only [ScalarProfiles.value, rootProfileAt, Real.rpow_eq_pow, Real.one_rpow, mul_one]

/-- A good root gives, for the cut-off field, a simple zero with the same margin
and the same state room. -/
theorem rootGood_cut {P : ScalarIdentityPiece A} {k n : ℕ} {E : BoundedAnalyticField (k + n + 1)}
    {C : ComplexSpace (k + n + 1)} {R ε c : ℝ} {r : Fin n → ℚ} {p : Space a} {o : Space k}
    {b Y : Space n} {y : ℝ} (hR : 0 < R) (hroom : Metric.ball C (2 * R) ⊆ E.domain) (T : ℝ)
    (h : RootGood P E C R ε c r p o b Y y) :
    (cutField E C R T hroom).realValue (rootArgs o Y y) = 0 ∧
      c ≤ |deriv (fun z => (cutField E C R T hroom).realValue (rootArgs o Y z)) y| ∧
      ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p → rootProfileAt P r b x = Y →
        |(P.coordinate x).2 - y| < ε ∧ ∀ w ∈ uIcc y (P.coordinate x).2,
          complexify (rootArgs o Y w) ∈ Metric.ball C R ∧
            c / 2 ≤ |deriv (fun z => (cutField E C R T hroom).realValue (rootArgs o Y z)) w| := by
  have hsub : Metric.ball C R ⊆ Metric.ball C (2 * R) := Metric.ball_subset_ball (by linarith)
  obtain ⟨hb, hz, hm, hx⟩ := h
  refine ⟨by rw [cutField_realValue_of_mem E C R T hroom (hsub hb)]; exact hz, ?_, ?_⟩
  · rw [deriv_eq_stateSlope, cutField_stateSlope E C R T hroom o Y (hsub hb), deriv_eq_stateSlope]
    exact hm
  · intro x hx' hp hY
    obtain ⟨he, hw⟩ := hx x hx' hp hY
    refine ⟨he, fun w hw' => ?_⟩
    obtain ⟨h1, h2⟩ := hw w hw'
    refine ⟨h1, ?_⟩
    rw [deriv_eq_stateSlope, cutField_stateSlope E C R T hroom o Y (hsub h1), deriv_eq_stateSlope]
    exact h2

/-- The original root of a simple-root box with a state room is a good root. -/
theorem rootGood_of_form {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) {c : ℝ}
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      c ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧ c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hstate : N.RootStateRoom root c) {x : Space (a + 2)} (hx : x ∈ P.region) :
    RootGood P N.factor.field N.factor.center N.factor.radius ε c N.profiles.clockPower
      (fun i => x (Fin.castAdd 2 i)) (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
      (fun j => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
      (root (fun i => x (Fin.castAdd 2 i))
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)) := by
  obtain ⟨h0, hd, -, -, -⟩ := hroot x hx
  have hs := hstate x hx
  refine ⟨(hs _ left_mem_uIcc).1, h0, ?_, ?_⟩
  · rw [← deriv_eq_stateSlope]
    exact hd
  · intro x' hx' hp' hY'
    obtain ⟨-, -, he', -, -⟩ := hroot x' hx'
    have hs' := hstate x' hx'
    have hX' : N.profiles.value (fun i => x' (Fin.castAdd 2 i)) (P.coordinate x').1 1 =
        N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 := by
      rw [profiles_value_eq_rootProfileAt P, hp']
      exact hY'
    dsimp only at he' hs'
    rw [hX'] at he' hs'
    rw [hp'] at he' hs'
    refine ⟨he', fun w hw => ?_⟩
    obtain ⟨h1, h2⟩ := hs' w hw
    refine ⟨h1, ?_⟩
    rw [← deriv_eq_stateSlope]
    exact h2

/-- The data of a simple-root box with a state room satisfy `RootBoxData` over
every parameter. -/
theorem rootBoxData_of_form {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) {c : ℝ}
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      c ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧ c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hstate : N.RootStateRoom root c) (p : Space a) :
    ∃ y₀, RootBoxData P N.factor.field N.factor.center N.factor.radius ε c
      N.profiles.clockPower N.clockPower p (N.factor.ordinary p)
      (fun j => N.profiles.coefficient j p) y₀ := by
  classical
  have part1 : ∃ α : ℝ, 0 < α ∧ ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p →
      Hilbert16.TerminalModels.BoxDataAt P N.factor.field N.factor.center N.factor.radius
        N.profiles.clockPower N.clockPower ε 0 (N.factor.ordinary p)
        (fun j => N.profiles.coefficient j p) α x := by
    refine ⟨if 0 < N.amplitude p then N.amplitude p else 1, by split_ifs <;> linarith, ?_⟩
    intro x hx hp
    have hpos : 0 < N.amplitude p := hp ▸ N.amplitude_positive x hx
    have h := Hilbert16.TerminalModels.boxDataAt_of_form N hx (c := 0) (abs_nonneg _)
    rw [hp] at h
    simpa only [hpos, ↓reduceIte] using h
  have part2 : ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p →
      ∃ y, RootGood P N.factor.field N.factor.center N.factor.radius ε c N.profiles.clockPower
        p (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (rootProfileAt P N.profiles.clockPower (fun j => N.profiles.coefficient j p) x) y := by
    intro x hx hp
    have h := rootGood_of_form N root hroot hstate hx
    rw [profiles_value_eq_rootProfileAt P, hp] at h
    exact ⟨_, h⟩
  by_cases h0 : ∃ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) = p ∧
      rootProfileAt P N.profiles.clockPower (fun j => N.profiles.coefficient j p) x = 0
  · obtain ⟨x, hx, hp, hz⟩ := h0
    have h := rootGood_of_form N root hroot hstate hx
    rw [profiles_value_eq_rootProfileAt P, hp, hz] at h
    exact ⟨_, part1, part2, Or.inl h⟩
  · push Not at h0
    exact ⟨farState _ _, part1, part2, Or.inr ⟨rfl, fun x hx hp => h0 x hx hp⟩⟩

end Hilbert16.RegularSubdivision
