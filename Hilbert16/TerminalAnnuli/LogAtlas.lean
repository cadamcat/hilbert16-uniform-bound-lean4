import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedKernel
/-!
# Finite logarithmic chart atlases and endpoint arguments

A finite atlas computes the logarithmic chart clock and state of a physical
point from a field-only parameter block and the point, jointly analytically on
open chart domains. This is exactly the input that the abstract fiberwise
analytic chart of a prepared piece does not provide; it is kept as explicit
data. From two charts, the field-only annulus data and a logarithmic mixed
spec, the endpoint arguments of the undamped mixed kernel are analytic
functions of the parameter block and the proposed endpoints.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

/-- A finite jointly analytic logarithmic chart atlas of a prepared piece. The
clock is the logarithmic chart clock with a fixed orientation sign. -/
structure LogChartAtlas {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) where
  sign : ℚ
  sign_cases : sign = 1 ∨ sign = -1
  paramCount : ℕ
  param : PolynomialVectorField → Space paramCount
  count : ℕ
  domain : Fin count → Set (Space (paramCount + 2))
  domain_open : ∀ j, IsOpen (domain j)
  clock : Fin count → Space (paramCount + 2) → ℝ
  state : Fin count → Space (paramCount + 2) → ℝ
  clock_analytic : ∀ j, AnalyticOnNhd ℝ (clock j) (domain j)
  state_analytic : ∀ j, AnalyticOnNhd ℝ (state j) (domain j)
  identity : ∀ V, V.DegreeLE d → ∀ j (z : Plane),
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region →
    Fin.append (param V) (planeCoordinates z) ∈ domain j →
      clock j (Fin.append (param V) (planeCoordinates z)) =
        (sign : ℝ) * Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1 ∧
      state j (Fin.append (param V) (planeCoordinates z)) =
        Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2
  covered : ∀ V, V.DegreeLE d → ∀ z : Plane,
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region →
      ∃ j, Fin.append (param V) (planeCoordinates z) ∈ domain j

/-- The same atlas with the reversed clock orientation. -/
def LogChartAtlas.neg {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    (C : LogChartAtlas P) : LogChartAtlas P where
  sign := -C.sign
  sign_cases := by rcases C.sign_cases with h | h <;> simp [h]
  paramCount := C.paramCount
  param := C.param
  count := C.count
  domain := C.domain
  domain_open := C.domain_open
  clock := fun j x => -C.clock j x
  state := C.state
  clock_analytic := fun j => (C.clock_analytic j).neg
  state_analytic := C.state_analytic
  identity := by
    intro V hV j z hz hd
    obtain ⟨h1, h2⟩ := C.identity V hV j z hz hd
    refine ⟨?_, h2⟩
    simp only [h1, Rat.cast_neg, neg_mul]
  covered := C.covered

section Blocks

/-- First block of a split vector, as a continuous linear map. -/
def blk1 (m n : ℕ) : Space (m + n) →L[ℝ] Space m :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd n i)

/-- Second block of a split vector, as a continuous linear map. -/
def blk2 (m n : ℕ) : Space (m + n) →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd m i)

@[simp] theorem blk1_append {m n : ℕ} (u : Space m) (v : Space n) :
    blk1 m n (Fin.append u v) = u := by
  funext i; simp [blk1]

@[simp] theorem blk2_append {m n : ℕ} (u : Space m) (v : Space n) :
    blk2 m n (Fin.append u v) = v := by
  funext i; simp [blk2]

theorem blk_append_eq {m n : ℕ} (y : Space (m + n)) :
    Fin.append (blk1 m n y) (blk2 m n y) = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [blk1, blk2]

/-- The plane point of the first two coordinates of an endpoint pair. -/
def leftPlaneL : Space 4 →L[ℝ] Space 2 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castLE (by norm_num) i)

/-- The plane point of the last two coordinates of an endpoint pair. -/
def rightPlaneL : Space 4 →L[ℝ] Space 2 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd 2 i)

theorem leftPlaneL_apply (e : Space 4) :
    leftPlaneL e = planeCoordinates (leftEndpoint e) := by
  funext i; fin_cases i <;> rfl

theorem rightPlaneL_apply (e : Space 4) :
    rightPlaneL e = planeCoordinates (rightEndpoint e) := by
  funext i; fin_cases i <;> rfl

end Blocks

#print axioms LogChartAtlas.neg
#print axioms blk_append_eq
#print axioms leftPlaneL_apply

end Hilbert16.TerminalAnnuli
