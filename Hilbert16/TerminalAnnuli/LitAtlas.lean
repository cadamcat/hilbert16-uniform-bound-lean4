import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Literal logarithmic atlases

From a literal chart presentation, the logarithms of the two tied slots of each
chart, each with a fixed sign and possibly with clock and state exchanged,
form a logarithmic chart atlas of any piece whose prepared clock and state
they compute. The atlas of the piece itself, its reversed clock, and the
exchanged atlases are of this form.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

/-- Signs of the logarithmic clock and state, and whether the two chart
slots are exchanged. -/
structure LogTieSpec where
  cA : ℚ
  cB : ℚ
  hA : cA = 1 ∨ cA = -1
  hB : cB = 1 ∨ cB = -1
  swap : Bool

theorem LogTieSpec.sq_one {c : ℚ} (h : c = 1 ∨ c = -1) : (c : ℝ) * c = 1 := by
  rcases h with h | h <;> simp [h]

theorem LogTieSpec.ne_zero {c : ℚ} (h : c = 1 ∨ c = -1) : (c : ℝ) ≠ 0 := by
  rcases h with h | h <;> simp [h]

/-- A logarithm divided by a sign is the logarithm times the sign. -/
theorem log_div_sign {c : ℚ} (h : c = 1 ∨ c = -1) (s : ℝ) :
    Real.log s / (c : ℝ) = (c : ℝ) * Real.log s := by
  rcases h with h | h
  · simp [h]
  · simp [h, div_neg]

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

namespace LiteralChartPresentation

variable (L : LiteralChartPresentation P)

/-- The slot giving the logarithmic clock. -/
def slotA (T : LogTieSpec) (j : Fin L.count) : Fin (L.aux j) :=
  if T.swap then L.stateSlot j else L.clockSlot j

/-- The slot giving the logarithmic state. -/
def slotB (T : LogTieSpec) (j : Fin L.count) : Fin (L.aux j) :=
  if T.swap then L.clockSlot j else L.stateSlot j

theorem slotA_pos (T : LogTieSpec) (j : Fin L.count) (x : Space (L.paramCount + 2))
    (hx : x ∈ L.posDomain j) : 0 < L.slot j (L.slotA T j) x := by
  unfold slotA
  split
  · exact hx.2.2
  · exact hx.2.1

theorem slotB_pos (T : LogTieSpec) (j : Fin L.count) (x : Space (L.paramCount + 2))
    (hx : x ∈ L.posDomain j) : 0 < L.slot j (L.slotB T j) x := by
  unfold slotB
  split
  · exact hx.2.1
  · exact hx.2.2

end LiteralChartPresentation

/-- A tie spec together with the atlas identities and coverage of a target
piece. -/
structure LitWitness (L : LiteralChartPresentation P) (P' : ScalarIdentityPiece A) where
  T : LogTieSpec
  identity : ∀ V, V.DegreeLE d → ∀ j (z : Plane),
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P'.region →
    Fin.append (L.param V) (planeCoordinates z) ∈ L.posDomain j →
      (T.cA : ℝ) * Real.log (L.slot j (L.slotA T j) (Fin.append (L.param V) (planeCoordinates z))) =
          (T.cA : ℝ) * Real.log (P'.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1 ∧
        (T.cB : ℝ) * Real.log (L.slot j (L.slotB T j) (Fin.append (L.param V) (planeCoordinates z))) =
          Real.log (P'.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2
  covered : ∀ V, V.DegreeLE d → ∀ z : Plane,
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P'.region →
      ∃ j, Fin.append (L.param V) (planeCoordinates z) ∈ L.posDomain j

/-- The literal logarithmic atlas of a witness. -/
def litAtlas (L : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (W : LitWitness L P') :
    LogChartAtlas P' where
  sign := W.T.cA
  sign_cases := W.T.hA
  paramCount := L.paramCount
  param := L.param
  count := L.count
  domain := L.posDomain
  domain_open := L.posDomain_open
  clock := fun j x => (W.T.cA : ℝ) * Real.log (L.slot j (L.slotA W.T j) x)
  state := fun j x => (W.T.cB : ℝ) * Real.log (L.slot j (L.slotB W.T j) x)
  clock_analytic := fun j x hx => analyticAt_const.mul
    ((analyticAt_log (L.slotA_pos W.T j x hx)).comp (L.slot_analytic j _ x hx.1))
  state_analytic := fun j x hx => analyticAt_const.mul
    ((analyticAt_log (L.slotB_pos W.T j x hx)).comp (L.slot_analytic j _ x hx.1))
  identity := W.identity
  covered := W.covered

/-- The witness of the piece itself (positive clock orientation or reversed). -/
def baseWitness (L : LiteralChartPresentation P) (hu : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (c : ℚ) (hc : c = 1 ∨ c = -1) : LitWitness L P where
  T := ⟨c, 1, hc, Or.inl rfl, false⟩
  identity := by
    intro V hV j z hz hd
    have h1 := L.slot_clock V hV j z hz hd.1
    have h2 := L.slot_state V hV j z hz hd.1
    simp only [LiteralChartPresentation.slotA, LiteralChartPresentation.slotB, Bool.false_eq_true,
      ite_false, Rat.cast_one, one_mul]
    exact ⟨by rw [h1], by rw [h2]⟩
  covered := fun V hV z hz => L.covered_pos hu V hV z hz

#print axioms litAtlas
#print axioms baseWitness

end Hilbert16.TerminalAnnuli
