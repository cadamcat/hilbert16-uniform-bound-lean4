import Hilbert16.Blueprint.Controls
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactFactorRooms
/-! # One scalar factor for the contact chart of a terminal box

The old ordinary inputs, the baseline-scaled pure-time profiles, and the
state stay ordinary. The only new profile is the relative clock, so its
exponent is one before any later tolerance is chosen.
Source: 09-subdivision.tex:130–146,384–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem boxContact_last_index (n : ℕ) :
    Fin.last n = Fin.natAdd n (0 : Fin 1) := by
  apply Fin.ext
  simp [Fin.natAdd, Fin.last]

theorem boxCastSucc_eq_castAdd {n : ℕ} (i : Fin n) :
    i.castSucc = Fin.castAdd 1 i := by
  apply Fin.ext
  simp

theorem boxContactBase_castSucc {a o : ℕ} (X : ScalarProfiles a) (ordinary : Space o)
    (coefficient : Fin X.count → ℝ) (z z' : ℝ) (k : Fin (o + X.count)) :
    boxContactBase X ordinary coefficient z k.castSucc =
      boxContactBase X ordinary coefficient z' k.castSucc := by
  rw [boxCastSucc_eq_castAdd]
  simp only [boxContactBase, Fin.addCases_left]

theorem boxContactBase_last {a o : ℕ} (X : ScalarProfiles a) (ordinary : Space o)
    (coefficient : Fin X.count → ℝ) (z : ℝ) :
    boxContactBase X ordinary coefficient z (Fin.last (o + X.count)) = z := by
  rw [boxContact_last_index]
  simp only [boxContactBase, Fin.addCases_right]

theorem boxContactWeight_last {a o : ℕ} (X : ScalarProfiles a) :
    boxContactWeight (o := o) X (Fin.last (o + X.count)) = 0 := by
  rw [boxContact_last_index]
  simp only [boxContactWeight, Fin.addCases_right]

/-- The baseline-scaled box argument is the parameter part, with the state
restored in the last coordinate. The state weight is zero. -/
theorem boxContact_scaled_eq_snoc {a o : ℕ} (X : ScalarProfiles a) (ordinary : Space o)
    (coefficient : Fin X.count → ℝ) (z baseline : ℝ) :
    Fin.snoc (fun k : Fin (o + X.count) =>
        boxContactBase X ordinary coefficient 0 k.castSucc *
          baseline ^ (boxContactWeight (o := o) X k.castSucc)) z =
      fun j => boxContactBase X ordinary coefficient z j *
        baseline ^ (boxContactWeight (o := o) X j) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last, boxContactBase_last, boxContactWeight_last, Real.rpow_zero,
      mul_one]
  · intro k
    rw [Fin.snoc_castSucc, boxContactBase_castSucc]

theorem snoc_elim0 (t : ℝ) :
    Fin.snoc (Fin.elim0 : Fin 0 → ℝ) t = fun _ : Fin 1 => t := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
  · intro k
    exact k.elim0

theorem fin_cast_add_zero {o : ℕ} (i : Fin (o + 0)) :
    Fin.cast (Nat.add_zero o) i = i := by
  apply Fin.ext
  simp [Fin.coe_cast]

theorem contactOrdered_zero_profiles {o : ℕ} (ordinary : Space o) (state clock : ℝ) :
    contactOrderedArgument ordinary (Fin.elim0 : Fin 0 → ℝ) state clock =
      Fin.snoc (Fin.snoc ordinary state) clock := by
  simp only [contactOrderedArgument, Fin.append_elim0, Function.comp_def, fin_cast_add_zero]

/-- With no leftover profile slot, the contact argument is the baseline-scaled
box argument followed by the relative clock. -/
theorem contactOrdered_box_baseline {a o : ℕ} (X : ScalarProfiles a) (ordinary : Space o)
    (coefficient : Fin X.count → ℝ) (z baseline clock : ℝ) :
    contactOrderedArgument
        (fun k : Fin (o + X.count) =>
          boxContactBase X ordinary coefficient 0 k.castSucc *
            baseline ^ (boxContactWeight (o := o) X k.castSucc))
        (Fin.elim0 : Fin 0 → ℝ) z clock =
      Fin.snoc (fun j =>
        boxContactBase X ordinary coefficient z j *
          baseline ^ (boxContactWeight (o := o) X j)) clock := by
  rw [contactOrdered_zero_profiles]
  congr 1
  exact boxContact_scaled_eq_snoc X ordinary coefficient z baseline

end Hilbert16.TerminalModels
