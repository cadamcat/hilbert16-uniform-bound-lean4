import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.TerminalModels.ContactBoxScalar
import Hilbert16.TerminalModels.ContactEulerFields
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

/-- A supplied contact center packages the Euler field as one scalar factor.
Its radius and bound are fixed by that center, and on every contact bin the
changed scalar is the new amplitude times the new clock times the factor. -/
theorem contactClock_box_factor {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (room : ℝ) (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField ((N.clockPower : ℝ) - 1)
        (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
        N.factor.field).domain) :
    ∃ factor : ScalarFactor a 1,
      factor.radius = 2 * room ∧
      factor.field.bound = 2 * N.factor.field.bound ∧
      ∀ x ∈ contactBinRegion P B c ρ,
        let Q := contactClockPiece P hc ρ
        let p := fun i : Fin a => x (Fin.castAdd 2 i)
        let baseline := c p
        let θ := (Q.coordinate x).1
        let z := (Q.coordinate x).2
        Q.scalar p (θ, z) =
          (N.amplitude p * baseline ^ ((N.clockPower : ℝ) - 1)) * θ *
            factor.value p (fun _ : Fin 1 => θ / baseline) z := by
  obtain ⟨factor, _, hradius, hbound, _, _, hvalue⟩ :=
    exists_contact_scalar_factor (p := 0)
      (fun (p₀ : Space a) (k : Fin (N.factor.ordinaryCount + N.profiles.count)) =>
        boxContactBase N.profiles (N.factor.ordinary p₀)
          (fun j => N.profiles.coefficient j p₀) 0 k.castSucc *
          (c p₀) ^ (boxContactWeight (o := N.factor.ordinaryCount) N.profiles
            k.castSucc))
      ((N.clockPower : ℝ) - 1)
      (boxContactWeight (o := N.factor.ordinaryCount) N.profiles)
      N.factor.field chartCenter room hroom hball
  refine ⟨factor, hradius, hbound, ?_⟩
  intro x hx Q p baseline θ z
  have heuler := contactClock_box_euler N hc hcpos ρ x hx
  dsimp only at heuler
  have hQ : contactClockPiece P hc ρ = Q := by
    dsimp only [Q]
  have hp : (fun i : Fin a => x (Fin.castAdd 2 i)) = p := by
    dsimp only [p]
  have hbase : c (fun i : Fin a => x (Fin.castAdd 2 i)) = baseline := by
    dsimp only [baseline, p]
  have hθ : (Q.coordinate x).1 = θ := by
    dsimp only [θ]
  have hz : (Q.coordinate x).2 = z := by
    dsimp only [z]
  rw [hQ, hp, hbase, hθ, hz] at heuler
  rw [heuler, ← snoc_elim0 (θ / baseline)]
  have hcp : c p = baseline := by
    dsimp only [baseline]
  have hvalue' := hvalue p (Fin.elim0 : Fin 0 → ℝ) (θ / baseline) z
  rw [hcp] at hvalue'
  rw [hvalue']
  rw [← contactOrdered_box_baseline N.profiles (N.factor.ordinary p)
    (fun j => N.profiles.coefficient j p) z baseline (θ / baseline)]

#print axioms boxContact_last_index
#print axioms boxCastSucc_eq_castAdd
#print axioms boxContactBase_castSucc
#print axioms boxContactBase_last
#print axioms boxContactWeight_last
#print axioms boxContact_scaled_eq_snoc
#print axioms snoc_elim0
#print axioms fin_cast_add_zero
#print axioms contactOrdered_zero_profiles
#print axioms contactOrdered_box_baseline
#print axioms contactClock_box_factor

end Hilbert16.TerminalModels
