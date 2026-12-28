import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualForm
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
/-!
# Residual additive specs of large-weight annuli

The residual equation `z_W = κ D G(ω, (Y, Ẽ), γ/w, z)` in the rescaled action
clock `W = w / D` is a residual additive model (B). Its slow profiles are the
shifted pure profiles `Y_j` (exponents `a_j`) and the ratio `γ / w` (exponent
`-1`); a fast profile is a left layer when `κ b_j < 0` and a right layer when
`κ b_j > 0`, with integer weight `D |b_j|` and power `a_j`. To keep one index
set, every list carries all profile slots: the field reads a pure slot from
the slow list and a fast slot as the sum of its left and right entries, and
ignores the other entries, which carry zero amplitudes at actual points; the
unused slow entries get the exponent `1` and the unused layer entries the
weight `1`. The field vanishes when both layer tuples vanish.
Source: 10-terminal.tex:486-517; 06-additive.tex:62-79.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC polyC mkArgC fieldComap)

variable {k r : ℕ}

section Layout

variable (k r)

/-- The argument space of the residual additive field: slow, left, right,
state, ordinary. -/
abbrev BArg := ComplexSpace ((r + 1) + r + r + 1 + k)

variable {k r}

def bX (w : BArg k r) : ComplexSpace (r + 1) := fun j =>
  w (Fin.castAdd k (Fin.castAdd 1 (Fin.castAdd r (Fin.castAdd r j))))

def bE (w : BArg k r) : ComplexSpace r := fun j =>
  w (Fin.castAdd k (Fin.castAdd 1 (Fin.castAdd r (Fin.natAdd (r + 1) j))))

def bH (w : BArg k r) : ComplexSpace r := fun j =>
  w (Fin.castAdd k (Fin.castAdd 1 (Fin.natAdd (r + 1 + r) j)))

def bZ (w : BArg k r) : ℂ := w (Fin.castAdd k (Fin.natAdd (r + 1 + r + r) 0))

def bEta (w : BArg k r) : ComplexSpace k := fun l => w (Fin.natAdd (r + 1 + r + r + 1) l)

/-- Assemble a residual additive field argument. -/
def bAppend (X : ComplexSpace (r + 1)) (E H : ComplexSpace r) (z : ℂ) (η : ComplexSpace k) :
    BArg k r :=
  Fin.append (Fin.append (Fin.append (Fin.append X E) H) (fun _ : Fin 1 => z)) η

theorem bX_append (X : ComplexSpace (r + 1)) (E H : ComplexSpace r) (z : ℂ) (η : ComplexSpace k) :
    bX (bAppend X E H z η) = X := by funext j; simp [bX, bAppend]

theorem bE_append (X : ComplexSpace (r + 1)) (E H : ComplexSpace r) (z : ℂ) (η : ComplexSpace k) :
    bE (bAppend X E H z η) = E := by funext j; simp [bE, bAppend]

theorem bH_append (X : ComplexSpace (r + 1)) (E H : ComplexSpace r) (z : ℂ) (η : ComplexSpace k) :
    bH (bAppend X E H z η) = H := by funext j; simp [bH, bAppend]

theorem bZ_append (X : ComplexSpace (r + 1)) (E H : ComplexSpace r) (z : ℂ) (η : ComplexSpace k) :
    bZ (bAppend X E H z η) = z := by simp [bZ, bAppend]

theorem bEta_append (X : ComplexSpace (r + 1)) (E H : ComplexSpace r) (z : ℂ)
    (η : ComplexSpace k) : bEta (bAppend X E H z η) = η := by funext l; simp [bEta, bAppend]

/-- The residual profile slots read from a residual additive argument: a pure
slot from the slow list, a fast slot as the sum of its layer entries, and the
ratio from the last slow entry. -/
def bSlots (b : Fin r → ℚ) (w : BArg k r) : ComplexSpace (r + 1) :=
  Fin.snoc (fun j => if b j = 0 then bX w (Fin.castSucc j) else bE w j + bH w j)
    (bX w (Fin.last r))

/-- The map from residual additive arguments to residual field arguments. -/
def bMap (b : Fin r → ℚ) (w : BArg k r) : ComplexSpace (k + (r + 1) + 1) :=
  mkArgC (bEta w) (bSlots b w) (bZ w)

theorem bMap_add (b : Fin r → ℚ) (w w' : BArg k r) : bMap b (w + w') = bMap b w + bMap b w' := by
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [bMap, mkArgC, bEta]
    · simp only [bMap, mkArgC, Fin.append_left, Fin.append_right, Pi.add_apply]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [bSlots, bX]
      · simp only [bSlots, Fin.snoc_castSucc]
        split_ifs
        · simp [bX]
        · simp only [bE, bH, Pi.add_apply]; ring
  · simp [bMap, mkArgC, bZ]

theorem bMap_smul (b : Fin r → ℚ) (c : ℂ) (w : BArg k r) : bMap b (c • w) = c • bMap b w := by
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [bMap, mkArgC, bEta]
    · simp only [bMap, mkArgC, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [bSlots, bX]
      · simp only [bSlots, Fin.snoc_castSucc]
        split_ifs
        · simp [bX]
        · simp only [bE, bH, Pi.smul_apply, smul_eq_mul]; ring
  · simp [bMap, mkArgC, bZ]

/-- The map as a continuous complex-linear map. -/
def bMapL (b : Fin r → ℚ) : BArg k r →L[ℂ] ComplexSpace (k + (r + 1) + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := bMap b
      map_add' := bMap_add b
      map_smul' := bMap_smul b }

theorem bMapL_apply (b : Fin r → ℚ) (w : BArg k r) : bMapL b w = bMap b w := rfl

theorem bMap_real (b : Fin r → ℚ) (x : Space ((r + 1) + r + r + 1 + k))
    (i : Fin (k + (r + 1) + 1)) : (bMapL b (complexify x) i).im = 0 := by
  rw [bMapL_apply]
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [bMap, mkArgC, bEta, complexify]
    · simp only [bMap, mkArgC, Fin.append_left, Fin.append_right]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [bSlots, bX, complexify]
      · simp only [bSlots, Fin.snoc_castSucc]
        split_ifs
        · simp [bX, complexify]
        · simp [bE, bH, complexify]
  · simp [bMap, mkArgC, bZ, complexify]

end Layout

/-- The slow list: the pure slots with exponents `a_j`, unused slots with
exponent `1`, and the ratio with exponent `-1`. -/
def residSlow (a b : Fin r → ℚ) (hnc : ∀ j, a j ≠ 0 ∨ b j ≠ 0) : SlowProfileList where
  count := r + 1
  exponent := Fin.snoc (fun j => if b j = 0 then a j else 1) (-1)
  nonzero := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp only [Fin.snoc_castSucc]
      split_ifs with h
      · rcases hnc j with h' | h'
        · exact h'
        · exact absurd h h'
      · exact one_ne_zero

/-- The integer charge `D |b|` (at least `1`). -/
def chargeOf (D : ℕ) (q : ℚ) : ℕ := max 1 (⌈(D : ℚ) * |q|⌉).toNat

theorem chargeOf_pos (D : ℕ) (q : ℚ) : 0 < chargeOf D q :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- A charge list on all slots: weight `D |b_j|` on the slots of one side,
weight `1` elsewhere. -/
def residCharges (side : Fin r → Prop) [DecidablePred side] (b : Fin r → ℚ) (D : ℕ) :
    ChargeList where
  count := r
  weight := fun j => if side j then chargeOf D (b j) else 1
  positive := by
    intro j
    split_ifs
    · exact chargeOf_pos D (b j)
    · exact one_pos

/-- The left side for the sign `κ`: fast slots with `κ b_j < 0`. -/
def leftSide (κ : ℝ) (b : Fin r → ℚ) (j : Fin r) : Prop := κ * (b j : ℝ) < 0

/-- The right side for the sign `κ`: fast slots with `κ b_j > 0`. -/
def rightSide (κ : ℝ) (b : Fin r → ℚ) (j : Fin r) : Prop := 0 < κ * (b j : ℝ)

instance (κ : ℝ) (b : Fin r → ℚ) : DecidablePred (leftSide κ b) :=
  fun _ => Classical.dec _

instance (κ : ℝ) (b : Fin r → ℚ) : DecidablePred (rightSide κ b) :=
  fun _ => Classical.dec _

/-- The profile radius of the residual additive specs. -/
def residProfR (ρ₁ ρ₃ : ℝ) : ℝ := min ρ₁ ρ₃ / 4

/-- The state radius of the residual additive specs. -/
def residStateR (ρ₁ ρ₃ : ℝ) : ℝ := min ρ₁ ρ₃ / 2

variable {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ρ₁ ρ₃ M C : ℝ} {ω₀ : Space k}

theorem norm_bSlots_le (b : Fin r → ℚ) (w : BArg k r) :
    ‖bSlots b w‖ ≤ ‖bX w‖ + (‖bE w‖ + ‖bH w‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [bSlots, Fin.snoc_last]
    have := norm_le_pi_norm (bX w) (Fin.last r)
    linarith [norm_nonneg (bE w), norm_nonneg (bH w)]
  · simp only [bSlots, Fin.snoc_castSucc]
    split_ifs
    · have := norm_le_pi_norm (bX w) (Fin.castSucc j)
      linarith [norm_nonneg (bE w), norm_nonneg (bH w)]
    · have h1 := norm_le_pi_norm (bE w) j
      have h2 := norm_le_pi_norm (bH w) j
      have := norm_add_le (bE w j) (bH w j)
      linarith [norm_nonneg (bX w)]

/-- Residual additive arguments inside the spec boxes map into the room of
the residual field. -/
theorem bMap_mem (Rd : AnnularResidual f a b (complexify ω₀) ρ₁ ρ₃ M C)
    (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃) (X : ComplexSpace (r + 1)) (E H : ComplexSpace r) (z : ℂ)
    (η : ComplexSpace k) (hX : ‖X‖ < residProfR ρ₁ ρ₃) (hE : ‖E‖ < residProfR ρ₁ ρ₃)
    (hH : ‖H‖ < residProfR ρ₁ ρ₃) (hz : ‖z - ((0 : ℝ) : ℂ)‖ < residStateR ρ₁ ρ₃)
    (hη : ‖η - complexify ω₀‖ < ρ₁) :
    bMap b (bAppend X E H z η) ∈ Rd.resid.domain := by
  have hm : 0 < min ρ₁ ρ₃ := lt_min hρ₁ hρ₃
  have hm1 : min ρ₁ ρ₃ ≤ ρ₁ := min_le_left _ _
  have hm3 : min ρ₁ ρ₃ ≤ ρ₃ := min_le_right _ _
  unfold residProfR at hX hE hH
  unfold residStateR at hz
  simp only [Complex.ofReal_zero, sub_zero] at hz
  have hS : ‖bSlots b (bAppend X E H z η)‖ < 3 * (min ρ₁ ρ₃ / 4) := by
    have := norm_bSlots_le b (bAppend X E H z η)
    rw [bX_append, bE_append, bH_append] at this
    linarith
  apply Rd.resid_room
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold bMap; rw [ordA_mkArgC, bEta_append]; exact hη
  · unfold bMap; rw [profA_mkArgC]; linarith
  · show ‖bMap b (bAppend X E H z η) (Fin.last _) - 0‖ < ρ₁
    unfold bMap; rw [lastA_mkArgC, bZ_append, sub_zero]; linarith
  · show ‖argProfC (bMap b (bAppend X E H z η))‖ < ρ₃
    unfold bMap; rw [profA_mkArgC]; linarith
  · show ‖bMap b (bAppend X E H z η) (Fin.last _)‖ < ρ₃
    unfold bMap; rw [lastA_mkArgC, bZ_append]; linarith

/-- The residual additive spec of residual data around the real center `ω₀`
for the sign `κ` and the charge unit `D`: field `κ D · G` read through the
slot map, state center `0`, parameter center `ω₀`.
Source: 10-terminal.tex:486-517. -/
def residualSpec (Rd : AnnularResidual f a b (complexify ω₀) ρ₁ ρ₃ M C)
    (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃) (hnc : ∀ j, a j ≠ 0 ∨ b j ≠ 0) (κ : ℝ) (D : ℕ) :
    AdditiveBSpec where
  slow := residSlow a b hnc
  left := residCharges (leftSide κ b) b D
  right := residCharges (rightSide κ b) b D
  leftPower := a
  rightPower := a
  ordinaryDimension := k
  field := fieldComap Rd.resid (bMapL b) (bMap_real b) (κ * D)
  stateCenter := 0
  stateRadius := residStateR ρ₁ ρ₃
  stateRadius_positive := by unfold residStateR; have := lt_min hρ₁ hρ₃; positivity
  parameterCenter := ω₀
  parameterRadius := ρ₁
  parameterRadius_positive := hρ₁
  profileRadius := residProfR ρ₁ ρ₃
  profileRadius_positive := by unfold residProfR; have := lt_min hρ₁ hρ₃; positivity
  larger_room := by
    intro X E H z η hX hE hH hz hη
    exact bMap_mem Rd hρ₁ hρ₃ X E H z η hX hE hH hz hη
  zero_fast := by
    intro X z η hX hz hη
    show ((κ * D : ℝ) : ℂ) * Rd.resid.value (bMapL b (bAppend X 0 0 z η)) = 0
    have hmem := bMap_mem Rd hρ₁ hρ₃ (b := b) X 0 0 z η hX
      (by rw [norm_zero]; unfold residProfR; have := lt_min hρ₁ hρ₃; positivity)
      (by rw [norm_zero]; unfold residProfR; have := lt_min hρ₁ hρ₃; positivity) hz hη
    rw [bMapL_apply, Rd.resid_zero _ hmem, mul_zero]
    intro j hj
    unfold bMap
    rw [profA_mkArgC]
    simp only [bSlots, Fin.snoc_castSucc, if_neg hj]
    have e1 := bE_append (k := k) (r := r) X 0 0 z η
    have e2 := bH_append (k := k) (r := r) X 0 0 z η
    rw [e1, e2]; simp

/-- The room data of a residual additive spec depend only on the profile
powers, the sign, the charge unit, the ordinary dimension and the constants
of the residual data. -/
theorem additiveBRoomData_residualSpec
    (Rd : AnnularResidual f a b (complexify ω₀) ρ₁ ρ₃ M C)
    (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃) (hnc : ∀ j, a j ≠ 0 ∨ b j ≠ 0) (κ : ℝ) (D : ℕ) :
    Elimination.additiveBRoomData (residualSpec Rd hρ₁ hρ₃ hnc κ D) =
      ⟨residSlow a b hnc, residCharges (leftSide κ b) b D, residCharges (rightSide κ b) b D,
        a, a, k, (|κ * D| + 1) * Rd.resid.bound / residStateR ρ₁ ρ₃⟩ := rfl

end Hilbert16.PowerAnnuli
