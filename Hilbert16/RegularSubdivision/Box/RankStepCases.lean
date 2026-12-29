import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.RegularSubdivision.Box.SmallScalePositivePrecutResponse
import Hilbert16.RegularSubdivision.Box.PositiveCriticalTerminalFamilies
import Hilbert16.RegularSubdivision.Box.BoxJetResponseAssembly
import Hilbert16.ScalarSubdivision.FiniteRationalBoxRoom
import Hilbert16.ScalarSubdivision.NegativeCriticalCharts
import Hilbert16.RegularSubdivision.Box.SignedCriticalSubdivision
import Hilbert16.ScalarSubdivision.SignedNearClockCells
import Hilbert16.RegularSubdivision.Box.CellTerminalMembership
import Hilbert16.RegularSubdivision.Box.TerminalPieceRestriction
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.RegularSubdivision.Box.ReflectedBoxStates
import Hilbert16.ScalarSubdivision.JetNormConversions
/-! # Rank step by least-jet responses

At a uniform box, assign each point to the least jet index whose modulus
reaches its margin multiple of the box scale. Order zero is already a
nozero terminal box; order one is a simple-root terminal box; each higher
selected index continues through signed near-center children of definite
lower rank_reg or terminal form. Thresholds descend: the selected margin is
fixed first and the lower-jet smallness follows it.
Source: 09-subdivision.tex:355–419,433–477,514–555.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A lower bound on the `m`-th state jet in terms of `physicalBoxScale` turns a
subpiece `Q` into a `UniformBoxForm Q` of order `m`. -/
def ScalarBoxState_reg.boxOfJetLowerBound_reg (s : ScalarBoxState_reg A)
    (m : ℕ) (θ : ℝ) (hθ : 0 < θ) (Q : ScalarIdentityPiece A)
    (hsub : Q.region ⊆ s.piece.region)
    (hcoord : Q.coordinate = s.piece.coordinate)
    (hscalar : Q.scalar = s.piece.scalar)
    (hsel : ∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
      ‖iteratedDeriv m (s.box.extension (fun j => x (Fin.castAdd 2 j))
        (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖) :
    UniformBoxForm Q where
  order := m
  radius := s.box.radius
  constant := (definablyScaledBox s.piece s.box).constant / θ
  radius_positive := s.box.radius_positive
  constant_positive := div_pos (definablyScaledBox s.piece s.box).constant_positive hθ
  scale p τ := θ * (definablyScaledBox s.piece s.box).scale p τ
  scale_positive x hx := by
    rw [hcoord]
    exact mul_pos hθ ((definablyScaledBox s.piece s.box).scale_positive x (hsub hx))
  extension := s.box.extension
  analytic := s.box.analytic
  actual x hx := by
    rw [hcoord, hscalar]
    exact s.box.actual x (hsub hx)
  estimates x hx := by
    have hest := (definablyScaledBox s.piece s.box).estimates x (hsub hx)
    refine ⟨?_, ?_, ?_⟩
    · rw [hcoord]
      exact hest.1
    · intro z hz
      rw [hcoord]
      calc
        ‖s.box.extension (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1 z‖ ≤
            (definablyScaledBox s.piece s.box).constant *
              (definablyScaledBox s.piece s.box).scale
                (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1 := hest.2.1 z hz
        _ = ((definablyScaledBox s.piece s.box).constant / θ) *
              (θ * (definablyScaledBox s.piece s.box).scale
                (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hθ)]
    · rw [hcoord]
      have hterm : θ * physicalBoxScale s.piece s.box x ≤
          ‖iteratedDeriv m (s.box.extension (fun j => x (Fin.castAdd 2 j))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ := hsel x hx
      have hle : ‖iteratedDeriv m (s.box.extension (fun j => x (Fin.castAdd 2 j))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ ≤
          ∑ k ∈ Finset.range (m + 1),
            ‖iteratedDeriv k (s.box.extension (fun j => x (Fin.castAdd 2 j))
              (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ :=
        Finset.single_le_sum
          (f := fun k => ‖iteratedDeriv k (s.box.extension (fun j => x (Fin.castAdd 2 j))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact hterm.trans hle

/-- Least index zero gives a uniform scalar lower bound on the piece.
Source: 09-subdivision.tex:365–366. -/
theorem zeroResponse_scalarBound_reg (s : ScalarBoxState_reg A)
    (θ : ℝ) (Q : ScalarIdentityPiece A)
    (hsub : Q.region ⊆ s.piece.region)
    (hsel : ∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
      ‖iteratedDeriv 0 (s.box.extension (fun j => x (Fin.castAdd 2 j))
        (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖) :
    ∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
      |s.piece.scalar (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x)| := by
  intro x hx
  have h := hsel x hx
  rw [boxZeroJet_norm_eq_scalar_abs s.piece s.box (hsub hx)] at h
  exact h

theorem exists_le_all_positive_fintype_reg {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i : ι, 0 < a i) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ i : ι, a₀ ≤ a i := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨a₀, ha₀, hle⟩ :=
    exists_le_all_positive (fun k => a (e.symm k)) (fun k => ha (e.symm k))
  exact ⟨a₀, ha₀, fun i => by simpa only [e.symm_apply_apply] using hle (e i)⟩

/-- Reflection sends the positive signed neighborhood of the reflected center
to the negative signed neighborhood of the original center on any chart `P`. -/
theorem reflected_signedNearCenterPiece_of_center_reg (P : ScalarIdentityPiece A)
    (C : ClockBandCenter a) (η : ℝ) :
    signedNearCenterPiece (stateReflectionPiece P) (reflectedClockBandCenter C) η
        (Or.inl rfl) =
      signedNearCenterPiece P C η (Or.inr rfl) := by
  apply scalarIdentityPiece_eq_of_data
  · ext x
    let R := stateReflectionPiece P
    let Cr := reflectedClockBandCenter C
    change
      (x ∈ (nearCenterClockPiece R Cr η).region ∧
        clockBasePoint (nearCenterClockPiece R Cr η) x ∈ Cr.base ∧
        0 < (1 : ℝ) * (((nearCenterClockPiece R Cr η).coordinate x).2 -
          Cr.center (clockBasePoint (nearCenterClockPiece R Cr η) x))) ↔
      (x ∈ (nearCenterClockPiece P C η).region ∧
        clockBasePoint (nearCenterClockPiece P C η) x ∈ C.base ∧
        0 < (-1 : ℝ) * (((nearCenterClockPiece P C η).coordinate x).2 -
          C.center (clockBasePoint (nearCenterClockPiece P C η) x)))
    have hcoordR : (nearCenterClockPiece R Cr η).coordinate = R.coordinate := rfl
    have hcoordP : (nearCenterClockPiece P C η).coordinate = P.coordinate := rfl
    have hclockR : clockBasePoint (nearCenterClockPiece R Cr η) = clockBasePoint R := by
      funext y
      rw [clockBasePoint_eq, clockBasePoint_eq, hcoordR]
    have hclockP : clockBasePoint (nearCenterClockPiece P C η) = clockBasePoint P := by
      funext y
      rw [clockBasePoint_eq, clockBasePoint_eq, hcoordP]
    have hcenter : Cr.center = fun q => -C.center q := rfl
    have hbaseCr : Cr.base = C.base := rfl
    rw [nearCenterClockPiece_mem, nearCenterClockPiece_mem, hclockR, hclockP, hcoordR, hcoordP]
    constructor
    · rintro ⟨⟨hxP, hbase, hdisp⟩, -, hpos⟩
      rw [stateReflectionPiece_clockBasePoint, hbaseCr] at hbase
      rw [stateReflectionPiece_clockBasePoint, stateReflectionPiece_coordinate, hcenter] at hdisp hpos
      refine ⟨⟨hxP, hbase, ?_⟩, hbase, ?_⟩
      · simpa only [neg_sub_neg, abs_neg, abs_sub_comm] using hdisp
      · simpa only [one_mul, neg_sub_neg, neg_one_mul, neg_sub] using hpos
    · rintro ⟨⟨hxP, hbase, hdisp⟩, -, hpos⟩
      rw [← stateReflectionPiece_clockBasePoint] at hbase hdisp hpos
      refine ⟨⟨hxP, hbase, ?_⟩, hbase, ?_⟩
      · rw [stateReflectionPiece_coordinate, hcenter]
        simpa only [neg_sub_neg, abs_neg, abs_sub_comm] using hdisp
      · rw [stateReflectionPiece_coordinate, hcenter]
        simpa only [one_mul, neg_sub_neg, neg_one_mul, neg_sub] using hpos
  · funext x
    have hcenter : (reflectedClockBandCenter C).center = fun q => -C.center q := rfl
    rw [signedNearCenterPiece_coordinate, signedNearCenterPiece_coordinate,
      stateReflectionPiece_coordinate, hcenter, stateReflectionPiece_clockBasePoint]
    ext
    · rfl
    · simp only [one_mul, neg_one_mul, neg_sub, neg_sub_neg]
  · funext p q
    rw [signedNearCenterPiece_scalar (stateReflectionPiece P)
        (reflectedClockBandCenter C) η (Or.inl rfl) p q.1 q.2,
      signedNearCenterPiece_scalar P C η (Or.inr rfl) p q.1 q.2]
    have hvalue : (reflectedClockBandCenter C).value p = -C.value p := rfl
    rw [hvalue, deriv.neg, stateReflectionPiece_scalar]
    have harg : -((-C.value p) q.1 + 1 * q.2) =
        C.value p q.1 + -1 * q.2 := by
      simp only [Pi.neg_apply, neg_add, neg_neg, one_mul, neg_one_mul]
    have hS : P.scalar p (q.1, -((-C.value p) q.1 + 1 * q.2)) =
        P.scalar p (q.1, C.value p q.1 + -1 * q.2) := by
      rw [harg]
    rw [hS]
    simp only [one_mul, mul_neg, neg_mul]
  · rfl

/-- Constant recentering of a `ScalarBoxState_reg` on a bounded state bin. -/
def ScalarBoxState_reg.centeredBin (s : ScalarBoxState_reg A) (c δ : ℝ) {r : ℝ}
    (hr : 0 < r) (hδ : δ ≤ r) (hroom : |c| + 2 * r ≤ 2 * s.box.radius) :
    ScalarBoxState_reg A where
  piece := centeredStateBinPiece s.piece c δ
  box := UniformBoxForm.centeredBin s.box c δ hr hδ hroom
  M := s.M
  q := s.q
  rationalData := s.rationalData.centeredBin c δ
  diskData := s.diskData.centeredBin c δ hr hδ hroom
  rational_definable :=
    s.rationalData.centeredBin_definable s.diskData.base_definable s.rational_definable c δ
  order_le := s.order_le
  bounded := s.bounded
  absolute_bound hb := by
    obtain ⟨M0, hM0, hbound⟩ := s.absolute_bound hb
    refine ⟨M0, hM0, fun x hx z hz => ?_⟩
    simpa only [UniformBoxForm.centeredBin, centeredStateBinPiece_coordinate] using
      hbound x hx.1 (z + (c : ℂ)) (complex_add_mem_larger_disk hroom hz)

end Hilbert16.ScalarSubdivision
