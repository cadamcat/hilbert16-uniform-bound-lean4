import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutPowerMove
import Hilbert16.CleanRoom.LayoutRecordDerivative
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
/-! # The distinguished inverse column at a center anchor

Apply the record estimate on the image ball at its center. The
derivative of its specified inverse is the inverse derivative of
the actual square map. The exogenous unit vector is inserted with
zero physical block.
Source: `05-elimination.tex:245–249,334–345,352–381,847–857`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric ContinuousLinearMap
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order precision : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

theorem append_residual_unit (n : ℕ) (ξ : Fin e) :
    Fin.append (0 : Space n) (Pi.single ξ 1 : Space e) =
      (Pi.single (Fin.natAdd n ξ) 1 : Space (n + e)) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    have ne : Fin.castAdd e j ≠ Fin.natAdd n ξ := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
      omega
    rw [Fin.append_left, Pi.single_eq_of_ne ne]
    rfl
  | right j =>
    by_cases h : j = ξ
    · simp [h]
    · have ne : Fin.natAdd n j ≠ Fin.natAdd n ξ := by
        intro eq
        apply h
        apply Fin.ext
        have hh := congrArg Fin.val eq
        simp only [Fin.val_natAdd] at hh
        omega
      rw [Fin.append_right, Pi.single_eq_of_ne h, Pi.single_eq_of_ne ne]

theorem LiftRequest.SchurAt.column (h : R.SchurAt old order precision)
    {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d a q ξ) (one : 1 ≤ order) (hits : C.Hits)
    (pos : ∀ᶠ i in atTop, 0 < R.referenceTransverse i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      ‖fderiv ℝ (L.output i) (L.anchor i)
        ((fderiv ℝ (L.square i) (L.anchor i)).inverse (Pi.single (Fin.natAdd Y.n ξ) 1))‖ ≤
          K * R.referenceTransverse i ^ precision := by
  rw [LiftRequest.SchurAt, mode] at h
  obtain ⟨c, d', K, hc, hd, hK, all⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [all, pos] with i hi hp
  obtain ⟨B, bound⟩ := hi
  let y := L.square i (L.anchor i)
  have inside : y ∈ ball y (d' * R.referenceTransverse i ^ old.image) :=
    mem_ball_self (mul_pos hd (pow_pos hp _))
  have back : B.inverse y = L.anchor i := B.left_inverse _
    (mem_ball_self (mul_pos hc (pow_pos hp _))) inside
  have dom : B.inverse y ∈ L.domain i := by
    change L.assemble i (B.inverse y) ∈ D.field.core.realDomain
    rw [back, L.assemble_anchor hits]
    exact D.anchors.admissible _
  have eq := L.inverseRecords_eq B one inside (L.square_differentiable dom)
    (L.output_differentiable dom)
  have col := bound y inside
  rw [eq, comp_apply, comp_apply, comp_apply, back] at col
  change ‖fderiv ℝ (L.output i) (L.anchor i) ((fderiv ℝ (L.square i) (L.anchor i)).inverse
    (Fin.append (0 : Space Y.n) (Pi.single ξ 1 : Space e)))‖ ≤ _ at col
  rwa [append_residual_unit] at col

#print axioms append_residual_unit
#print axioms LiftRequest.SchurAt.column

end Hilbert16.CleanRoom
