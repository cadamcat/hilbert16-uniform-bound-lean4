import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerError
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackAmbientHit
/-! # Recombining the transverse and lower input errors

The omitted physical coordinate is the last ordinary coordinate.
Every other input occurs in the lower projection with unchanged
position within its block. Both estimates use the same width.
Source: `05-elimination.tex:319–332,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw radius : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem ambient_dist_lt (proj : CommonInputs J I 1)
    (lower : ∀ i, (proj.ordinary i).val = i.val) {t : ℕ} {x : Space (I.n + I.k)}
    {δ : ℝ} (positive : 0 < δ)
    (hi : dist (R.hit t) (proj.project x) < δ)
    (ht : dist (R.physicalWidth (R.referenceIndex t))
      (x (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n)))) < δ) :
    dist (R.ambientHit t) x < δ := by
  refine (dist_pi_lt_iff positive).mpr fun j => ?_
  have read := (dist_pi_lt_iff positive).mp hi
  simp only [CommonInputs.project] at read
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨l, rfl⟩ := (finCongr R.augmented.1.symm).surjective j
    simp only [finCongr_apply, ambientHit, Fin.append_left, Fin.cast_cast, Fin.cast_eq_self]
    induction l using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ht
    | cast l =>
      have eq : Fin.cast R.augmented.1.symm l.castSucc = proj.ordinary l := Fin.ext (lower l).symm
      have h := read (Fin.castAdd J.k l)
      rw [Fin.append_left] at h
      rw [Fin.lastCases_castSucc, eq]
      exact h
  | right j =>
    have h := read (Fin.natAdd J.n (Fin.cast R.augmented.2.1 j))
    rw [Fin.append_right, Fin.cast_cast, Fin.cast_eq_self] at h
    rw [ambientHit, Fin.append_right]
    exact h

theorem ambient_error (proj : CommonInputs J I 1)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (move : PowerMove (proj.project ∘ V.atStart ∘ E.anchors.point) (R.hit ∘ time) ρ pw)
    (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (transverse : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop,
      dist (R.physicalWidth (R.referenceIndex (time i)))
        (V.atStart (E.anchors.point i)
          (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n)))) < c * ρ i ^ pw) :
    PowerMove (V.atStart ∘ E.anchors.point) (R.ambientHit ∘ time) ρ pw := by
  intro c hc
  filter_upwards [move c hc, transverse c hc, pos] with i hi ht hp
  have positive := mul_pos hc (pow_pos hp pw)
  exact ambient_dist_lt (R := R) (t := time i) (x := V.atStart (E.anchors.point i)) proj lower positive hi ht

theorem ambient_error_of_contraction (proj : CommonInputs J I 1)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (move : PowerMove (proj.project ∘ V.atStart ∘ E.anchors.point) (R.hit ∘ time) ρ pw)
    (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (contract : ∀ᶠ i in atTop,
      dist (R.physicalWidth (R.referenceIndex (time i)))
        (V.atStart (E.anchors.point i)
          (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n)))) ≤
        dist (R.ambientHit (time i)) (V.atStart (E.anchors.point i)) / 2) :
    PowerMove (V.atStart ∘ E.anchors.point) (R.ambientHit ∘ time) ρ pw := by
  intro c hc
  filter_upwards [move c hc, contract, pos] with i hi ht hp
  by_contra! h
  have hd := (mul_pos hc (pow_pos hp pw)).trans_le h
  exact lt_irrefl _ (ambient_dist_lt (R := R) (t := time i) (x := V.atStart (E.anchors.point i))
    proj lower hd (hi.trans_le h) (ht.trans_lt (half_lt_self hd)))

#print axioms ambient_dist_lt
#print axioms ambient_error_of_contraction
#print axioms ambient_error

end Hilbert16.CleanRoom.LiftRequest
