import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialExceptionalLargeSpeed
/-! # Exceptional bounds under a change of side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- A secant bound on a side barrier converts the residual at a trial
height into an estimate of the displacement of its zero.
Source: `02-flags.tex:602–630`. -/
theorem initialSide_height_error_le
    {B : ℝ → ℝ} {a b trial side slope error : ℝ}
    (trialInside : trial ∈ Icc a b) (sideInside : side ∈ Icc a b)
    (positive : 0 < slope)
    (secant : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      slope * (y - x) ≤ B x - B y)
    (residual : |B trial| ≤ error) (zeroSide : B side = 0) :
    |trial - side| ≤ error / slope := by
  apply (le_div_iff₀ positive).mpr
  rcases le_total trial side with below | above
  · rw [abs_of_nonpos (sub_nonpos.mpr below), neg_sub, mul_comm]
    have close := secant trial trialInside side sideInside below
    rw [zeroSide, sub_zero] at close
    exact close.trans ((le_abs_self _).trans residual)
  · rw [abs_of_nonneg (sub_nonneg.mpr above), mul_comm]
    have close := secant side sideInside trial trialInside above
    rw [zeroSide, zero_sub] at close
    exact close.trans ((neg_le_abs _).trans residual)

/-- At a free predecessor the original and the replacement paths have the
same real rate and entering exceptional term. An original room point
whose real scale is comparable to the replacement scale then supplies
the exceptional upper estimate there. Source: `02-flags.tex:581–634`. -/
theorem initialExceptional_transfer_at_free_predecessor
    {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
    (G : AngularGeometry P) (D : BandDetermination Q)
    (freeLog : P.freeLog = Q.freeLog)
    (uncapped : ∀ l, Q.uncappedAnchor (F.freeNode l) = P.uncappedAnchor (F.freeNode l))
    {sign : Bool} {j : Fin m} (jPositive : 0 < j.val)
    (predecessorFree : (⟨j.val - 1, by omega⟩ : Fin m) ∈ Set.range F.freeNode)
    {z v : ℂ} (oldInside : v ∈ (G.room sign j).domain) (sameColumn : v.re = z.re)
    (newLate : Q.start < z.re)
    {c α : ℝ} (constant : G.constant ≤ c) (nonnegative : 0 ≤ Q.enteringExceptional j)
    (comparable : ((G.determination sign j).scale j v).re ≤ α * (D.scale j z).re) :
    Real.log (2 + Q.rate ⟨j.val - 1, by omega⟩ z.re) ≤
      c * Q.enteringExceptional j + (α * G.error.value z.re) * (D.scale j z).re := by
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have entering (S : FreePath F) : S.enteringExceptional j = S.exceptional prev := by
    simp only [FreePath.enteringExceptional, dite_eq_left jPositive, prev]
  have oldLate : P.start < z.re := by
    rw [← sameColumn]
    exact G.path_start.trans_lt (by simpa only [G.common_start] using oldInside.1)
  obtain ⟨l, index⟩ := predecessorFree
  change F.freeNode l = prev at index
  have sameExceptional : Q.exceptional prev = P.exceptional prev := by
    simp only [← index, FreePath.exceptional, uncapped]
  have agree : P.referenceLog (F.freeNode l) =ᶠ[𝓝 z.re] Q.referenceLog (F.freeNode l) := by
    filter_upwards [Ioi_mem_nhds oldLate, Ioi_mem_nhds newLate] with u huP huQ
    rw [P.free_agreement l u huP, Q.free_agreement l u huQ, freeLog]
  have sameRate : P.rate prev z.re = Q.rate prev z.re := by
    rw [← index]
    exact agree.deriv_eq
  have sameEntering : Q.enteringExceptional j = P.enteringExceptional j := by
    rw [entering Q, entering P, sameExceptional]
  change Real.log (2 + Q.rate prev z.re) ≤ _
  calc
    _ ≤ G.constant * Q.enteringExceptional j +
        G.error.value z.re * ((G.determination sign j).scale j v).re := by
      rw [← sameRate, sameEntering, ← sameColumn]
      exact G.exceptional_speed_bound sign j jPositive v oldInside
    _ ≤ c * Q.enteringExceptional j +
        G.error.value z.re * (α * (D.scale j z).re) :=
      add_le_add (mul_le_mul_of_nonneg_right constant nonnegative)
        (mul_le_mul_of_nonneg_left comparable (G.error.nonnegative z.re))
    _ = _ := by ring

#print axioms initialSide_height_error_le
#print axioms initialExceptional_transfer_at_free_predecessor

end Hilbert16.FramePolynomial.ChartRoomAssembly
