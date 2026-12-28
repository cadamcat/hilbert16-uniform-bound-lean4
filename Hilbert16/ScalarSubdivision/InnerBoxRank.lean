import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedInnerRationalDisks
import Hilbert16.ScalarSubdivision.PreparedInnerSlopeBoxes
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
/-! # Strict rank decrease for the actual inner box alternatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily parameterBase)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem exists_rank_child_of_order_drop (s : ScalarBoxState A)
    {R : ScalarIdentityPiece A} {M q : ℕ}
    (R_child : RationalScalarData R M q)
    (F : UniformBoxForm R) (D_child : RationalDiskData R_child F.radius)
    (hdef_child : R_child.DefinableOn D_child.base)
    (hM : F.order ≤ M) (horder : F.order < s.box.order) :
    ∃ t : ScalarBoxState A, t.piece = R ∧ t.rank < s.rank := by
  let t : ScalarBoxState A := ⟨R, F, M, q, R_child, D_child, hdef_child, hM, false, by simp⟩
  exact ⟨t, rfl, s.rank_lt_of_order_lt t horder⟩

/-- Retention introduces an actual absolute disk bound and removes one
rank bit. All other inner alternatives decrease the jet order.
Source: 09-subdivision.tex:543–555. -/
theorem exists_rank_child_of_inner_alternative (s : ScalarBoxState A)
    {n : ℕ} (hn : 0 < n) (horder : s.box.order = n + 1) (hs : s.bounded = false)
    {R : ScalarIdentityPiece A} {M q : ℕ}
    (R_child : RationalScalarData R M q)
    (F : UniformBoxForm R) (D_child : RationalDiskData R_child F.radius)
    (hdef_child : R_child.DefinableOn D_child.base)
    (hM : s.box.order ≤ M) (hcase : InnerBoxAlternative F n) :
    ∃ t : ScalarBoxState A, t.piece = R ∧ t.rank < s.rank := by
  rcases hcase with hlow | hfirst | ⟨hretained, B, hB, hbound⟩
  · apply exists_rank_child_of_order_drop s R_child F D_child hdef_child
    · omega
    · omega
  · apply exists_rank_child_of_order_drop s R_child F D_child hdef_child
    · omega
    · omega
  · let t : ScalarBoxState A :=
      ⟨R, F, M, q, R_child, D_child, hdef_child, by omega, true, fun _ => ⟨B, hB, hbound⟩⟩
    exact ⟨t, rfl, s.rank_lt_of_new_bound t (hretained.trans horder.symm) hs rfl⟩

theorem ScalarBoxState.exists_inner_rank_child_of_order_drop (s : ScalarBoxState A)
    {n N : ℕ} {θ : ℝ} (C : RegularCriticalBranch s.piece s.box n θ)
    {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    {δ H : ℝ} (hH : 0 < H) (hroom : δ * H ≤ s.box.radius / 4)
    {R : ScalarIdentityPiece A}
    (hsub : R.region ⊆ (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q i hne δ H).region)
    (hcoord : R.coordinate = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q i hne δ H).coordinate)
    (hscalar : R.scalar = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q i hne δ H).scalar)
    (F : UniformBoxForm R) (hr : F.radius = H) (horder : F.order < s.box.order) :
    ∃ t : ScalarBoxState A, t.piece = R ∧ t.rank < s.rank := by
  let R_core := s.innerCoreRationalData C hdef hopen Q i hne δ H
  let D_core := s.innerCoreDiskData C hV hdef hopen Q i hne hH hroom
  have hdef_core := s.innerCoreRational_definable C hV hdef hopen Q i hne hH hroom
  let R_child := R_core.restrictTo hsub hcoord hscalar
  let D_child := (D_core.restrictTo hsub hcoord hscalar).shrink F.radius_positive
    (by linarith [hr]) (fun x hx => (F.estimates x hx).1)
  have hM : F.order ≤ max (max s.M s.q) (s.q + 1) := by
    have := s.order_le
    omega
  exact exists_rank_child_of_order_drop s R_child F D_child hdef_core hM horder

theorem ScalarBoxState.exists_inner_rank_child_of_alternative (s : ScalarBoxState A)
    {n N : ℕ} {θ : ℝ} (C : RegularCriticalBranch s.piece s.box n θ)
    (hn : 0 < n) (horder : s.box.order = n + 1) (hs : s.bounded = false)
    {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    {δ H : ℝ} (hH : 0 < H) (hroom : δ * H ≤ s.box.radius / 4)
    {R : ScalarIdentityPiece A}
    (hsub : R.region ⊆ (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q i hne δ H).region)
    (hcoord : R.coordinate = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q i hne δ H).coordinate)
    (hscalar : R.scalar = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q i hne δ H).scalar)
    (F : UniformBoxForm R) (hr : F.radius = H) (hcase : InnerBoxAlternative F n) :
    ∃ t : ScalarBoxState A, t.piece = R ∧ t.rank < s.rank := by
  let R_core := s.innerCoreRationalData C hdef hopen Q i hne δ H
  let D_core := s.innerCoreDiskData C hV hdef hopen Q i hne hH hroom
  have hdef_core := s.innerCoreRational_definable C hV hdef hopen Q i hne hH hroom
  let R_child := R_core.restrictTo hsub hcoord hscalar
  let D_child := (D_core.restrictTo hsub hcoord hscalar).shrink F.radius_positive
    (by linarith [hr]) (fun x hx => (F.estimates x hx).1)
  have hM : s.box.order ≤ max (max s.M s.q) (s.q + 1) := by
    have := s.order_le
    omega
  exact exists_rank_child_of_inner_alternative s hn horder hs R_child F D_child hdef_core hM hcase

#print axioms exists_rank_child_of_order_drop
#print axioms exists_rank_child_of_inner_alternative
#print axioms ScalarBoxState.exists_inner_rank_child_of_order_drop
#print axioms ScalarBoxState.exists_inner_rank_child_of_alternative

end Hilbert16.ScalarSubdivision
