import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.BoxKernels.SimpleNonzero.Cut
import Hilbert16.BoxKernels.SimpleNonzero.Pending.ClockNotConst
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
/-!
# Splitting a box with nonzero time exponent at two levels of `B τ^λ`

For `0 < c < q`, the levels `u = c` and `u = q` of the cut quantity
`u = B τ^λ` cut a box into the pieces `u < c`, `c < u < q` and `u > q`.
The cut quantity is constant on no open subset of a physical fiber, so the
three pieces are dense in every fiber. Letter families for the actual
subarcs staying in each range give a split of the box.
Source: 10-terminal.tex:9–19, 350–360, 1135–1145.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

theorem boxCutValue_append (N : TerminalBoxForm P ε) (p : Space a) (z : Plane) :
    boxCutValue N (Fin.append p (planeCoordinates z)) =
      N.amplitude p * Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1
        (N.clockPower : ℝ) := by
  unfold boxCutValue
  congr 2
  funext j
  simp

/-- With nonzero time exponent the cut quantity is constant on no nonempty
open subset of a physical fiber. -/
theorem boxCutValue_not_const (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0)
    (p : Space a) {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ {z | Fin.append p (planeCoordinates z) ∈ P.region}) (c : ℝ) :
    ¬ ∀ z ∈ U, boxCutValue N (Fin.append p (planeCoordinates z)) = c := by
  intro h
  obtain ⟨z₀, hz₀⟩ := hne
  have hB : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hsub hz₀)
    simpa using this
  have hlamR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  refine clock_not_const_on_open P p hU ⟨z₀, hz₀⟩ hsub
    (P.coordinate (Fin.append p (planeCoordinates z₀))).1 fun z hz => ?_
  have hτ : ∀ w ∈ U, 0 < (P.coordinate (Fin.append p (planeCoordinates w))).1 :=
    fun w hw => P.positive_clock _ (hsub hw)
  have e1 := h z hz
  have e0 := h z₀ hz₀
  rw [boxCutValue_append] at e1 e0
  have hpow : Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1 (N.clockPower : ℝ) =
      Real.rpow (P.coordinate (Fin.append p (planeCoordinates z₀))).1 (N.clockPower : ℝ) :=
    mul_left_cancel₀ hB.ne' (e1.trans e0.symm)
  have key := congrArg (fun t : ℝ => t ^ (N.clockPower : ℝ)⁻¹) hpow
  simp only [Real.rpow_eq_pow] at key
  rwa [← Real.rpow_mul (hτ z hz).le, ← Real.rpow_mul (hτ z₀ hz₀).le, mul_inv_cancel₀ hlamR,
    Real.rpow_one, Real.rpow_one] at key

/-- Every point of a physical fiber is a limit of fiber points with a
different but arbitrarily close value of the cut quantity. -/
theorem boxCutValue_mem_closure (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0)
    (p : Space a) {z : Plane} (hz : Fin.append p (planeCoordinates z) ∈ P.region)
    {r : ℝ} (hr : 0 < r) :
    z ∈ closure {w : Plane | Fin.append p (planeCoordinates w) ∈ P.region ∧
      boxCutValue N (Fin.append p (planeCoordinates w)) ≠
        boxCutValue N (Fin.append p (planeCoordinates z)) ∧
      |boxCutValue N (Fin.append p (planeCoordinates w)) -
        boxCutValue N (Fin.append p (planeCoordinates z))| < r} := by
  set u := fun w : Plane => boxCutValue N (Fin.append p (planeCoordinates w)) with hu
  have hO : IsOpen ({w : Plane | Fin.append p (planeCoordinates w) ∈ P.region} ∩
      u ⁻¹' Metric.ball (u z) r) :=
    (boxCutValue_continuousOn N p).isOpen_inter_preimage (P.region_fiber_open p) Metric.isOpen_ball
  rw [mem_closure_iff]
  intro o ho hzo
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  refine boxCutValue_not_const N hlam p (ho.inter hO) ⟨z, hzo, hz, Metric.mem_ball_self hr⟩
    (fun w hw => hw.2.1) (u z) fun w hw => ?_
  by_contra hne
  have hmem : w ∈ o ∩ {w : Plane | Fin.append p (planeCoordinates w) ∈ P.region ∧
      boxCutValue N (Fin.append p (planeCoordinates w)) ≠
        boxCutValue N (Fin.append p (planeCoordinates z)) ∧
      |boxCutValue N (Fin.append p (planeCoordinates w)) -
        boxCutValue N (Fin.append p (planeCoordinates z))| < r} :=
    ⟨hw.1, hw.2.1, hne, by simpa [Real.dist_eq] using hw.2.2⟩
  rw [hempty] at hmem
  exact hmem

/-- The fibers of the part of a box where the cut quantity lies in an open
set are open. -/
theorem boxCut_fiber_open (N : TerminalBoxForm P ε) {T : Set ℝ} (hT : IsOpen T) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ {x | boxCutValue N x ∈ T}} :=
  (boxCutValue_continuousOn N p).isOpen_inter_preimage (P.region_fiber_open p) hT

/-- The part of a box below a level of the cut quantity is definable. -/
theorem boxCut_lt_definable (N : TerminalBoxForm P ε)
    (hu : Preparation.GloballySubanalyticOn P.region (boxCutValue N)) (c : ℝ) :
    Preparation.GloballySubanalytic (P.region ∩ {x | boxCutValue N x ∈ Iio c}) := by
  have h := ((Preparation.GloballySubanalyticOn.const P.region_definable c).sub hu
    P.region_definable).positive
  convert h using 1
  ext x
  simp [sub_pos]

/-- The part of a box above a level of the cut quantity is definable. -/
theorem boxCut_gt_definable (N : TerminalBoxForm P ε)
    (hu : Preparation.GloballySubanalyticOn P.region (boxCutValue N)) (c : ℝ) :
    Preparation.GloballySubanalytic (P.region ∩ {x | boxCutValue N x ∈ Ioi c}) := by
  have h := (hu.sub (Preparation.GloballySubanalyticOn.const P.region_definable c)
    P.region_definable).positive
  convert h using 1
  ext x
  simp [sub_pos]

/-- The part of a box between two levels of the cut quantity is definable. -/
theorem boxCut_between_definable (N : TerminalBoxForm P ε)
    (hu : Preparation.GloballySubanalyticOn P.region (boxCutValue N)) (c q : ℝ) :
    Preparation.GloballySubanalytic (P.region ∩ {x | boxCutValue N x ∈ Ioo c q}) := by
  convert (boxCut_gt_definable N hu c).inter (boxCut_lt_definable N hu q) using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioi, mem_Iio]
  tauto

/-- Cutting a box with nonzero time exponent along finitely many open sets of
values of `B τ^λ` that cover a punctured neighbourhood of every positive value
gives a split, once each cut piece has a catalog.
Source: 10-terminal.tex:9–19, 350–360, 1135–1145. -/
theorem box_cut_split_family (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0)
    {m : ℕ} (T : Fin m → Set ℝ) (hT : ∀ l, IsOpen (T l))
    (hdef : ∀ l, Preparation.GloballySubanalytic (P.region ∩ {x | boxCutValue N x ∈ T l}))
    (hpunct : ∀ y : ℝ, 0 < y → ∃ r > 0, ∀ y', |y' - y| < r → y' ≠ y → ∃ l, y' ∈ T l)
    (hcat : ∀ l, Nonempty (TerminalPieceCatalog
      (pieceCut P {x | boxCutValue N x ∈ T l} (boxCut_fiber_open N (hT l)) (hdef l)))) :
    Nonempty (TerminalPieceSplit P ε) := by
  have hdense : ∀ p, {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      ⋃ l, closure {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩
        {x | boxCutValue N x ∈ T l}} := by
    intro p z hz
    simp only [mem_ofPred_eq] at hz
    have hpos : 0 < boxCutValue N (Fin.append p (planeCoordinates z)) := boxCutValue_pos N hz
    obtain ⟨r, hr, hcov⟩ := hpunct _ hpos
    have hcl := boxCutValue_mem_closure N hlam p hz hr
    have hsub : {w : Plane | Fin.append p (planeCoordinates w) ∈ P.region ∧
        boxCutValue N (Fin.append p (planeCoordinates w)) ≠
          boxCutValue N (Fin.append p (planeCoordinates z)) ∧
        |boxCutValue N (Fin.append p (planeCoordinates w)) -
          boxCutValue N (Fin.append p (planeCoordinates z))| < r} ⊆
        ⋃ l, {w : Plane | Fin.append p (planeCoordinates w) ∈ P.region ∩
          {x | boxCutValue N x ∈ T l}} := by
      rintro w ⟨hw, hne, habs⟩
      obtain ⟨l, hl⟩ := hcov _ habs hne
      exact mem_iUnion.mpr ⟨l, hw, hl⟩
    have := closure_mono hsub hcl
    rw [closure_iUnion_of_finite] at this
    exact this
  exact ⟨{
    count := m
    piece := fun l => pieceCut P {x | boxCutValue N x ∈ T l} (boxCut_fiber_open N (hT l)) (hdef l)
    subset := fun l => inter_subset_left
    dense := hdense
    forms := fun l => Or.inr (Or.inl ⟨PieceCut.boxCut N⟩)
    catalog := fun l => Classical.choice (hcat l) }⟩

end Hilbert16.BoxKernels
