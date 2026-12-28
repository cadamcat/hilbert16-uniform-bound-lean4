import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Prepared powers in the actual positive Euler clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

theorem PreparedFamily.signed_distance {n N : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ} (Q : PreparedFamily C f)
    (z : Space (n + 1)) (hz : z ∈ C) :
    Q.side * (z (Fin.last n) - Q.center (Fin.init z)) =
      |z (Fin.last n) - Q.center (Fin.init z)| := by
  have hp := Q.centerSign z hz
  rcases Q.sideSign with hs | hs
  · rw [hs, one_mul] at hp ⊢
    exact (abs_of_pos hp).symm
  · rw [hs, neg_one_mul] at hp ⊢
    exact (abs_of_neg (by linarith)).symm

/-- The center closeness of preparation controls the exact Euler-clock
multiplier, including the zero-center alternative.
Source: 09-subdivision.tex:78–105. -/
theorem PreparedFamily.clock_multiplier_bounds {n N : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ} (Q : PreparedFamily C f)
    (z : Space (n + 1)) (hz : z ∈ C) (ht : 0 < z (Fin.last n)) :
    0 < |(z (Fin.last n) - Q.center (Fin.init z)) / z (Fin.last n)| ∧
      |(z (Fin.last n) - Q.center (Fin.init z)) / z (Fin.last n)| ≤ 1 := by
  have hne : z (Fin.last n) - Q.center (Fin.init z) ≠ 0 := by
    intro heq
    have h := Q.centerSign z hz
    rw [heq, mul_zero] at h
    exact lt_irrefl 0 h
  have hdist : |z (Fin.last n) - Q.center (Fin.init z)| ≤ z (Fin.last n) := by
    rcases Q.centerClose with hc | ⟨ε, _, hε, hclose⟩
    · have hp : Fin.init z ∈ parameterBase C :=
        ⟨z (Fin.last n), by simpa only [Fin.snoc_init_self] using hz⟩
      simp only [hc _ hp, sub_zero, abs_of_pos ht, le_refl]
    · have h := hclose z hz
      rw [abs_of_pos ht] at h
      nlinarith
  rw [abs_div, abs_of_pos ht]
  exact ⟨div_pos (abs_pos.mpr hne) ht, (div_le_one ht).mpr hdist⟩

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

def preparedClockRegion (P : ScalarIdentityPiece A) (C : Set (Space (a + 1))) :
    Set (Space (a + 2)) := {x | x ∈ P.region ∧ clockBasePoint P x ∈ C}

def preparedClockDomain (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a,
      IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) :
    ClockChangeDomain P Q.center Q.side := by
  have hreg : GloballySubanalytic (preparedClockRegion P C) :=
    globallySubanalytic_definable_preimage P.region_definable
      (clockInput P) (clockInput_definable P) hC
  refine {
    region := preparedClockRegion P C
    subset := fun _ hx => hx.1
    fiber_open := ?_
    definable := hreg
    center_definable := ?_
    positive_clock := ?_ }
  · intro p
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hbase : Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ C := by
      simpa only [clockBasePoint_append] using hz.2
    have hold := (P.region_fiber_open p).mem_nhds hz.1
    have hcoord := (P.coordinate_analytic p z hz.1).continuousAt.fst
    have hnew := hcoord.preimage_mem_nhds ((hopen p).mem_nhds hbase)
    filter_upwards [hold, hnew] with w hw hb
    exact ⟨hw, by simpa only [clockBasePoint_append, mem_preimage, mem_setOf_eq] using hb⟩
  · have h := globallySubanalyticOn_polynomial_preimage Q.centerDefinable
        (fun i => MvPolynomial.X (Fin.castAdd 2 i))
    simp only [MvPolynomial.eval_X] at h
    exact globallySubanalyticOn_mono h hreg (fun x hx =>
      ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩)
  · intro x hx
    have h := Q.centerSign (clockBasePoint P x) hx.2
    simpa only [clockBasePoint_eq, Fin.snoc_last, Fin.init_snoc] using h

def preparedClockPiece (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a,
      IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) : ScalarIdentityPiece A :=
  clockChangePiece P Q.center Q.sideSign (preparedClockDomain P hC hopen Q)

theorem preparedClockPiece_clock (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a,
      IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f)
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P C) :
    ((preparedClockPiece P hC hopen Q).coordinate x).1 =
      |(P.coordinate x).1 - Q.center (fun i => x (Fin.castAdd 2 i))| := by
  have h := PreparedFamily.signed_distance Q (clockBasePoint P x) hx.2
  simpa only [preparedClockPiece, clockChangePiece, clockChangeCoordinate, signedClock,
    clockBasePoint_eq, Fin.snoc_last, Fin.init_snoc] using h

/-- Every retained datum, including earlier time data, has its exact
prepared representation in the new physical clock. -/
theorem preparedClockPiece_representation (P : ScalarIdentityPiece A)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f)
    (i : Fin N) (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P C) :
    f i (clockBasePoint P x) =
      Q.coefficient i (fun k => x (Fin.castAdd 2 k)) *
        Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1 (Q.exponent i : ℝ) *
        Q.unit i (fun j => Q.argumentCoefficient j (fun k => x (Fin.castAdd 2 k)) *
          Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1
            (Q.argumentExponent j : ℝ)) := by
  rw [preparedClockPiece_clock P hC hopen Q x hx]
  simpa only [clockBasePoint_eq, Fin.snoc_last, Fin.init_snoc] using
    Q.representation i (clockBasePoint P x) hx.2

#print axioms PreparedFamily.clock_multiplier_bounds
#print axioms preparedClockPiece
#print axioms preparedClockPiece_representation

end Hilbert16.ScalarSubdivision
