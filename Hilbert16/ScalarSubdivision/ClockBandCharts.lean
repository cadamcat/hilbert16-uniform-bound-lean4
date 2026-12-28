import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Moving pole-center charts over open clock bands -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

structure ClockBandCenter (a : ℕ) where
  base : Set (Space (a + 1))
  base_definable : GloballySubanalytic base
  fiber_open : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ base}
  center : Space (a + 1) → ℝ
  center_definable : GloballySubanalyticOn base center
  center_analytic : AnalyticOn ℝ center base

def ClockBandCenter.value {a : ℕ} (C : ClockBandCenter a) (p : Space a) (t : ℝ) : ℝ :=
  C.center (Fin.snoc p t)

theorem ClockBandCenter.value_analytic {a : ℕ} (C : ClockBandCenter a) (p : Space a) :
    AnalyticOnNhd ℝ (C.value p) {t : ℝ | Fin.snoc p t ∈ C.base} :=
  analyticOn_open_clock_fiber C.center_analytic p (C.fiber_open p)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def clockInput (P : ScalarIdentityPiece A) : Fin (a + 1) → Space (a + 2) → ℝ :=
  Fin.snoc (fun i x => x (Fin.castAdd 2 i)) (fun x => (P.coordinate x).1)

def clockBasePoint (P : ScalarIdentityPiece A) (x : Space (a + 2)) : Space (a + 1) :=
  fun i => clockInput P i x

theorem clockBasePoint_eq (P : ScalarIdentityPiece A) (x : Space (a + 2)) :
    clockBasePoint P x = Fin.snoc (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 := by
  funext i
  exact Fin.lastCases (by simp [clockBasePoint, clockInput])
    (fun j => by simp [clockBasePoint, clockInput]) i

theorem clockBasePoint_append (P : ScalarIdentityPiece A) (p : Space a) (z : Plane) :
    clockBasePoint P (Fin.append p (planeCoordinates z)) =
      Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 := by
  simp only [clockBasePoint_eq, Fin.append_left]

theorem clockInput_definable (P : ScalarIdentityPiece A) (j : Fin (a + 1)) :
    GloballySubanalyticOn P.region (clockInput P j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [clockInput] using P.coordinate_definable 0
  · simpa only [clockInput, Fin.snoc_castSucc, MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn P.region_definable
        (MvPolynomial.X (Fin.castAdd 2 i))

def clockBandRegion (P : ScalarIdentityPiece A) (C : ClockBandCenter a) (σ : ℝ) :
    Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ clockBasePoint P x ∈ C.base ∧
    0 < σ * ((P.coordinate x).2 - C.center (clockBasePoint P x))}

theorem clockBandRegion_mem_append (P : ScalarIdentityPiece A)
    (C : ClockBandCenter a) (σ : ℝ) (p : Space a) (z : Plane) :
    Fin.append p (planeCoordinates z) ∈ clockBandRegion P C σ ↔
      Fin.append p (planeCoordinates z) ∈ P.region ∧
      Fin.snoc p (P.coordinate (Fin.append p (planeCoordinates z))).1 ∈ C.base ∧
      0 < σ * ((P.coordinate (Fin.append p (planeCoordinates z))).2 -
        C.value p (P.coordinate (Fin.append p (planeCoordinates z))).1) := by
  simp only [clockBandRegion, mem_setOf_eq, clockBasePoint_append, ClockBandCenter.value]

/-- The signed subregion is open in every physical fiber; no openness in
the coefficient parameters is required. Source: 09-subdivision.tex:158–174. -/
def clockBandDomain (P : ScalarIdentityPiece A) (C : ClockBandCenter a) (σ : ℝ) :
    MovingCenterDomain P C.value σ := by
  let B : Set (Space (a + 2)) := {x | x ∈ P.region ∧ clockBasePoint P x ∈ C.base}
  have hB : GloballySubanalytic B := globallySubanalytic_definable_preimage
    P.region_definable (clockInput P) (clockInput_definable P) C.base_definable
  have hc : GloballySubanalyticOn B (fun x => C.center (clockBasePoint P x)) :=
    globallySubanalyticOn_comp_tuple P.region_definable (clockInput P)
      (clockInput_definable P) C.center_definable
  have hstate : GloballySubanalyticOn B (fun x => (P.coordinate x).2) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 1) hB (fun _ hx => hx.1)
  have hdiff := globallySubanalyticOn_signed_sub hstate hc σ
  have hreg : GloballySubanalytic (clockBandRegion P C σ) := by
    have h := globallySubanalytic_tuple_preimage hB
      (fun _ : Fin 1 => fun x => σ * ((P.coordinate x).2 - C.center (clockBasePoint P x)))
      (fun _ => hdiff) (GloballySubanalytic.polynomial
        (MvPolynomial.X (Fin.natAdd (a + 2) (0 : Fin 1))))
    convert h using 1
    ext x
    simp only [clockBandRegion, B, mem_setOf_eq, MvPolynomial.eval_X,
      Fin.append_right, and_assoc]
  refine {
    region := clockBandRegion P C σ
    subset := fun _ hx => hx.1
    fiber_open := ?_
    definable := hreg
    center_analytic := ?_
    center_definable := ?_
    positive_state := ?_ }
  · intro p
    simp_rw [clockBandRegion_mem_append]
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hcoord := (P.coordinate_analytic p z hz.1).continuousAt
    have hold := (P.region_fiber_open p).mem_nhds hz.1
    have hbase := hcoord.fst.preimage_mem_nhds ((C.fiber_open p).mem_nhds hz.2.1)
    have hcenter := C.value_analytic p (P.coordinate (Fin.append p (planeCoordinates z))).1 hz.2.1
    have hcentercomp : ContinuousAt (fun w : Plane =>
        C.value p (P.coordinate (Fin.append p (planeCoordinates w))).1) z :=
      ContinuousAt.comp (f := fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).1)
        hcenter.continuousAt hcoord.fst
    have hdiffcont : ContinuousAt (fun w : Plane => σ *
        ((P.coordinate (Fin.append p (planeCoordinates w))).2 -
          C.value p (P.coordinate (Fin.append p (planeCoordinates w))).1)) z :=
      continuousAt_const.mul (hcoord.snd.sub hcentercomp)
    have hpos := hdiffcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz.2.2)
    filter_upwards [hold, hbase, hpos] with w hw hb hp
    exact ⟨hw, hb, hp⟩
  · intro p z hz
    have hmem := (clockBandRegion_mem_append P C σ p z).mp hz
    exact C.value_analytic p _ hmem.2.1
  · have h := globallySubanalyticOn_mono hc hreg (fun _ hx => ⟨hx.1, hx.2.1⟩)
    simpa only [ClockBandCenter.value, clockBasePoint_eq] using h
  · intro x hx
    simpa only [ClockBandCenter.value, clockBasePoint_eq] using hx.2.2

def clockBandPiece (P : ScalarIdentityPiece A) (C : ClockBandCenter a)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ScalarIdentityPiece A :=
  movingCenterPiece P C.value hσ (clockBandDomain P C σ)

def poleClockBandCenter {a : ℕ} {f : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (F : RegularPolynomialFactorizations f) (j : Fin F.count) (i : Fin (F.degree j))
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ F.base j}) :
    ClockBandCenter a where
  base := F.base j
  base_definable := F.baseDefinable j
  fiber_open := hopen
  center := fun q => (F.pole j i q).re
  center_definable := F.pole_real_definable j i
  center_analytic q hq := (Complex.reCLM.analyticAt _).comp_analyticWithinAt
    (F.pole_analytic j i q hq)

#print axioms clockBandDomain
#print axioms clockBandPiece
#print axioms poleClockBandCenter

end Hilbert16.ScalarSubdivision
