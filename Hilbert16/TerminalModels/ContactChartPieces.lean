import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.ContactBoxForm
import Hilbert16.TerminalModels.ContactBoxRoom
import Hilbert16.TerminalModels.ContactBoxScalar
/-! # One contact chart as a scalar piece

A contact bin is cut by the chart clock. Membership in one pre-chosen chart
ball is a further cut once the ordinary inputs and the profile coefficients
are globally subanalytic on the parameter base. The resulting piece keeps
the contact coordinate. Source: 09-subdivision.tex:130–146,384–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem globallySubanalytic_iInter_fin {n m : ℕ} {S : Fin m → Set (Space n)}
    (hS : ∀ k, GloballySubanalytic (S k)) :
    GloballySubanalytic (⋂ k, S k) := by
  induction m with
  | zero =>
    have hempty : GloballySubanalytic (∅ : Set (Space n)) := by
      convert GloballySubanalytic.polynomial
          (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin n) ℝ) using 1
      ext x
      simp
    convert hempty.compl using 1
    ext x
    simp [Set.iInter_of_empty]
  | succ m ih =>
    have hinit : GloballySubanalytic (⋂ k : Fin m, S k.castSucc) :=
      ih (fun k => hS k.castSucc)
    convert hinit.inter (hS (Fin.last m)) using 1
    ext x
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun k => h k.castSucc, h (Fin.last m)⟩
    · intro h k
      refine Fin.lastCases h.2 (fun j => h.1 j) k

theorem globallySubanalytic_complex_coordinate_ball {n : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) {f : Space n → ℝ} (hf : GloballySubanalyticOn B f)
    (center : ℂ) {room : ℝ} (hroom : 0 < room) :
    GloballySubanalytic {x | x ∈ B ∧ dist (f x : ℂ) center < room} := by
  let poly : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.C (room ^ 2 - center.im ^ 2) -
      (MvPolynomial.X 0 - MvPolynomial.C center.re) ^ 2
  have hpoly : GloballySubanalytic {y : Space 1 | 0 < MvPolynomial.eval y poly} :=
    GloballySubanalytic.polynomial poly
  have hpre := globallySubanalytic_definable_preimage hB (fun _ : Fin 1 => f)
    (fun _ => hf) hpoly
  have heval (t : ℝ) : MvPolynomial.eval (fun _ : Fin 1 => t) poly =
      room ^ 2 - center.im ^ 2 - (t - center.re) ^ 2 := by
    simp only [poly, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hdist (t : ℝ) : dist (t : ℂ) center < room ↔
      0 < room ^ 2 - center.im ^ 2 - (t - center.re) ^ 2 := by
    rw [dist_eq_norm, ← (sq_lt_sq₀ (norm_nonneg _) hroom.le)]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  convert hpre using 1
  ext x
  simp only [mem_setOf_eq, heval]
  exact and_congr_right (fun _ => hdist (f x))

theorem globallySubanalytic_complex_ball {n m : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (f : Fin m → Space n → ℝ)
    (hf : ∀ k, GloballySubanalyticOn B (f k)) (center : ComplexSpace m)
    {room : ℝ} (hroom : 0 < room) :
    GloballySubanalytic
      {x | x ∈ B ∧ dist (fun k => (f k x : ℂ)) center < room} := by
  cases m with
  | zero =>
    convert hB using 1
    ext x
    simp only [mem_setOf_eq]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      rw [dist_pi_lt_iff hroom]
      intro k
      exact Fin.elim0 k
  | succ m =>
    let S : Fin (m + 1) → Set (Space n) :=
      fun k => {x | x ∈ B ∧ dist (f k x : ℂ) (center k) < room}
    have hS : ∀ k, GloballySubanalytic (S k) :=
      fun k => globallySubanalytic_complex_coordinate_ball hB (hf k) (center k) hroom
    convert globallySubanalytic_iInter_fin hS using 1
    ext x
    simp only [mem_setOf_eq, mem_iInter, S]
    constructor
    · rintro ⟨hx, hdist⟩
      rw [dist_pi_lt_iff hroom] at hdist
      intro k
      exact ⟨hx, hdist k⟩
    · intro h
      refine ⟨(h 0).1, ?_⟩
      rw [dist_pi_lt_iff hroom]
      intro k
      exact (h k).2

theorem contactBinImage_coordinate_definable {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (k : Fin (N.factor.ordinaryCount + N.profiles.count + 1 + 1)) :
    GloballySubanalyticOn (contactBinRegion P B c ρ)
      (fun x => contactBinImage N c hc ρ x k) := by
  let U := contactBinRegion P B c ρ
  let Q := contactClockPiece P hc ρ
  have hU : GloballySubanalytic U := by
    have hreg := Q.region_definable
    rw [contactClockPiece_region_eq hc ρ] at hreg
    simpa [U] using hreg
  have hbase : ∀ x ∈ Q.region, (fun i => x (Fin.castAdd 2 i)) ∈ B := by
    intro x hx
    rw [contactClockPiece_region_eq hc ρ] at hx
    exact hx.2.1
  have hord (j : Fin N.factor.ordinaryCount) :
      GloballySubanalyticOn U (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) j) := by
    have h := scalarParameterFunction_definable Q (hordinary j) hbase
    rw [contactClockPiece_region_eq hc ρ] at h
    simpa [U] using h
  have hcoef (j : Fin N.profiles.count) :
      GloballySubanalyticOn U
        (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))) := by
    have h := scalarParameterFunction_definable Q (hcoeff j) hbase
    rw [contactClockPiece_region_eq hc ρ] at h
    simpa [U] using h
  have hstate : GloballySubanalyticOn U (fun x => (P.coordinate x).2) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 1) hU (fun x hx => hx.1)
  have hclock : GloballySubanalyticOn U (fun x => (Q.coordinate x).1) := by
    have h := Q.coordinate_definable 0
    rw [contactClockPiece_region_eq hc ρ] at h
    simpa [U] using h
  have hcU : GloballySubanalyticOn U (fun x => c (fun i => x (Fin.castAdd 2 i))) :=
    (contactClockDomain P hc ρ).center_definable
  have hcnonneg : ∀ x ∈ U, 0 ≤ c (fun i => x (Fin.castAdd 2 i)) :=
    fun x hx => (hcpos _ hx.2.1).le
  refine Fin.lastCases ?_ ?_ k
  · have hdiv := globallySubanalyticOn_div hclock hcU
    apply globallySubanalyticOn_eqOn hdiv
    intro x hx
    have himg := congr_fun (contactBinImage_eq_baseline N hc hcpos ρ x hx) (Fin.last _)
    simpa [U, Fin.snoc_last] using himg.symm
  · intro j
    suffices GloballySubanalyticOn U (fun x =>
        boxContactBase N.profiles (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
          (fun q => N.profiles.coefficient q (fun i => x (Fin.castAdd 2 i)))
          (P.coordinate x).2 j *
        c (fun i => x (Fin.castAdd 2 i)) ^
          (boxContactWeight (o := N.factor.ordinaryCount) N.profiles j)) by
      apply globallySubanalyticOn_eqOn this
      intro x hx
      have himg := congr_fun (contactBinImage_eq_baseline N hc hcpos ρ x hx) j.castSucc
      simpa [Fin.snoc_castSucc] using himg.symm
    refine Fin.addCases ?_ ?_ j
    · intro j'
      refine Fin.addCases ?_ ?_ j'
      · intro i
        simp only [boxContactBase, boxContactWeight, Fin.addCases_left, Real.rpow_zero, mul_one]
        exact hord i
      · intro q
        simp only [boxContactBase, boxContactWeight, Fin.addCases_left, Fin.addCases_right]
        have hpow := globallySubanalyticOn_rpow_rat hcU hcnonneg (N.profiles.clockPower q)
        have hpow' : GloballySubanalyticOn U (fun x =>
            c (fun i => x (Fin.castAdd 2 i)) ^ (N.profiles.clockPower q : ℝ)) := by
          simpa [Real.rpow_eq_pow] using hpow
        exact globallySubanalyticOn_mul (hcoef q) hpow'
    · intro _
      simp only [boxContactBase, boxContactWeight, Fin.addCases_right, Real.rpow_zero, mul_one]
      exact hstate

/-- Points of a contact bin whose rescaled argument lies in one chart ball. -/
def contactChartRegion {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {B : Set (Space a)} {c : Space a → ℝ} (hc : GloballySubanalyticOn B c) (ρ : ℝ)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (room : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ contactBinRegion P B c ρ ∧
    complexify (contactBinImage N c hc ρ x) ∈ ball (Fin.snoc chartCenter (0 : ℂ)) room}

theorem contactChartRegion_definable {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room) :
    GloballySubanalytic (contactChartRegion N hc ρ chartCenter room) := by
  let U := contactBinRegion P B c ρ
  have hU : GloballySubanalytic U := by
    have hreg := (contactClockPiece P hc ρ).region_definable
    rw [contactClockPiece_region_eq hc ρ] at hreg
    simpa [U] using hreg
  let n := N.factor.ordinaryCount + N.profiles.count + 1 + 1
  let f : Fin n → Space (a + 2) → ℝ := fun k x => contactBinImage N c hc ρ x k
  have hf : ∀ k, GloballySubanalyticOn U (f k) :=
    fun k => contactBinImage_coordinate_definable N hc hcpos ρ hordinary hcoeff k
  convert globallySubanalytic_complex_ball hU f hf (Fin.snoc chartCenter (0 : ℂ)) hroom using 1
  ext x
  simp only [contactChartRegion, U, f, mem_setOf_eq, mem_ball]
  unfold complexify
  rfl

theorem contactBinImage_fiber_continuous {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ) (p : Space a) :
    ContinuousOn (fun z : Plane =>
      contactBinImage N c hc ρ (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ contactBinRegion P B c ρ} := by
  intro z hz
  by_cases hp : p ∈ B
  · apply continuousWithinAt_pi.mpr
    intro k
    let S := {w : Plane | Fin.append p (planeCoordinates w) ∈ contactBinRegion P B c ρ}
    have hzS : z ∈ S := hz
    have hxreg : Fin.append p (planeCoordinates z) ∈ P.region := hz.1
    have hstate : ContinuousWithinAt
        (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2) S z :=
      ((P.coordinate_analytic p z hxreg).continuousAt.snd).continuousWithinAt
    have hθ : ContinuousWithinAt (fun w : Plane =>
        ((contactClockPiece P hc ρ).coordinate (Fin.append p (planeCoordinates w))).1) S z := by
      have hmem : Fin.append p (planeCoordinates z) ∈ (contactClockPiece P hc ρ).region := by
        rw [contactClockPiece_region_eq hc ρ]
        exact hz
      exact (((contactClockPiece P hc ρ).coordinate_analytic p z hmem).continuousAt.fst).continuousWithinAt
    refine Fin.lastCases ?_ ?_ k
    · have hdiv : ContinuousWithinAt (fun w : Plane =>
          ((contactClockPiece P hc ρ).coordinate (Fin.append p (planeCoordinates w))).1 /
            c (fun i => p i)) S z :=
        hθ.div_const (c (fun i => p i))
      apply hdiv.congr
      · intro w hw
        have himg := congr_fun (contactBinImage_eq_baseline N hc hcpos ρ _ hw) (Fin.last _)
        simpa [Fin.append_left, Fin.snoc_last] using himg
      · have himg := congr_fun (contactBinImage_eq_baseline N hc hcpos ρ _ hz) (Fin.last _)
        simpa [Fin.append_left, Fin.snoc_last] using himg
    · intro j
      have hslot : ContinuousWithinAt (fun w : Plane =>
          boxContactBase N.profiles (N.factor.ordinary (fun i => p i))
            (fun q => N.profiles.coefficient q (fun i => p i))
            (P.coordinate (Fin.append p (planeCoordinates w))).2 j *
            c (fun i => p i) ^
              (boxContactWeight (o := N.factor.ordinaryCount) N.profiles j)) S z := by
        refine Fin.addCases ?_ ?_ j
        · intro j'
          refine Fin.addCases ?_ ?_ j'
          · intro _
            simp only [boxContactBase, boxContactWeight, Fin.addCases_left, Real.rpow_zero, mul_one]
            exact continuousWithinAt_const
          · intro _
            simp only [boxContactBase, boxContactWeight, Fin.addCases_left, Fin.addCases_right]
            exact continuousWithinAt_const
        · intro _
          simp only [boxContactBase, boxContactWeight, Fin.addCases_right, Real.rpow_zero, mul_one]
          exact hstate
      apply hslot.congr
      · intro w hw
        have himg := congr_fun (contactBinImage_eq_baseline N hc hcpos ρ _ hw) j.castSucc
        simpa [Fin.append_left, Fin.snoc_castSucc] using himg
      · have himg := congr_fun (contactBinImage_eq_baseline N hc hcpos ρ _ hz) j.castSucc
        simpa [Fin.append_left, Fin.snoc_castSucc] using himg
  · simp only [contactBinRegion, mem_setOf_eq, Fin.append_left] at hz
    exact absurd hz.2.1 hp

theorem contactChartRegion_fiber_open {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    (room : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      contactChartRegion N hc ρ chartCenter room} := by
  by_cases hp : p ∈ B
  · let S := {z : Plane | Fin.append p (planeCoordinates z) ∈ contactBinRegion P B c ρ}
    have hS : IsOpen S := by
      simpa [S, contactClockPiece_region_eq hc ρ] using
        (contactClockPiece P hc ρ).region_fiber_open p
    have hmap : ContinuousOn (fun z : Plane =>
        complexify (contactBinImage N c hc ρ (Fin.append p (planeCoordinates z)))) S := by
      intro z hz
      have himg := contactBinImage_fiber_continuous N hc hcpos ρ p z hz
      unfold complexify
      apply continuousWithinAt_pi.mpr
      intro i
      exact (Complex.ofRealCLM.continuous.continuousAt).comp_continuousWithinAt
        ((continuousWithinAt_pi.mp himg) i)
    have hopen := hmap.isOpen_inter_preimage hS
      (isOpen_ball : IsOpen (ball (Fin.snoc chartCenter (0 : ℂ)) room))
    convert hopen using 1
    ext z
    simp only [contactChartRegion, S, mem_setOf_eq, mem_inter_iff, mem_preimage]
  · convert (isOpen_empty : IsOpen (∅ : Set Plane)) using 1
    ext z
    simp only [contactChartRegion, contactBinRegion, mem_setOf_eq, Fin.append_left,
      mem_empty_iff_false]
    constructor
    · intro h
      exact absurd h.1.2.1 hp
    · intro h
      exact h.elim

/-- The contact chart, with the contact coordinate, on its chart ball. -/
def contactChartPiece {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {B : Set (Space a)} {c : Space a → ℝ} (hc : GloballySubanalyticOn B c)
    (hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (hroom : 0 < room) : ScalarIdentityPiece A :=
  restrictScalarPiece (contactClockPiece P hc ρ)
    (contactChartRegion N hc ρ chartCenter room)
    (fun x hx => by
      rw [contactClockPiece_region_eq hc ρ]
      exact hx.1)
    (contactChartRegion_fiber_open N hc hcpos ρ chartCenter room)
    (contactChartRegion_definable N hc hcpos ρ hordinary hcoeff chartCenter hroom)

theorem contactChartPiece_region {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (_hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (_hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (_hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (_hroom : 0 < room) :
    (contactChartPiece N hc _hcpos ρ _hordinary _hcoeff chartCenter _hroom).region =
      contactChartRegion N hc ρ chartCenter room := rfl

theorem contactChartPiece_in_chart {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) {B : Set (Space a)} {c : Space a → ℝ}
    (hc : GloballySubanalyticOn B c) (_hcpos : ∀ p ∈ B, 0 < c p) (ρ : ℝ)
    (_hordinary : ∀ k, GloballySubanalyticOn B (fun p => N.factor.ordinary p k))
    (_hcoeff : ∀ j, GloballySubanalyticOn B (fun p => N.profiles.coefficient j p))
    (chartCenter : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1))
    {room : ℝ} (_hroom : 0 < room) :
    ∀ x ∈ contactChartRegion N hc ρ chartCenter room,
      complexify (contactBinImage N c hc ρ x) ∈ ball (Fin.snoc chartCenter (0 : ℂ)) room :=
  fun _ hx => hx.2

#print axioms globallySubanalytic_iInter_fin
#print axioms globallySubanalytic_complex_coordinate_ball
#print axioms globallySubanalytic_complex_ball
#print axioms contactBinImage_coordinate_definable
#print axioms contactChartRegion_definable
#print axioms contactBinImage_fiber_continuous
#print axioms contactChartRegion_fiber_open
#print axioms contactChartPiece_region
#print axioms contactChartPiece_in_chart

end Hilbert16.TerminalModels
