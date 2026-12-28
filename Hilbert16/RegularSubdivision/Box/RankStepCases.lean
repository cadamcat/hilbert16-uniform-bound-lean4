import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Challenge
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxJetResponseAssembly
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.NormalizedFirstOrderTerminalSubdivision
import Hilbert16.RegularSubdivision.Box.PositiveJetWindowStep
import Hilbert16.RegularSubdivision.Box.PreparedBoxJetSelectors
import Hilbert16.RegularSubdivision.Box.ReflectedBoxStates
import Hilbert16.RegularSubdivision.Box.SignedCriticalSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.BoundedStateBinCenters
import Hilbert16.ScalarSubdivision.CenterSignSubdivision
import Hilbert16.ScalarSubdivision.CenteredRationalBins
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.CoefficientClockSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalClockBands
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.FiniteRationalBoxRoom
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.FullSignedRationalCertificates
import Hilbert16.ScalarSubdivision.JetNormConversions
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.NearCenterClockPieces
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NegativeCriticalCharts
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.Pending.PositiveLowerBound
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PreparedBoxScaleRegularity
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedRationalSubdivision
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalDiskTransforms
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RecenteredRationalDisks
import Hilbert16.ScalarSubdivision.RecenteredUniformBoxes
import Hilbert16.ScalarSubdivision.ReflectedBoxScales
import Hilbert16.ScalarSubdivision.ReflectedCriticalBranches
import Hilbert16.ScalarSubdivision.ReflectedRationalData
import Hilbert16.ScalarSubdivision.ReflectedUniformBoxes
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarStateJets
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearClockCells
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StateReflection
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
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

/-- Every rational disk with a uniform box of order at most one subdivides into
terminal boxes after recentering into finite state bins and preparing normalized
coefficients on each bin's clock domain. -/
theorem RationalDiskData.first_order_terminal_subdivision_reg
    {M q : ℕ} {P : ScalarIdentityPiece A} {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (B : UniformBoxForm P) (horder : B.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hR : R.DefinableOn D.base) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ScalarPieceSubdivision P, ∀ l, RegBox (T.piece l) ε := by
  classical
  obtain ⟨r, hr, S, _hcover, hbins⟩ := D.finite_inner_room_subdivision B
  have hchildren (k : Fin S.count) :
      ∃ Gk : ScalarPieceSubdivision (S.piece k),
        ∀ l, RegBox (Gk.piece l) ε := by
    obtain ⟨Rk, Dk, Bk, hbase_k, _hradius_k, horder_k, _hscale_k, _hconst_k,
      hstate_k, hdef_k, hnum_k⟩ := hbins k
    let Pk := S.piece k
    have horder_Bk : Bk.order ≤ 1 := horder_k.symm ▸ horder
    have hNk : ∀ x ∈ Pk.region, Rk.numerator (clockBasePoint Pk x) ≠ 0 := hnum_k hN
    let Uk := scalarClockDomain Pk
    have hUk : Preparation.GloballySubanalytic Uk := scalarClockDomain_definable Pk
    have hactual_k : ∀ x ∈ Pk.region, clockBasePoint Pk x ∈ Uk := by
      intro x hx
      rw [clockBasePoint_eq]
      exact scalarClockDomain_actual Pk hx
    have hUk_sub : Uk ⊆ Dk.base := Dk.clockDomain_subset_base
    let Dk' := Dk.onBase Uk hUk hUk_sub hactual_k
    have hNbase_k : ∀ v ∈ Dk'.base, Rk.numerator v ≠ 0 := by
      rintro v ⟨t, x, hx, hxy⟩
      rw [← clockBasePoint_eq_of_scalarCoordinateTuple hxy]
      exact hNk x hx
    have hR_Uk : R.DefinableOn Uk :=
      ⟨hR.1.mono hUk (hbase_k ▸ hUk_sub), hR.2.mono hUk (hbase_k ▸ hUk_sub)⟩
    have hRk_Uk : Rk.DefinableOn Uk := hdef_k Uk hUk hR_Uk
    have hNk_def : (Dk'.normalizedData hNk).DefinableOn Uk :=
      Dk'.normalizedData_definable hNk hUk hRk_Uk
    have hprep_def : ∀ i, Preparation.GloballySubanalyticOn Uk
        ((Dk'.normalizedData hNk).preparationData i) :=
      (Dk'.normalizedData hNk).preparationData_definable hUk hNk_def
    obtain ⟨Ppart, hQprep⟩ := Packages.simultaneous_preparation a
      ((((M + 1) + (q + 1)) + 1) + 1) Uk
      (Dk'.normalizedData hNk).preparationData hUk hprep_def
    let Qprep : ∀ i, Preparation.PreparedFamily (Ppart.cell i)
        (Dk'.normalizedData hNk).preparationData :=
      fun i => Classical.choice (hQprep i)
    have hactual_k' : ∀ x ∈ Pk.region,
        clockBasePoint Pk x ∈ {z | z ∈ Uk ∧ z (Fin.last a) ≠ 0} := by
      intro x hx
      rw [clockBasePoint_eq]
      exact ⟨scalarClockDomain_actual Pk hx,
        by simpa only [Fin.snoc_last] using ne_of_gt (Pk.positive_clock x hx)⟩
    let Csub := preparedClockSubdivision Pk Ppart Qprep hactual_k'
    have hcells (l : Fin Csub.count) :
        ∃ Fl : ScalarPieceSubdivision (Csub.piece l),
          ∀ i, RegBox (Fl.piece i) ε := by
      obtain ⟨j, hj⟩ := preparedClockSubdivision_piece Ppart Qprep hactual_k' l
      rw [hj]
      have hcell_sub : Ppart.cell j.val ⊆ Dk'.base :=
        fun v hv => ((Ppart.cover v).mpr ⟨j.val, hv⟩).1
      have hRk_cell : Rk.DefinableOn (Ppart.cell j.val) :=
        ⟨hRk_Uk.1.mono (Ppart.definableCell j.val) hcell_sub,
          hRk_Uk.2.mono (Ppart.definableCell j.val) hcell_sub⟩
      let Ej : RealComplexStrongUnits (Qprep j.val).unit :=
        Classical.choice (PreparedFamily.realComplexStrongUnits (Qprep j.val))
      have hr4 : 0 < r / 4 := by positivity
      have hroom4 : r / 4 ≤ r / 2 := by linarith
      exact Dk'.normalized_first_order_terminal_subdivision_reg Bk horder_Bk hNk hNbase_k
        hr4 hroom4 hstate_k (Ppart.definableCell j.val) j.property hcell_sub hRk_cell
        (Qprep j.val) Ej hε
    choose Fl hFl using hcells
    obtain ⟨Gk, hGk⟩ := Csub.exists_compose_reg Fl
    refine ⟨Gk, fun m => ?_⟩
    obtain ⟨l, i, hm⟩ := hGk m
    rw [hm]
    exact hFl l i
  choose Gk hGk using hchildren
  obtain ⟨T, hT⟩ := S.exists_compose_reg Gk
  refine ⟨T, fun m => ?_⟩
  obtain ⟨k, l, hm⟩ := hT m
  rw [hm]
  exact hGk k l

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

/-- A uniform scalar lower bound gives a subdivision into nozero terminal boxes.
Source: 09-subdivision.tex:367–401. -/
theorem zeroResponse_terminal_of_scalarBound_reg (s : ScalarBoxState_reg A)
    (ε : ℝ) (hε : 0 < ε)
    (θ : ℝ) (hθ : 0 < θ) (Q : ScalarIdentityPiece A)
    (hsub : Q.region ⊆ s.piece.region)
    (hcoord : Q.coordinate = s.piece.coordinate)
    (hscalar : Q.scalar = s.piece.scalar)
    (hlb : ∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
      |s.piece.scalar (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x)|) :
    ∃ T : ScalarPieceSubdivision Q, ∀ l, terminalScalarPiece_reg (T.piece l) ε := by
  have hsel : ∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
      ‖iteratedDeriv 0 (s.box.extension (fun j => x (Fin.castAdd 2 j))
        (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ := by
    intro x hx
    rw [boxZeroJet_norm_eq_scalar_abs s.piece s.box (hsub hx)]
    exact hlb x hx
  let BQ := s.boxOfJetLowerBound_reg 0 θ hθ Q hsub hcoord hscalar hsel
  let DQ := s.diskData.restrictTo hsub hcoord hscalar
  have hNQ : ∀ x ∈ Q.region,
      (s.rationalData.restrictTo hsub hcoord hscalar).numerator (clockBasePoint Q x) ≠ 0 :=
    fun x hx => s.rationalData.restrictTo_numerator_ne hsub hcoord hscalar
      (fun y hy => s.numerator_ne_zero_reg hy) hx
  have hRQ : (s.rationalData.restrictTo hsub hcoord hscalar).DefinableOn DQ.base :=
    s.rationalData.restrictTo_definable hsub hcoord hscalar s.rational_definable
  obtain ⟨T, hT⟩ := DQ.first_order_terminal_subdivision_reg BQ (Nat.zero_le 1) hNQ hRQ hε
  exact ⟨T, fun l => Or.inr (Or.inl (hT l))⟩

/-- Least index zero: the field itself reaches its margin, so the piece
subdivides into nozero terminal boxes. Source: 09-subdivision.tex:365–370. -/
theorem rankStep_zeroResponse_reg (s : ScalarBoxState_reg A) (ε : ℝ) (hε : 0 < ε)
    (θ : ℝ) (hθ : 0 < θ) (Q : ScalarIdentityPiece A)
    (hsub : Q.region ⊆ s.piece.region)
    (hcoord : Q.coordinate = s.piece.coordinate)
    (hscalar : Q.scalar = s.piece.scalar)
    (hsel : ∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
      ‖iteratedDeriv 0 (s.box.extension (fun j => x (Fin.castAdd 2 j))
        (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖) :
    ∃ T : ScalarPieceSubdivision Q, ∀ l, terminalScalarPiece_reg (T.piece l) ε :=
  zeroResponse_terminal_of_scalarBound_reg s ε hε θ hθ Q hsub hcoord hscalar
    (zeroResponse_scalarBound_reg s θ Q hsub hsel)

/-- Least index one: the field is small and the first state jet reaches
its margin, so the piece subdivides into simple-root terminal boxes.
Source: 09-subdivision.tex:370–399. -/
theorem rankStep_firstResponse_reg (s : ScalarBoxState_reg A) (ε : ℝ) (hε : 0 < ε)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : ScalarIdentityPiece A,
      Q.region ⊆ s.piece.region → Q.coordinate = s.piece.coordinate →
      Q.scalar = s.piece.scalar →
      (∀ x ∈ Q.region, ∀ j : Fin 1,
        ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
          (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
          δ * physicalBoxScale s.piece s.box x) →
      (∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
        ‖iteratedDeriv 1 (s.box.extension (fun j => x (Fin.castAdd 2 j))
          (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖) →
      ∃ T : ScalarPieceSubdivision Q, ∀ l, terminalScalarPiece_reg (T.piece l) ε := by
  refine ⟨1, zero_lt_one, fun Q hsub hcoord hscalar _hlow hsel => ?_⟩
  let BQ := s.boxOfJetLowerBound_reg 1 θ hθ Q hsub hcoord hscalar hsel
  let DQ := s.diskData.restrictTo hsub hcoord hscalar
  have hNQ : ∀ x ∈ Q.region,
      (s.rationalData.restrictTo hsub hcoord hscalar).numerator (clockBasePoint Q x) ≠ 0 :=
    fun x hx => s.rationalData.restrictTo_numerator_ne hsub hcoord hscalar
      (fun y hy => s.numerator_ne_zero_reg hy) hx
  have hRQ : (s.rationalData.restrictTo hsub hcoord hscalar).DefinableOn DQ.base :=
    s.rationalData.restrictTo_definable hsub hcoord hscalar s.rational_definable
  obtain ⟨T, hT⟩ := DQ.first_order_terminal_subdivision_reg BQ (le_refl 1) hNQ hRQ hε
  exact ⟨T, fun l => Or.inr (Or.inl (hT l))⟩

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

/-- On any regular critical branch of `s`, there exist window width `η > 0`
and lower-jet threshold `κ > 0` such that the positive signed-near subpiece
of any subpiece `Q` satisfying the lower-jet bound subdivides into terminal
pieces or boxes of strictly smaller rank_reg. -/
theorem exists_positive_signedNear_subpiece_step_reg (s : ScalarBoxState_reg A)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (hnle : n + 1 ≤ s.box.order)
    {θ : ℝ} (C : RegularCriticalBranch s.piece s.box n θ)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < s.box.radius) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧
      ∀ (ηChild : ℝ) (_hηChild : ηChild ≤ η)
        (Q : ScalarIdentityPiece A)
        (_hsub : Q.region ⊆ s.piece.region)
        (_hcoord : Q.coordinate = s.piece.coordinate)
        (_hjets : ∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
          ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
              κ * s.box.scale (fun k => x (Fin.castAdd 2 k)) (s.piece.coordinate x).1),
        ∃ Rsub : ScalarPieceSubdivision (signedNearCenterPiece Q C.center ηChild (Or.inl rfl)),
          ∀ k, terminalScalarPiece_reg (Rsub.piece k) ε ∨
            ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg := by
  classical
  let R := s.rationalData
  let D0 := s.diskData
  let earlier : Fin 0 → Space (a + 1) → ℝ := fun i => Fin.elim0 i
  have hearlier : ∀ i : Fin 0, Preparation.GloballySubanalyticOn C.center.base (earlier i) :=
    fun i => Fin.elim0 i
  have hR : R.DefinableOn (scalarClockDomain s.piece) := s.rational_definable_clockDomain_reg
  have hRdef : R.DefinableOn C.center.base :=
    ⟨hR.1.mono C.center.base_definable (fun v hv => C.clock_domain v hv),
      hR.2.mono C.center.base_definable (fun v hv => C.clock_domain v hv)⟩
  have hbase0 : C.center.base ⊆ D0.base :=
    fun v hv => D0.clockDomain_subset_base (C.clock_domain v hv)
  obtain ⟨F⟩ := C.jointSignedPreparation_of_preparation
    Packages.simultaneous_preparation R hRdef earlier hearlier
  let η₀ := s.box.radius / 4
  have hη₀ : 0 < η₀ := div_pos s.box.radius_positive (by norm_num)
  have hηρ : η₀ ≤ s.box.radius / 4 := le_rfl
  let r : Fin (max s.M s.q + 1) :=
    ⟨n + 1, Nat.lt_succ_of_le (hnle.trans (s.order_le.trans (le_max_left s.M s.q)))⟩
  have hcell (cell : OpenClockCell F.partition) :
      ∃ ηc κc : ℝ, 0 < ηc ∧ 0 < κc ∧
        ∀ (Qcell : ScalarIdentityPiece A)
          (_hQsub : Qcell.region ⊆ (positiveCenterCellPiece C F cell).region)
          (_hwindow : ∀ x ∈ Qcell.region, |(C.positiveCenterPiece.coordinate x).2| < ηc)
          (_hjets : ∀ x ∈ Qcell.region, ∀ j : Fin (n + 1), j ≠ 0 →
            ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
              (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                κc * s.box.scale (fun k => x (Fin.castAdd 2 k))
                  (s.piece.coordinate x).1),
          ∃ Rsub : ScalarPieceSubdivision Qcell,
            ∀ k, terminalScalarPiece_reg (Rsub.piece k) ε ∨
              ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg := by
    obtain ⟨_δ, _ηSmall, _hδ, _hηSmall, ηc, κc, hηc, _hηle, _hη₀le, hκc, hQ⟩ :=
      exists_positive_prepared_jetWindow_terminal_or_rank_all_reg F D0
        (fun x hx => s.numerator_ne_zero_reg hx) hroom hbase0 hη₀ hηρ hRdef
        cell r rfl hn hnle hε
    exact ⟨ηc, κc, hηc, hκc, hQ⟩
  choose ηc κc hηc hκc hQcell using hcell
  obtain ⟨η, hη, hη_le⟩ := exists_le_all_positive_fintype_reg ηc hηc
  obtain ⟨κ, hκ, hκ_le⟩ := exists_le_all_positive_fintype_reg κc hκc
  refine ⟨η, κ, hη, hκ, fun ηChild hηChild Q hsub hcoord hjets => ?_⟩
  obtain ⟨Tcell, hTcell⟩ := exists_signedNear_clockCell_subdivision F Q ηChild (Or.inl rfl)
  have hpieces (l : Fin Tcell.count) :
      ∃ Rl : ScalarPieceSubdivision (Tcell.piece l),
        ∀ k, terminalScalarPiece_reg (Rl.piece k) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = Rl.piece k ∧ t.rank_reg < s.rank_reg := by
    obtain ⟨cell, hcell_eq⟩ := hTcell l
    rw [hcell_eq]
    let Qcell := clockCellRestriction (signedNearCenterPiece Q C.center ηChild (Or.inl rfl))
      (F.partition.cell cell.val) (F.partition.definableCell cell.val) cell.property
    apply hQcell cell Qcell
    · intro x hx
      have hxNear : x ∈ (nearCenterClockPiece Q C.center ηChild).region := hx.1.1
      rw [nearCenterClockPiece_mem] at hxNear
      obtain ⟨hxQ, hbaseQ, _hdispQ⟩ := hxNear
      have hposQ := (signedNearCenterPiece_state_bounds Q C.center ηChild (Or.inl rfl) hx.1).1
      rw [signedNearCenterPiece_coordinate, hcoord, clockBasePoint_eq_of_coordinate_eq hcoord] at hposQ
      rw [clockBasePoint_eq_of_coordinate_eq hcoord] at hbaseQ
      have hxPos : x ∈ C.positiveCenterPiece.region := ⟨hsub hxQ, hbaseQ, hposQ⟩
      have hclockCell : clockBasePoint C.positiveCenterPiece x ∈ F.partition.cell cell.val := by
        have h1 : clockBasePoint C.positiveCenterPiece x = clockBasePoint s.piece x := by
          rw [clockBasePoint_eq, C.positiveCenterPiece_coordinate, clockBasePoint_eq]
        have h2 : clockBasePoint (signedNearCenterPiece Q C.center ηChild (Or.inl rfl)) x =
            clockBasePoint s.piece x := by
          rw [signedNearCenterPiece_clockBasePoint, clockBasePoint_eq_of_coordinate_eq hcoord]
        rw [h1, ← h2]
        exact hx.2
      exact ⟨hxPos, hclockCell⟩
    · intro x hx
      have hdisp := (signedNearCenterPiece_state_bounds Q C.center ηChild (Or.inl rfl) hx.1).2
      rw [signedNearCenterPiece_coordinate, one_mul, hcoord,
        clockBasePoint_eq_of_coordinate_eq hcoord, ← C.positiveCenterPiece_coordinate] at hdisp
      exact (hdisp.trans_le hηChild).trans_le (hη_le cell)
    · intro x hx j hj
      have hxQ : x ∈ Q.region := hx.1.1.1.1
      exact (hjets x hxQ j hj).trans_le
        (mul_le_mul_of_nonneg_right (hκ_le cell) (le_of_lt (s.box.scale_positive x (hsub hxQ))))
  choose Rl hRl using hpieces
  obtain ⟨Rsub, hRsub⟩ := Tcell.exists_compose_reg Rl
  refine ⟨Rsub, fun k => ?_⟩
  obtain ⟨l, i, hk⟩ := hRsub k
  rw [hk]
  exact hRl l i

/-- Both signed-near children (`σ = 1` and `σ = -1`) of a regular critical
branch subdivide into terminal pieces or boxes of strictly smaller rank_reg. -/
theorem exists_signedNear_subpiece_step_reg (s : ScalarBoxState_reg A)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (hnle : n + 1 ≤ s.box.order)
    {θ : ℝ} (C : RegularCriticalBranch s.piece s.box n θ)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < s.box.radius) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧
      ∀ (ηChild : ℝ) (_hηChild : ηChild ≤ η)
        (Q : ScalarIdentityPiece A)
        (_hsub : Q.region ⊆ s.piece.region)
        (_hcoord : Q.coordinate = s.piece.coordinate)
        (_hjets : ∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
          ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
              κ * s.box.scale (fun k => x (Fin.castAdd 2 k)) (s.piece.coordinate x).1)
        {σ : ℝ} (hσ : σ = 1 ∨ σ = -1),
        ∃ Rsub : ScalarPieceSubdivision (signedNearCenterPiece Q C.center ηChild hσ),
          ∀ k, terminalScalarPiece_reg (Rsub.piece k) ε ∨
            ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg := by
  obtain ⟨ηPos, κPos, hηPos, hκPos, hPos⟩ :=
    exists_positive_signedNear_subpiece_step_reg s hε hn hnle C hroom
  have hroomRef : ∀ v ∈ (reflectedCriticalBranch C).center.base,
      |(reflectedCriticalBranch C).center.center v| < (reflectedBoxState_reg s).box.radius := by
    intro v hv
    change |-C.center.center v| < s.box.radius
    rw [abs_neg]
    exact hroom v hv
  obtain ⟨ηNeg, κNeg, hηNeg, hκNeg, hNeg⟩ :=
    exists_positive_signedNear_subpiece_step_reg (reflectedBoxState_reg s) hε hn hnle
      (reflectedCriticalBranch C) hroomRef
  refine ⟨min ηPos ηNeg, min κPos κNeg, lt_min hηPos hηNeg, lt_min hκPos hκNeg,
    fun ηChild hηChild Q hsub hcoord hjets σ hσ => ?_⟩
  rcases hσ with rfl | rfl
  · exact hPos ηChild (hηChild.trans (min_le_left _ _)) Q hsub hcoord (fun x hx j hj =>
      (hjets x hx j hj).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_of_lt (s.box.scale_positive x (hsub hx)))))
  · have hcoordRef : (stateReflectionPiece Q).coordinate =
        (reflectedBoxState_reg s).piece.coordinate := by
      funext x
      change stateReflection (Q.coordinate x) = stateReflection (s.piece.coordinate x)
      rw [hcoord]
    have hjetsRef : ∀ x ∈ (stateReflectionPiece Q).region, ∀ j : Fin (n + 1), j ≠ 0 →
        ‖iteratedDeriv j.val ((reflectedBoxState_reg s).box.extension (fun k => x (Fin.castAdd 2 k))
          ((reflectedBoxState_reg s).piece.coordinate x).1)
          (((reflectedBoxState_reg s).piece.coordinate x).2 : ℂ)‖ <
          κNeg * (reflectedBoxState_reg s).box.scale (fun k => x (Fin.castAdd 2 k))
            ((reflectedBoxState_reg s).piece.coordinate x).1 := by
      intro x hx j hj
      change ‖iteratedDeriv j.val
        (fun w => -s.box.extension (fun k => x (Fin.castAdd 2 k)) (s.piece.coordinate x).1 (-w))
        ((-(s.piece.coordinate x).2 : ℝ) : ℂ)‖ <
        κNeg * s.box.scale (fun k => x (Fin.castAdd 2 k)) (s.piece.coordinate x).1
      rw [iteratedDeriv_reflected_norm, Complex.ofReal_neg, neg_neg]
      exact (hjets x hx j hj).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (le_of_lt (s.box.scale_positive x (hsub hx))))
    have hstepRef := hNeg ηChild (hηChild.trans (min_le_right _ _))
      (stateReflectionPiece Q) hsub hcoordRef hjetsRef
    change ∃ Rsub : ScalarPieceSubdivision
      (signedNearCenterPiece (stateReflectionPiece Q)
        (reflectedClockBandCenter C.center) ηChild (Or.inl rfl)),
      ∀ k : Fin Rsub.count, terminalScalarPiece_reg (Rsub.piece k) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < (reflectedBoxState_reg s).rank_reg
      at hstepRef
    rw [reflected_signedNearCenterPiece_of_center_reg Q C.center ηChild,
      reflectedBoxState_rank_reg s] at hstepRef
    exact hstepRef

/-- Higher-jet response for a box state whose physical state already lies in
the half-radius inner room. -/
theorem rankStep_higherResponse_of_inner_reg (s : ScalarBoxState_reg A) (ε : ℝ) (hε : 0 < ε)
    (hinner : ∀ x ∈ s.piece.region, |(s.piece.coordinate x).2| ≤ min s.box.radius s.box.radius / 2)
    (n : ℕ) (hn : 0 < n) (hnle : n + 1 ≤ s.box.order)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : ScalarIdentityPiece A,
      Q.region ⊆ s.piece.region → Q.coordinate = s.piece.coordinate →
      (∀ x ∈ Q.region, ∀ j : Fin (n + 1),
        ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
          (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
          δ * s.box.scale (fun k => x (Fin.castAdd 2 k)) (s.piece.coordinate x).1) →
      (∀ x ∈ Q.region, θ * s.box.scale (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1 ≤
        ‖iteratedDeriv (n + 1) (s.box.extension (fun j => x (Fin.castAdd 2 j))
          (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖) →
      ∃ T : ScalarPieceSubdivision Q, ∀ l, terminalScalarPiece_reg (T.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = T.piece l ∧ t.rank_reg < s.rank_reg := by
  classical
  have hN0 : ∀ x ∈ s.piece.region, s.rationalData.numerator (clockBasePoint s.piece x) ≠ 0 :=
    fun x hx => s.numerator_ne_zero_reg hx
  have hR : s.rationalData.DefinableOn (scalarClockDomain s.piece) :=
    s.rational_definable_clockDomain_reg
  obtain ⟨G⟩ := s.diskData.fullCriticalRootGraphs hN0 s.box hR n (θ / 2)
  have hband (j : OpenGraphClockBand G) :
      ∃ ηj κj : ℝ, 0 < ηj ∧ 0 < κj ∧
        ∀ (ηChild : ℝ) (_hηChild : ηChild ≤ ηj)
          (Q : ScalarIdentityPiece A)
          (_hsub : Q.region ⊆ s.piece.region)
          (_hcoord : Q.coordinate = s.piece.coordinate)
          (_hjets : ∀ x ∈ Q.region, ∀ k : Fin (n + 1), k ≠ 0 →
            ‖iteratedDeriv k.val (s.box.extension (fun m => x (Fin.castAdd 2 m))
              (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                κj * s.box.scale (fun m => x (Fin.castAdd 2 m)) (s.piece.coordinate x).1)
          {σ : ℝ} (hσ : σ = 1 ∨ σ = -1),
          ∃ Rsub : ScalarPieceSubdivision (signedNearCenterPiece Q
              (s.diskData.fullCriticalBranch hN0 s.box hR n (half_pos hθ) G j).center ηChild hσ),
            ∀ k, terminalScalarPiece_reg (Rsub.piece k) ε ∨
              ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg := by
    let Cj := s.diskData.fullCriticalBranch hN0 s.box hR n (half_pos hθ) G j
    have hroom : ∀ v ∈ Cj.center.base, |Cj.center.center v| < s.box.radius :=
      fun v hv => (s.diskData.fullCriticalBranch_common_room hN0 s.box hR n (half_pos hθ) G j hv).trans_le
        (min_le_left s.box.radius s.box.radius)
    exact exists_signedNear_subpiece_step_reg s hε hn hnle Cj hroom
  choose ηj κj hηj hκj hbandStep using hband
  obtain ⟨η, hη, hη_le⟩ := exists_le_all_positive_fintype_reg ηj hηj
  obtain ⟨κ, hκ, hκ_le⟩ := exists_le_all_positive_fintype_reg κj hκj
  obtain ⟨δRoot, hδRoot, hsigned⟩ :=
    s.diskData.full_branch_signed_subdivision_thresholds_reg hN0 s.box hR hinner n hθ G η hη
  refine ⟨min δRoot κ, lt_min hδRoot hκ, fun Q hsub hcoord hlow hsel => ?_⟩
  have hsmallN : ∀ x ∈ Q.region,
      ‖iteratedDeriv n (s.box.extension (fun j => x (Fin.castAdd 2 j))
        (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
        δRoot * s.box.scale (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1 := by
    intro x hx
    exact (hlow x hx ⟨n, Nat.lt_succ_self n⟩).trans_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt (s.box.scale_positive x (hsub hx))))
  obtain ⟨Tsigned, hTsigned⟩ := hsigned Q hsub hcoord hsel hsmallN
  have hchildren (l : Fin Tsigned.count) :
      ∃ Rl : ScalarPieceSubdivision (Tsigned.piece l),
        ∀ k, terminalScalarPiece_reg (Rl.piece k) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = Rl.piece k ∧ t.rank_reg < s.rank_reg := by
    obtain ⟨j, σ, hσ, hj⟩ := hTsigned l
    rw [hj]
    apply hbandStep j η (hη_le j) Q hsub hcoord _ hσ
    intro x hx k _hk
    exact (hlow x hx k).trans_le
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hκ_le j))
        (le_of_lt (s.box.scale_positive x (hsub hx))))
  choose Rl hRl using hchildren
  obtain ⟨T, hT⟩ := Tsigned.exists_compose_reg Rl
  refine ⟨T, fun m => ?_⟩
  obtain ⟨l, k, hm⟩ := hT m
  rw [hm]
  exact hRl l k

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

/-- A higher selected index continues through signed near-center children:
a common window, the band between the window and the root-threshold radius,
the large-scale band, and the outer piece each subdivide into terminal
pieces or boxes of strictly smaller rank_reg.
Source: 09-subdivision.tex:403–419,433–477,514–555. -/
theorem rankStep_higherResponse_reg (s : ScalarBoxState_reg A) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn : 0 < n) (hnle : n + 1 ≤ s.box.order)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : ScalarIdentityPiece A,
      Q.region ⊆ s.piece.region → Q.coordinate = s.piece.coordinate →
      Q.scalar = s.piece.scalar →
      (∀ x ∈ Q.region, ∀ j : Fin (n + 1),
        ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
          (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
          δ * physicalBoxScale s.piece s.box x) →
      (∀ x ∈ Q.region, θ * physicalBoxScale s.piece s.box x ≤
        ‖iteratedDeriv (n + 1) (s.box.extension (fun j => x (Fin.castAdd 2 j))
          (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖) →
      ∃ T : ScalarPieceSubdivision Q, ∀ l, terminalScalarPiece_reg (T.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = T.piece l ∧ t.rank_reg < s.rank_reg := by
  classical
  let μ := s.box.radius
  have hμ : 0 < μ := s.box.radius_positive
  obtain ⟨nbins, c, hc, hcover⟩ := exists_bounded_real_bins (-μ) μ
    (show 0 < μ / 16 by positivity)
  have hcabs (b : Fin nbins) : |c b| ≤ μ := abs_le.mpr (hc b)
  have hr : 0 < μ / 4 := by positivity
  have hδbin : μ / 16 ≤ μ / 4 := by linarith
  have hroom (b : Fin nbins) : |c b| + 2 * (μ / 4) ≤ 2 * s.box.radius := by
    change |c b| + 2 * (μ / 4) ≤ 2 * μ
    linarith [hcabs b]
  let sb (b : Fin nbins) : ScalarBoxState_reg A :=
    s.centeredBin (c b) (μ / 16) hr hδbin (hroom b)
  let θScale := θ / boxJetSumConstant s.box
  have hθScale : 0 < θScale := div_pos hθ (boxJetSumConstant_positive s.box)
  have hbinResp (b : Fin nbins) :
      ∃ δb : ℝ, 0 < δb ∧ ∀ Qb : ScalarIdentityPiece A,
        Qb.region ⊆ (sb b).piece.region → Qb.coordinate = (sb b).piece.coordinate →
        (∀ x ∈ Qb.region, ∀ j : Fin (n + 1),
          ‖iteratedDeriv j.val ((sb b).box.extension (fun k => x (Fin.castAdd 2 k))
            ((sb b).piece.coordinate x).1) (((sb b).piece.coordinate x).2 : ℂ)‖ <
            δb * (sb b).box.scale (fun k => x (Fin.castAdd 2 k)) ((sb b).piece.coordinate x).1) →
        (∀ x ∈ Qb.region, θScale * (sb b).box.scale (fun j => x (Fin.castAdd 2 j))
            ((sb b).piece.coordinate x).1 ≤
          ‖iteratedDeriv (n + 1) ((sb b).box.extension (fun j => x (Fin.castAdd 2 j))
            ((sb b).piece.coordinate x).1) (((sb b).piece.coordinate x).2 : ℂ)‖) →
        ∃ T : ScalarPieceSubdivision Qb, ∀ l, terminalScalarPiece_reg (T.piece l) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = T.piece l ∧ t.rank_reg < s.rank_reg := by
    have hinner : ∀ x ∈ (sb b).piece.region,
        |((sb b).piece.coordinate x).2| ≤ min (sb b).box.radius (sb b).box.radius / 2 := by
      intro x hx
      have hsmall : |((sb b).piece.coordinate x).2| < μ / 16 :=
        centeredStateBinPiece_state_small s.piece (c b) (μ / 16) hx
      change |((sb b).piece.coordinate x).2| ≤ min (μ / 4) (μ / 4) / 2
      rw [min_self]
      linarith
    exact rankStep_higherResponse_of_inner_reg (sb b) ε hε hinner n hn hnle θScale hθScale
  choose δb hδb hbinStep using hbinResp
  obtain ⟨δ, hδ, hδ_le⟩ := exists_le_all_positive δb hδb
  refine ⟨δ, hδ, fun Q hsub hcoord _hscalar hlow hsel => ?_⟩
  have hcoverQ : ∀ x ∈ Q.region, ∃ b, |(Q.coordinate x).2 - c b| < μ / 16 := by
    intro x hx
    rw [hcoord]
    have hu : |(s.piece.coordinate x).2| < μ := (s.box.estimates x (hsub hx)).1
    exact hcover _ ⟨(abs_lt.mp hu).1.le, (abs_lt.mp hu).2.le⟩
  let SQ := centeredStateBins Q c (μ / 16) hcoverQ
  have hchildren (b : Fin SQ.count) :
      ∃ Tb : ScalarPieceSubdivision (SQ.piece b),
        ∀ l, terminalScalarPiece_reg (Tb.piece l) ε ∨
          ∃ t : ScalarBoxState_reg A, t.piece = Tb.piece l ∧ t.rank_reg < s.rank_reg := by
    let Qb := centeredStateBinPiece Q (c b) (μ / 16)
    have hQb_sub : Qb.region ⊆ (sb b).piece.region := by
      rintro x ⟨hxQ, hlo, hhi⟩
      rw [hcoord] at hlo hhi
      exact ⟨hsub hxQ, hlo, hhi⟩
    have hQb_coord : Qb.coordinate = (sb b).piece.coordinate := by
      funext x
      change (centeredStateBinPiece Q (c b) (μ / 16)).coordinate x =
        (centeredStateBinPiece s.piece (c b) (μ / 16)).coordinate x
      rw [centeredStateBinPiece_coordinate, centeredStateBinPiece_coordinate, hcoord]
    have hcoord1 (x : Space (a + 2)) :
        ((sb b).piece.coordinate x).1 = (s.piece.coordinate x).1 := by
      change ((centeredStateBinPiece s.piece (c b) (μ / 16)).coordinate x).1 = _
      rw [centeredStateBinPiece_coordinate]
    have hscaleEq : (sb b).box.scale = s.box.scale := rfl
    apply hbinStep b Qb hQb_sub hQb_coord
    · intro x hx j
      have hxQ : x ∈ Q.region := hx.1
      have hjetEq : iteratedDeriv j.val ((sb b).box.extension (fun k => x (Fin.castAdd 2 k))
          ((sb b).piece.coordinate x).1) (((sb b).piece.coordinate x).2 : ℂ) =
          iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ) := by
        simp only [sb, ScalarBoxState_reg.centeredBin, UniformBoxForm.centeredBin,
          centeredStateBinPiece_coordinate, iteratedDeriv_comp_add_const,
          Complex.ofReal_sub, sub_add_cancel]
      rw [hjetEq, hscaleEq, hcoord1]
      have hscaleComp := (scalarBoxScale_comparison s.piece s.box (hsub hxQ)).1
      exact (hlow x hxQ j).trans_le ((mul_le_mul_of_nonneg_left hscaleComp hδ.le).trans
        (mul_le_mul_of_nonneg_right (hδ_le b) (le_of_lt (s.box.scale_positive x (hsub hxQ)))))
    · intro x hx
      have hxQ : x ∈ Q.region := hx.1
      have hjetEq : iteratedDeriv (n + 1) ((sb b).box.extension (fun j => x (Fin.castAdd 2 j))
          ((sb b).piece.coordinate x).1) (((sb b).piece.coordinate x).2 : ℂ) =
          iteratedDeriv (n + 1) (s.box.extension (fun j => x (Fin.castAdd 2 j))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ) := by
        simp only [sb, ScalarBoxState_reg.centeredBin, UniformBoxForm.centeredBin,
          centeredStateBinPiece_coordinate, iteratedDeriv_comp_add_const,
          Complex.ofReal_sub, sub_add_cancel]
      rw [hjetEq, hscaleEq, hcoord1]
      have hscaleComp := (scalarBoxScale_comparison s.piece s.box (hsub hxQ)).2
      have hle1 : θScale * s.box.scale (fun j => x (Fin.castAdd 2 j))
          (s.piece.coordinate x).1 ≤ θ * physicalBoxScale s.piece s.box x := by
        change (θ / boxJetSumConstant s.box) *
            s.box.scale (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1 ≤
          θ * scalarBoxScale s.piece s.box (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1
        rw [div_mul_eq_mul_div, div_le_iff₀ (boxJetSumConstant_positive s.box)]
        calc
          θ * s.box.scale (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1 ≤
              θ * (boxJetSumConstant s.box *
                scalarBoxScale s.piece s.box (fun j => x (Fin.castAdd 2 j))
                  (s.piece.coordinate x).1) :=
            mul_le_mul_of_nonneg_left hscaleComp hθ.le
          _ = θ * scalarBoxScale s.piece s.box (fun j => x (Fin.castAdd 2 j))
                (s.piece.coordinate x).1 * boxJetSumConstant s.box := by ring
      exact hle1.trans (hsel x hxQ)
  choose Tb hTb using hchildren
  obtain ⟨T, hT⟩ := SQ.exists_compose_reg Tb
  refine ⟨T, fun m => ?_⟩
  obtain ⟨b, l, hm⟩ := hT m
  rw [hm]
  exact hTb b l

/-- The three jet responses assemble to one rank_reg step: every uniform box
subdivides into terminal scalar pieces or uniform boxes of strictly
smaller rank_reg. Source: 09-subdivision.tex:355–363,543–555. -/
theorem rankStep_selectorCover_reg (s : ScalarBoxState_reg A) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ScalarPieceSubdivision s.piece,
      ∀ k, terminalScalarPiece_reg (D.piece k) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = D.piece k ∧ t.rank_reg < s.rank_reg := by
  classical
  refine UniformBoxForm.subdivision_of_jet_responses_reg
    Hilbert16.Blueprint.Packages.simultaneous_preparation s.box
    (fun Q => terminalScalarPiece_reg Q ε ∨
      ∃ t : ScalarBoxState_reg A, t.piece = Q ∧ t.rank_reg < s.rank_reg) ?_
  intro i hi θ hθ
  by_cases h0 : i = 0
  · subst h0
    refine ⟨1, zero_lt_one, fun Q hsub hcoord hscalar hsel _ => ?_⟩
    obtain ⟨T, hT⟩ := rankStep_zeroResponse_reg s ε hε θ hθ Q hsub hcoord hscalar hsel
    exact ⟨T, fun l => Or.inl (hT l)⟩
  by_cases h1 : i = 1
  · subst h1
    obtain ⟨δ, hδ, hresp⟩ := rankStep_firstResponse_reg s ε hε θ hθ
    refine ⟨δ, hδ, fun Q hsub hcoord hscalar hsel hlow => ?_⟩
    obtain ⟨T, hT⟩ := hresp Q hsub hcoord hscalar hlow hsel
    exact ⟨T, fun l => Or.inl (hT l)⟩
  · have hi2 : 2 ≤ i := by omega
    obtain ⟨δ, hδ, hresp⟩ :=
      rankStep_higherResponse_reg s ε hε (i - 1) (by omega) (by omega) θ hθ
    refine ⟨δ, hδ, fun Q hsub hcoord hscalar hsel hlow => ?_⟩
    apply hresp Q hsub hcoord hscalar _ _
    · intro x hx j
      have hlt : j.val < i := by
        have hj := j.isLt
        omega
      exact hlow x hx ⟨j.val, hlt⟩
    · intro x hx
      have heq : (i - 1) + 1 = i := by omega
      rw [heq]
      exact hsel x hx

#print axioms rankStep_selectorCover_reg

end Hilbert16.ScalarSubdivision
