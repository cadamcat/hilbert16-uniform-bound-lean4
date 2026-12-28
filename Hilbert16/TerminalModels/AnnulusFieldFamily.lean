import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.StateIndependentFactor
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusSmallError
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.Pending.BaseValueDefinable
/-! # Annuli from one raw analytic factor

Fix a bounded analytic field `E` of ordinary arguments and generators, and a
compact set of ordinary arguments on which `E` does not vanish at zero
generators. Normalizing `E` by its value at zero generators gives one
bounded field on a neighborhood of that compact set, and finitely many
centers cover it with uniform room. Hence one frame accepts every piece on
which the scalar is an amplitude times a monomial times `E` at generators
below a fixed multiple of the later tolerance: such a piece splits by the
center balls into annuli at that tolerance.
Source: 09-subdivision.tex:233–261.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Generator profiles with given coefficients and exponents. -/
def genProfiles {r : ℕ} (coef : Fin r → Space a → ℝ) (cp sp : Fin r → ℚ)
    (hnc : ∀ j, cp j ≠ 0 ∨ sp j ≠ 0) : ScalarProfiles a where
  count := r
  coefficient := coef
  clockPower := cp
  statePower := sp
  nonconstant := hnc

theorem continuous_append_zero (n r : ℕ) :
    Continuous (fun β : ComplexSpace n => (Fin.append β (0 : ComplexSpace r) : ComplexSpace (n + r))) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left i => simpa [Fin.append_left] using continuous_apply i
  | right i => simpa [Fin.append_right] using continuous_const

theorem complexify_append_AnnulusFieldFamily {n r : ℕ} (u : Space n) (v : Space r) :
    complexify (Fin.append u v) = Fin.append (complexify u) (complexify v) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [complexify, Fin.append_left]
  | right i => simp [complexify, Fin.append_right]

theorem dist_append_lt {n r : ℕ} {u u' : ComplexSpace n} {v v' : ComplexSpace r} {ρ : ℝ}
    (hρ : 0 < ρ) (hu : dist u u' < ρ) (hv : dist v v' < ρ) :
    dist (Fin.append u v : ComplexSpace (n + r)) (Fin.append u' v') < ρ := by
  rw [dist_pi_lt_iff hρ] at hu hv ⊢
  intro i
  induction i using Fin.addCases with
  | left i => simpa [Fin.append_left] using hu i
  | right i => simpa [Fin.append_right] using hv i

theorem profileBase_complexify_append {n r : ℕ} (u : Space n) (v : Space r) :
    profileBase n r (complexify (Fin.append u v)) = complexify (Fin.append u (0 : Space r)) := by
  rw [complexify_append_AnnulusFieldFamily, complexify_append_AnnulusFieldFamily, profileBase_append, complexify_zero_vec]

/-- Normalization of a raw field on a compact set of ordinary arguments, and
a finite center cover with uniform room. -/
theorem exists_normalized_center_cover {n r : ℕ} (E : BoundedAnalyticField (n + r))
    {S : Set (ComplexSpace n)} (hS : IsCompact S)
    (hSD : ∀ β ∈ S, Fin.append β (0 : ComplexSpace r) ∈ profileNormalizationDomain E) :
    ∃ G : BoundedAnalyticField (n + r), G.value = normalizedProfileValue E ∧
      G.domain ⊆ profileNormalizationDomain E ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ (m : ℕ) (c : Fin m → ComplexSpace n),
        S ⊆ (⋃ i, ball (c i) ρ) ∧
        ∀ i, ball (Fin.append (c i) (0 : ComplexSpace r)) (4 * ρ) ⊆ G.domain := by
  classical
  let ι : ComplexSpace n → ComplexSpace (n + r) := fun β => Fin.append β 0
  have hS' : IsCompact (ι '' S) := hS.image (continuous_append_zero n r)
  have hS'D : ι '' S ⊆ profileNormalizationDomain E := by
    rintro _ ⟨β, hβ, rfl⟩; exact hSD β hβ
  obtain ⟨G, hS'G, hGD, hGv⟩ := exists_normalizedProfileField E hS' hS'D
  obtain ⟨δ, hδ, hthick⟩ := hS'.exists_cthickening_subset_open G.domain_open hS'G
  have hρ : 0 < δ / 4 := by positivity
  obtain ⟨t, ht, hcov⟩ := hS.elim_nhds_subcover (fun β => ball β (δ / 4))
    (fun β _ => ball_mem_nhds β hρ)
  let c : Fin t.card → ComplexSpace n := fun i => (t.equivFin.symm i).1
  refine ⟨G, hGv, hGD, δ / 4, hρ, t.card, c, ?_, fun i => ?_⟩
  · intro β hβ
    obtain ⟨γ, hγ, hβγ⟩ := mem_iUnion₂.mp (hcov hβ)
    refine mem_iUnion.mpr ⟨t.equivFin ⟨γ, hγ⟩, ?_⟩
    simpa [c] using hβγ
  · have hci : ι (c i) ∈ ι '' S := ⟨c i, ht _ (t.equivFin.symm i).2, rfl⟩
    refine subset_trans ?_ hthick
    rw [show 4 * (δ / 4) = δ by ring]
    exact (ball_subset_thickening hci δ).trans (thickening_subset_cthickening δ _)

/-- The frame of one raw field family. -/
def familyFrame (n r : ℕ) (cp sp : Fin r → ℚ) (lam : ℚ) (m : ℤ) {B ρ : ℝ} (hB : 0 < B)
    (hρ : 0 < ρ) : TerminalAnalyticFrame where
  clockPowers := {lam}
  statePowers := {m}
  profilePowers := Finset.univ.image fun j => (cp j, sp j)
  profileCountBound := r
  argumentCountBound := n + r + 1
  analyticBound := B
  analyticBound_positive := hB
  room := ρ
  room_positive := hρ
  regularMargin := 1
  regularMargin_positive := one_pos
  rateMargin := 1
  rateMargin_positive := one_pos

/-- The part of a piece whose ordinary arguments lie in one center ball. -/
def centerRegion (Q : ScalarIdentityPiece A) {n : ℕ} (o : Space a → Space n)
    (c : ComplexSpace n) (ρ : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ Q.region ∧ ∀ k, (o (fun i => x (Fin.castAdd 2 i)) k - (c k).re) ^ 2 + (c k).im ^ 2 < ρ ^ 2}

theorem complexify_mem_ball_iff {n : ℕ} (u : Space n) (c : ComplexSpace n) {ρ : ℝ}
    (hρ : 0 < ρ) :
    complexify u ∈ ball c ρ ↔ ∀ k, (u k - (c k).re) ^ 2 + (c k).im ^ 2 < ρ ^ 2 := by
  rw [mem_ball, dist_pi_lt_iff hρ]
  refine forall_congr' fun k => ?_
  rw [Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hρ.le, Complex.sq_norm, Complex.normSq_apply]
  simp only [complexify, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  constructor <;> intro h <;> nlinarith

theorem centerRegion_definable (Q : ScalarIdentityPiece A) {n : ℕ} (o : Space a → Space n)
    (ho : ∀ k, GloballySubanalyticOn univ (fun p => o p k)) (c : ComplexSpace n) (ρ : ℝ) :
    GloballySubanalytic (centerRegion Q o c ρ) := by
  have hk : ∀ k, GloballySubanalyticOn Q.region
      (fun x => (o (fun i => x (Fin.castAdd 2 i)) k - (c k).re) ^ 2 + (c k).im ^ 2) := by
    intro k
    have h1 := scalarParameterFunction_definable Q (ho k) (fun _ _ => mem_univ _)
    have h := globallySubanalyticOn_polynomial_operation Q.region_definable
      ![fun x => o (fun i => x (Fin.castAdd 2 i)) k] (fun j => by fin_cases j; exact h1)
      ((MvPolynomial.X 0 - MvPolynomial.C (c k).re) ^ 2 + MvPolynomial.C ((c k).im ^ 2))
    simpa using h
  have hS : ∀ k, GloballySubanalytic {x | x ∈ Q.region ∧
      (o (fun i => x (Fin.castAdd 2 i)) k - (c k).re) ^ 2 + (c k).im ^ 2 < (fun _ => ρ ^ 2) x} :=
    fun k => globallySubanalytic_lt (hk k) (GloballySubanalyticOn.const Q.region_definable _)
  have h := Q.region_definable.inter (globallySubanalytic_forall_fin _ hS)
  convert h using 1
  ext x
  simp only [centerRegion, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => ⟨hx, hj j⟩⟩
  · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => (hj j).2⟩

theorem centerRegion_fiber_open (Q : ScalarIdentityPiece A) {n : ℕ} (o : Space a → Space n)
    (c : ComplexSpace n) (ρ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ centerRegion Q o c ρ} := by
  have hp : ∀ z : Plane, (fun i => (Fin.append p (planeCoordinates z) : Space (a + 2))
      (Fin.castAdd 2 i)) = p := fun z => by funext i; simp [Fin.append_left]
  by_cases h : ∀ k, (o p k - (c k).re) ^ 2 + (c k).im ^ 2 < ρ ^ 2
  · convert Q.region_fiber_open p using 1
    ext z
    simp only [centerRegion, mem_ofPred_eq, hp, and_iff_left h]
  · convert isOpen_empty (X := Plane) using 1
    ext z
    simp only [centerRegion, mem_ofPred_eq, hp, mem_empty_iff_false, iff_false, not_and]
    exact fun _ => h

/-- One raw analytic factor family: one frame accepts every piece on which the
scalar is an amplitude times a monomial times the raw field at small
generators. Source: 09-subdivision.tex:233–261. -/
theorem annulus_family_framed {n r : ℕ} (E : BoundedAnalyticField (n + r))
    {S : Set (ComplexSpace n)} (hS : IsCompact S)
    (hSD : ∀ β ∈ S, Fin.append β (0 : ComplexSpace r) ∈ profileNormalizationDomain E)
    (cp sp : Fin r → ℚ) (hnc : ∀ j, cp j ≠ 0 ∨ sp j ≠ 0) (lam : ℚ) (m : ℤ)
    (hrate : m = 1 → lam ≠ 0) :
    ∃ (F : TerminalAnalyticFrame) (θ : ℝ), 0 < θ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (Q : ScalarIdentityPiece A) (o : Space a → Space n) (coef : Fin r → Space a → ℝ)
        (amp : Space a → ℝ), (∀ k, GloballySubanalyticOn univ (fun p => o p k)) →
        GloballySubanalyticOn univ amp → Q.HasLiteralChartAtlas →
        (∀ x ∈ Q.region,
          complexify (o (fun i => x (Fin.castAdd 2 i))) ∈ S ∧ 0 < (Q.coordinate x).2 ∧
          amp (fun i => x (Fin.castAdd 2 i)) ≠ 0 ∧
          ‖(genProfiles coef cp sp hnc).value (fun i => x (Fin.castAdd 2 i))
            (Q.coordinate x).1 (Q.coordinate x).2‖ < θ * η ∧
          Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) =
            amp (fun i => x (Fin.castAdd 2 i)) * Real.rpow (Q.coordinate x).1 (lam : ℝ) *
              (Q.coordinate x).2 ^ m *
              E.realValue (Fin.append (o (fun i => x (Fin.castAdd 2 i)))
                ((genProfiles coef cp sp hnc).value (fun i => x (Fin.castAdd 2 i))
                  (Q.coordinate x).1 (Q.coordinate x).2))) →
        HasFramedSubdivision Q F η := by
  obtain ⟨G, hGv, hGD, ρ, hρ, M, c, hcov, hroom⟩ := exists_normalized_center_cover E hS hSD
  set Ssum := ∑ j, |(sp j : ℝ)| with hSsum
  have hSs : 0 ≤ Ssum := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hB := G.bound_positive
  set θ := min (1 / 2) (min (ρ / 2) (ρ / (8 * G.bound * (1 + Ssum)))) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨familyFrame n r cp sp lam m hB hρ, θ, hθ0,
    fun η hη hη1 Q o coef amp ho hampd hatlas hx => ?_⟩
  have hθη : θ * η ≤ θ := by nlinarith
  refine hasFramedSubdivision_of_cover (fun i => centerRegion Q o (c i) ρ) (fun i x hx => hx.1)
    (fun i p => centerRegion_fiber_open Q o (c i) ρ p)
    (fun i => centerRegion_definable Q o ho (c i) ρ) ?_ (fun i => ?_)
  · intro x hxQ
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hx x hxQ).1)
    exact mem_iUnion.mpr ⟨i, hxQ, (complexify_mem_ball_iff _ _ hρ).mp hi⟩
  have hroom2 : ball (Fin.append (c i) (0 : ComplexSpace r)) (2 * ρ) ⊆ G.domain :=
    (ball_subset_ball (by linarith)).trans (hroom i)
  set Qi := restrictScalarPiece Q (centerRegion Q o (c i) ρ) (fun x hx => hx.1)
    (centerRegion_fiber_open Q o (c i) ρ) (centerRegion_definable Q o ho (c i) ρ)
  set X : Space (a + 2) → Space r := fun x => (genProfiles coef cp sp hnc).value
    (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 (Q.coordinate x).2 with hXdef
  -- arguments near the center
  have hargs : ∀ x ∈ Qi.region, dist (complexify (Fin.append (o (fun i => x (Fin.castAdd 2 i)))
      (X x))) (Fin.append (c i) (0 : ComplexSpace r)) < ρ := by
    intro x hxi
    have hXn : ‖X x‖ < θ * η := (hx x hxi.1).2.2.2.1
    rw [complexify_append_AnnulusFieldFamily]
    refine dist_append_lt hρ ((complexify_mem_ball_iff _ _ hρ).mpr hxi.2) ?_
    rw [dist_zero_right, norm_complexify_AnnulusSmallError]
    have : θ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hEreal : ∀ x ∈ Qi.region,
      E.realValue (Fin.append (o (fun i => x (Fin.castAdd 2 i))) (X x)) =
        E.realValue (Fin.append (o (fun i => x (Fin.castAdd 2 i))) 0) *
          G.realValue (Fin.append (o (fun i => x (Fin.castAdd 2 i))) (X x)) := by
    intro x hxi
    set y := complexify (Fin.append (o (fun i => x (Fin.castAdd 2 i))) (X x))
    have hyG : y ∈ G.domain := hroom i (mem_ball.mpr ((hargs x hxi).trans (by linarith)))
    have hyN := hGD hyG
    have hfac := normalizedProfileValue_factorization E y hyN.2.2
    rw [profileBase_complexify_append] at hfac
    have hbase : profileBase n r y ∈ E.domain := hyN.2.1
    rw [profileBase_complexify_append] at hbase
    have him : (E.value (complexify (Fin.append (o (fun i => x (Fin.castAdd 2 i)))
        (0 : Space r)))).im = 0 := E.real_values _ hbase
    show (E.value y).re = (E.value (complexify _)).re * (G.value y).re
    rw [hfac, hGv, Complex.mul_re, him, zero_mul, sub_zero]
  have hamp : ∀ x ∈ Qi.region,
      E.realValue (Fin.append (o (fun i => x (Fin.castAdd 2 i))) (0 : Space r)) ≠ 0 := by
    intro x hxi
    have hN := hSD _ (hx x hxi.1).1
    have hc : complexify (Fin.append (o (fun i => x (Fin.castAdd 2 i))) (0 : Space r)) =
        Fin.append (complexify (o (fun i => x (Fin.castAdd 2 i)))) (0 : ComplexSpace r) := by
      rw [complexify_append_AnnulusFieldFamily, complexify_zero_vec]
    have hne := hN.2.2
    rw [profileBase_append] at hne
    have him := E.real_values _ (hc ▸ hN.1)
    intro hre
    apply hne
    rw [← hc]
    exact Complex.ext hre him
  let Mi : AnnulusForm Qi η := {
    profiles := genProfiles coef cp sp hnc
    factor := stateIndependentFactor G o (Fin.append (c i) 0) ρ hρ hroom2
    amplitude := fun p => amp p * E.realValue (Fin.append (o p) (0 : Space r))
    clockPower := lam
    statePower := m
    amplitude_nonzero := fun x hxi => mul_ne_zero (hx x hxi.1).2.2.1 (hamp x hxi)
    positive_state := fun x hxi => (hx x hxi.1).2.1
    normalized := fun p => stateIndependentFactor_normalized E G hGv o _ ρ hρ hroom2 p
    profile_only := fun p X z => stateIndependentFactor_profile_only G o _ ρ hρ hroom2 p X z
    bounds := by
      intro x hxi
      have hXn : ‖X x‖ < θ * η := (hx x hxi.1).2.2.2.1
      have hXρ : ‖X x‖ < ρ / 2 := by
        have : θ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hroomx : complexify (Fin.append (Fin.append (o (fun i => x (Fin.castAdd 2 i))) (X x))
          (fun _ : Fin 1 => (0 : ℝ))) ∈
          ball (Fin.append (Fin.append (c i) (0 : ComplexSpace r)) (0 : ComplexSpace 1)) ρ := by
        rw [mem_ball, complexify_append_AnnulusFieldFamily]
        refine dist_append_lt hρ (hargs x hxi) ?_
        rw [dist_eq_norm, sub_zero]
        have : complexify (fun _ : Fin 1 => (0 : ℝ)) = 0 := by funext; simp [complexify]
        rw [this, norm_zero]; exact hρ
      refine ⟨fun j => ?_, hroomx, ?_⟩
      · show |X x j| < η
        have hj : |X x j| ≤ ‖X x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (X x) j
        have : θ ≤ 1 / 2 := min_le_left _ _
        have : θ * η ≤ η / 2 := by nlinarith
        linarith
      · have h := annulus_error_le (stateIndependentField G)
          (Fin.append (Fin.append (c i) (0 : ComplexSpace r)) (0 : ComplexSpace 1)) hρ
          (stateIndependentFactor G o _ ρ hρ hroom2).larger_room
          (o (fun i => x (Fin.castAdd 2 i))) (X x) hroomx
          (stateIndependentFactor_normalized E G hGv o _ ρ hρ hroom2 _) hXρ
          (fun j => (sp j : ℝ))
        have hb : (stateIndependentField G).bound = G.bound := rfl
        rw [hb] at h
        have hθ2 : θ ≤ ρ / (8 * G.bound * (1 + Ssum)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hK : 4 * G.bound / ρ * (1 + Ssum) * ‖X x‖ < η := by
          have h1 : ‖X x‖ < ρ / (8 * G.bound * (1 + Ssum)) * η := by nlinarith
          have h2 : 4 * G.bound / ρ * (1 + Ssum) * (ρ / (8 * G.bound * (1 + Ssum)) * η) =
              η / 2 := by field_simp; ring
          have h3 : 0 < 4 * G.bound / ρ * (1 + Ssum) := by positivity
          nlinarith
        exact lt_of_le_of_lt h hK
    identity := by
      intro x hxi
      have h := (hx x hxi.1).2.2.2.2
      show Q.scalar _ (Q.coordinate x) =
        amp (fun i => x (Fin.castAdd 2 i)) *
          E.realValue (Fin.append (o (fun i => x (Fin.castAdd 2 i))) (0 : Space r)) *
          Real.rpow (Q.coordinate x).1 (lam : ℝ) * (Q.coordinate x).2 ^ m *
          (stateIndependentFactor G o _ ρ hρ hroom2).value (fun i => x (Fin.castAdd 2 i))
            (X x) 0
      rw [stateIndependentFactor_value, h, hEreal x hxi]
      ring }
  have hbaseE : ∀ β ∈ ball (c i) (2 * ρ), Fin.append β (0 : ComplexSpace r) ∈ E.domain := by
    intro β hβ
    have hy : Fin.append β (0 : ComplexSpace r) ∈ G.domain :=
      hroom2 (mem_ball.mpr (dist_append_lt (by linarith) (mem_ball.mp hβ)
        (by rw [dist_self]; linarith)))
    have h := (hGD hy).2.1
    rwa [profileBase_append] at h
  have hMiamp : GloballySubanalyticOn Qi.region
      (fun x => Mi.amplitude (fun i => x (Fin.castAdd 2 i))) :=
    globallySubanalyticOn_mul (parameter_definable_on_piece Qi hampd)
      (base_value_definable E (c i) hρ hbaseE Qi.region_definable
        (fun x => o (fun i => x (Fin.castAdd 2 i)))
        (fun k => parameter_definable_on_piece Qi (ho k))
        (fun x hxi => (complexify_mem_ball_iff _ _ hρ).mpr hxi.2))
  refine hasFramedSubdivision_of_form
    (Or.inr (Or.inr ⟨Mi, ?_, hatlas.mono_eq (fun x hx => hx.1) rfl, hMiamp⟩))
  exact ⟨⟨le_rfl, fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩,
    ⟨le_rfl, le_rfl, le_rfl⟩, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
    fun hm hl => (hrate hm hl).elim⟩

#print axioms annulus_family_framed

end Hilbert16.TerminalModels
