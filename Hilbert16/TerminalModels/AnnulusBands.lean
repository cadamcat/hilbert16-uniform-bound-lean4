import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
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
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusBandCells
import Hilbert16.TerminalModels.AnnulusCells
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusLater
import Hilbert16.TerminalModels.AnnulusSmallError
import Hilbert16.TerminalModels.AnnulusSmallPart
import Hilbert16.TerminalModels.AnnulusStrips
import Hilbert16.TerminalModels.AnnulusWeightBin
import Hilbert16.TerminalModels.AnnulusWeightStrip
import Hilbert16.TerminalModels.CommonCoarserFrame
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.Pending.FramedPieceFormMono
/-! # Later frames of non-resonant monomial annuli

For a later tolerance the annulus is cut, in the logarithmic coordinates of
clock and state, into the part where every generator is small (an annulus at
the later tolerance), bounded cells where two non-parallel generators are not
small, and strips where one direction class of generators is not small.
Away from the state-rate resonance every amplitude has a fixed margin, so one
frame fits all pieces.
Source: 09-subdivision.tex:233–254,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The frame of a single annulus with a given resonant rate margin. -/
def annulusOwnFrame {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {rateMargin : ℝ} (hrateMargin : 0 < rateMargin) : TerminalAnalyticFrame where
  clockPowers := {N.clockPower}
  statePowers := {N.statePower}
  profilePowers := Finset.univ.image fun j => (N.profiles.clockPower j, N.profiles.statePower j)
  profileCountBound := N.profiles.count
  argumentCountBound := N.factor.ordinaryCount + N.profiles.count + 1
  analyticBound := N.factor.field.bound
  analyticBound_positive := N.factor.field.bound_positive
  room := N.factor.radius
  room_positive := N.factor.radius_positive
  regularMargin := 1
  regularMargin_positive := one_pos
  rateMargin := rateMargin
  rateMargin_positive := hrateMargin

theorem annulusOwnFrame_fits {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    {rateMargin : ℝ} (hrateMargin : 0 < rateMargin)
    (hno_second : N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ P.region, ∀ q, N.profiles.clockPower q ≠ 0 →
        rateMargin ≤ |(N.profiles.clockPower q : ℝ) +
          (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|) :
    N.FitsFrame (annulusOwnFrame N hrateMargin) :=
  ⟨⟨le_rfl, fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩,
    ⟨le_rfl, le_rfl, le_rfl⟩, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
    hno_second⟩

/-- The all-small part of an annulus on any coordinate-preserving subpiece:
once every generator is below `η / K`, the annulus is an annulus at `η` in
every frame fitting it. Source: 09-subdivision.tex:233–254. -/
theorem annulus_small_framed {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (N : AnnulusForm P ε) :
    ∃ K : ℝ, 1 < K ∧ ∀ {F : TerminalAnalyticFrame}, N.FitsFrame F → ∀ η : ℝ, 0 < η → η ≤ ε →
      ∀ Q : ScalarIdentityPiece A, Q.region ⊆ P.region → Q.coordinate = P.coordinate →
        Q.scalar = P.scalar → (∀ x ∈ Q.region, ∀ j, |annulusGen N x j| < η / K) →
        ∃ M : AnnulusForm Q η, M.FitsFrame F ∧ M.amplitude = N.amplitude := by
  set B := N.factor.field.bound
  set R := N.factor.radius
  have hB : 0 < B := N.factor.field.bound_positive
  have hR : 0 < R := N.factor.radius_positive
  set S := ∑ j, |(N.profiles.statePower j : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hT1 : 0 ≤ 4 * B / R * (1 + S) := by positivity
  have hT2 : 0 ≤ 2 * ε / R := by positivity
  refine ⟨4 * B / R * (1 + S) + 2 + 2 * ε / R, by linarith,
    fun {F} hfit η hη hηε Q hsub hcoord hscalar hsmall => ?_⟩
  set K := 4 * B / R * (1 + S) + 2 + 2 * ε / R with hK
  have hK0 : 0 < K := by linarith
  set δ := η / K with hδ
  have hδ0 : 0 < δ := div_pos hη hK0
  have hδη : δ ≤ η := div_le_self hη.le (by linarith)
  have hδR : δ ≤ R / 2 := by
    rw [hδ, div_le_iff₀ hK0]
    have h1 : R / 2 * (2 * ε / R) = ε := by field_simp
    have h2 : R / 2 * K = R / 2 * (4 * B / R * (1 + S) + 2) + R / 2 * (2 * ε / R) := by
      rw [hK]; ring
    have h3 : 0 ≤ R / 2 * (4 * B / R * (1 + S) + 2) := by positivity
    linarith
  have hδerr : 4 * B / R * (1 + S) * δ < η := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ hK0]
    have : 4 * B / R * (1 + S) < K := by linarith
    nlinarith
  refine (annulusForm_later (Q := Q) hηε hsub hcoord hscalar N
    (fun x hx j => ?_) ?_ hfit).imp fun M hM => ⟨hM.1, hM.2.2.2.1⟩
  · rw [hcoord]
    exact (hsmall x hx j).trans_le hδη
  · intro x hx
    have hxP : x ∈ P.region := hsub hx
    obtain ⟨-, hroom, -⟩ := N.bounds x hxP
    have hXn : ‖N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1
        (P.coordinate x).2‖ < δ := (pi_norm_lt_iff hδ0).2 fun j => by
      simpa [Real.norm_eq_abs, annulusGen] using hsmall x hx j
    have h := annulus_error_le N.factor.field N.factor.center hR N.factor.larger_room
      (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2)
      hroom (N.normalized _) (hXn.trans_le hδR) (fun j => (N.profiles.statePower j : ℝ))
    have h2 : 4 * B / R * (1 + S) * ‖N.profiles.value (fun i => x (Fin.castAdd 2 i))
        (P.coordinate x).1 (P.coordinate x).2‖ ≤ 4 * B / R * (1 + S) * δ :=
      mul_le_mul_of_nonneg_left hXn.le (by positivity)
    have h3 := lt_of_le_of_lt (h.trans h2) hδerr
    simp only [hcoord]
    exact h3

/-- The weighted strip of a generator with nonzero state power keeps a
margin from the resonance at zero weighted clock power: for state power
different from one this is the non-resonance margin, and for the linear
zero-time annulus it is the resonant rate margin of the generator.
Source: 09-subdivision.tex:597–633. -/
theorem weighted_resonance_margin {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) {κ : ℝ} (hres : annulusNonResonant N κ)
    {rateMargin : ℝ}
    (hno_second : N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ P.region, ∀ q, N.profiles.clockPower q ≠ 0 →
        rateMargin ≤ |(N.profiles.clockPower q : ℝ) +
          (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|)
    (hrate : N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ P.region,
        4 * ε * |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ rateMargin ∧
        ∀ q, N.profiles.clockPower q ≠ 0 →
          4 * ε * |(N.profiles.statePower q : ℝ) *
            N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ rateMargin)
    (j : Fin N.profiles.count) (hj : N.profiles.statePower j ≠ 0) :
    ∀ x ∈ P.region,
      (N.clockPower : ℝ) - ((N.statePower : ℝ) - 1) *
          ((N.profiles.clockPower j / N.profiles.statePower j : ℚ) : ℝ) = 0 →
        (N.profiles.clockPower j / N.profiles.statePower j : ℚ) ≠ 0 →
        min κ (3 * rateMargin / (4 * |(N.profiles.statePower j : ℝ)|)) ≤
          |annulusStateRate N x + ((N.profiles.clockPower j / N.profiles.statePower j : ℚ) : ℝ)| := by
  intro x hx hlam hq
  set aj : ℝ := (N.profiles.clockPower j : ℝ)
  set sj : ℝ := (N.profiles.statePower j : ℝ)
  have hsj : sj ≠ 0 := Rat.cast_ne_zero.mpr hj
  have hqR : ((N.profiles.clockPower j / N.profiles.statePower j : ℚ) : ℝ) = aj / sj := by
    push_cast; rfl
  rw [hqR] at hlam ⊢
  by_cases hm : N.statePower = 1
  · -- the linear zero-time annulus
    have hmR : (N.statePower : ℝ) = 1 := by exact_mod_cast hm
    have hlR : (N.clockPower : ℝ) = 0 := by rw [hmR] at hlam; linarith
    have hl : N.clockPower = 0 := by exact_mod_cast hlR
    have haj : N.profiles.clockPower j ≠ 0 := by
      intro h
      apply hq
      rw [h, zero_div]
    have h1 := hno_second hm hl x hx j haj
    have h2 := (hrate hm hl x hx).2 j haj
    obtain ⟨-, -, herr⟩ := N.bounds x hx
    set F := N.factor.value (fun i => x (Fin.castAdd 2 i))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2) 0
    set Am := N.amplitude (fun i => x (Fin.castAdd 2 i))
    have hF : |F - 1| < ε := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) herr
    have hR : annulusStateRate N x = Am * F := by
      simp only [annulusStateRate, hl, hm, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero,
        sub_self, zpow_zero, mul_one]
      rfl
    rw [hR]
    have hsA : |sj * Am| * |F - 1| ≤ rateMargin / 4 := by
      have := mul_le_mul_of_nonneg_left hF.le (abs_nonneg (sj * Am))
      nlinarith [abs_nonneg (sj * Am)]
    have hkey : 3 * rateMargin / 4 ≤ |sj * (Am * F + aj / sj)| := by
      have he : sj * (Am * F + aj / sj) = (aj + sj * Am) + (sj * Am) * (F - 1) := by
        field_simp; ring
      rw [he]
      have := abs_sub_abs_le_abs_sub (aj + sj * Am) (-((sj * Am) * (F - 1)))
      rw [sub_neg_eq_add, abs_neg, abs_mul] at this
      linarith
    rw [abs_mul] at hkey
    have hsj0 : 0 < |sj| := abs_pos.mpr hsj
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · -- away from the resonance
    have hm1 : (N.statePower : ℝ) - 1 ≠ 0 := by
      intro h; apply hm; exact_mod_cast (sub_eq_zero.mp h)
    have hl : N.clockPower ≠ 0 := by
      intro h
      have hlR : (N.clockPower : ℝ) = 0 := by exact_mod_cast h
      rw [hlR, zero_sub, neg_eq_zero] at hlam
      rcases mul_eq_zero.mp hlam with h1 | h1
      · exact hm1 h1
      · apply hq
        have : aj = 0 := by
          rcases div_eq_zero_iff.mp h1 with h2 | h2
          · exact h2
          · exact (hsj h2).elim
        have : N.profiles.clockPower j = 0 := Rat.cast_eq_zero.mp this
        rw [this, zero_div]
    have h := hres hm hl x hx
    have hres_eq : annulusResonantRate N = -(aj / sj) := by
      simp only [annulusResonantRate]
      rw [div_eq_iff hm1]
      linarith
    rw [hres_eq, sub_neg_eq_add] at h
    exact (min_le_left _ _).trans h

/-- Parallel generators: proportional exponent vectors. -/
def genPar {r : ℕ} (cp sp : Fin r → ℚ) (j k : Fin r) : Prop := cp j * sp k - cp k * sp j = 0

/-- The part of an annulus where a generator exceeds `c`. -/
def genAbove {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (j : Fin N.profiles.count)
    (c : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ c < |annulusGen N x j|}

/-- The part of an annulus where a generator is below `c`. -/
def genBelow {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (j : Fin N.profiles.count)
    (c : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ |annulusGen N x j| < c}

theorem genAbove_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) (j : Fin N.profiles.count) (c : ℝ) : GloballySubanalytic (genAbove N j c) :=
  globallySubanalytic_lt (GloballySubanalyticOn.const P.region_definable c)
    (globallySubanalyticOn_abs (annulusProfile_definable N hN.2.1 j))

theorem genBelow_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hN : N.Regular) (j : Fin N.profiles.count) (c : ℝ) : GloballySubanalytic (genBelow N j c) :=
  globallySubanalytic_lt (globallySubanalyticOn_abs (annulusProfile_definable N hN.2.1 j))
    (GloballySubanalyticOn.const P.region_definable c)

theorem genAbove_fiber_open {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (j : Fin N.profiles.count) (c : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ genAbove N j c} := by
  have h := (annulusProfile_fiber_continuousOn N p j).abs.isOpen_inter_preimage
    (P.region_fiber_open p) (isOpen_Ioi (a := c))
  convert h using 1
  ext z
  simp only [genAbove, annulusGen, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi,
    Fin.append_left]

theorem genBelow_fiber_open {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (j : Fin N.profiles.count) (c : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ genBelow N j c} := by
  have h := (annulusProfile_fiber_continuousOn N p j).abs.isOpen_inter_preimage
    (P.region_fiber_open p) (isOpen_Iio (a := c))
  convert h using 1
  ext z
  simp only [genBelow, annulusGen, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio,
    Fin.append_left]

/-- The band cover at a threshold `δ`: finitely many open definable parts of
the annulus, each all-small, a bounded cell, a pure-time strip or a weighted
strip of one generator. Source: 09-subdivision.tex:233–254. -/
theorem annulus_band_cover {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (N : AnnulusForm P ε) (hN : N.Regular) {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ (n : ℕ) (U : Fin n → Set (Space (a + 2))) (hsub : ∀ i, U i ⊆ P.region)
      (_ : ∀ i p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U i})
      (_ : ∀ i, GloballySubanalytic (U i)), P.region ⊆ (⋃ i, U i) ∧ ∀ i,
      (∀ x ∈ U i, ∀ j, |annulusGen N x j| < δ) ∨
      (∃ (Λ : ℝ) (τ₀ z₀ : Space a → ℝ), GloballySubanalyticOn univ τ₀ ∧
        GloballySubanalyticOn univ z₀ ∧ ∀ x ∈ U i, CellBounds P Λ τ₀ z₀ x) ∨
      (∃ (Λ : ℝ) (τ₀ : Space a → ℝ), GloballySubanalyticOn univ τ₀ ∧ ∀ x ∈ U i,
        0 < τ₀ (fun i => x (Fin.castAdd 2 i)) ∧
        τ₀ (fun i => x (Fin.castAdd 2 i)) ≤ (P.coordinate x).1 ∧
        (P.coordinate x).1 ≤ Λ * τ₀ (fun i => x (Fin.castAdd 2 i)) ∧
        ∀ k, N.profiles.statePower k ≠ 0 → |annulusGen N x k| < δ) ∨
      (∃ j, N.profiles.statePower j ≠ 0 ∧ ∃ (Λ : ℝ) (u₀ : Space a → ℝ),
        GloballySubanalyticOn univ u₀ ∧ ∀ x ∈ U i,
        0 < u₀ (fun i => x (Fin.castAdd 2 i)) ∧
        u₀ (fun i => x (Fin.castAdd 2 i)) ≤
          annulusWeightedState P (N.profiles.clockPower j / N.profiles.statePower j) x ∧
        annulusWeightedState P (N.profiles.clockPower j / N.profiles.statePower j) x ≤
          Λ * u₀ (fun i => x (Fin.castAdd 2 i)) ∧
        ∀ k, N.profiles.clockPower k -
            (N.profiles.clockPower j / N.profiles.statePower j) * N.profiles.statePower k ≠ 0 →
          |annulusGen N x k| < δ) := by
  classical
  set r := N.profiles.count
  set cp := N.profiles.clockPower
  set sp := N.profiles.statePower
  have hδ2 : 0 < δ / 2 := by positivity
  let Sm : Set (Space (a + 2)) := annulusSmallRegion N δ
  let Cl : Fin r × Fin r → Set (Space (a + 2)) := fun jk =>
    if genPar cp sp jk.1 jk.2 then Sm else genAbove N jk.1 (δ / 2) ∩ genAbove N jk.2 (δ / 2)
  let T : Fin r → Fin r → Set (Space (a + 2)) := fun j k =>
    if genPar cp sp j k then P.region else genBelow N k δ
  let St : Fin r → Set (Space (a + 2)) := fun j =>
    genAbove N j (δ / 2) ∩ {x | ∀ k, x ∈ T j k}
  let Uf : Unit ⊕ (Fin r × Fin r) ⊕ Fin r → Set (Space (a + 2)) :=
    Sum.elim (fun _ => Sm) (Sum.elim Cl St)
  let e := Fintype.equivFin (Unit ⊕ (Fin r × Fin r) ⊕ Fin r)
  have hSmsub : Sm ⊆ P.region := fun x hx => hx.1
  have hSmdef : GloballySubanalytic Sm := annulusSmallRegion_definable N hN.2.1 δ
  have hSmopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ Sm} :=
    annulusSmallRegion_fiber_open N δ
  have hT : ∀ j k, T j k ⊆ P.region ∧ GloballySubanalytic (T j k) ∧
      ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ T j k} := by
    intro j k
    by_cases h : genPar cp sp j k
    · simp only [T, h, ↓reduceIte]
      exact ⟨subset_rfl, P.region_definable, P.region_fiber_open⟩
    · simp only [T, h, ↓reduceIte]
      exact ⟨fun x hx => hx.1, genBelow_definable N hN k δ, genBelow_fiber_open N k δ⟩
  have hU : ∀ i, Uf i ⊆ P.region ∧ GloballySubanalytic (Uf i) ∧
      ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ Uf i} := by
    rintro (_ | jk | j)
    · exact ⟨hSmsub, hSmdef, hSmopen⟩
    · by_cases h : genPar cp sp jk.1 jk.2
      · simp only [Uf, Sum.elim_inr, Sum.elim_inl, Cl, h, ↓reduceIte]
        exact ⟨hSmsub, hSmdef, hSmopen⟩
      · simp only [Uf, Sum.elim_inr, Sum.elim_inl, Cl, h, ↓reduceIte]
        refine ⟨fun x hx => hx.1.1, (genAbove_definable N hN _ _).inter
          (genAbove_definable N hN _ _), fun p => ?_⟩
        exact (genAbove_fiber_open N _ _ p).inter (genAbove_fiber_open N _ _ p)
    · simp only [Uf, Sum.elim_inr, St]
      refine ⟨fun x hx => hx.1.1, (genAbove_definable N hN _ _).inter
        (globallySubanalytic_forall_fin _ fun k => (hT j k).2.1), fun p => ?_⟩
      have h := (genAbove_fiber_open N j (δ / 2) p).inter
        (isOpen_iInter_of_finite fun k => (hT j k).2.2 p)
      convert h using 1
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  refine ⟨Fintype.card (Unit ⊕ (Fin r × Fin r) ⊕ Fin r), fun i => Uf (e.symm i),
    fun i => (hU _).1, fun i => (hU _).2.2, fun i => (hU _).2.1, ?_, fun i => ?_⟩
  · -- covering
    intro x hx
    by_cases hall : ∀ j, |annulusGen N x j| < δ
    · exact mem_iUnion.mpr ⟨e (Sum.inl ()), by
        rw [Equiv.symm_apply_apply]; exact ⟨hx, hall⟩⟩
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    by_cases hcl : ∃ k, ¬ genPar cp sp j k ∧ δ / 2 < |annulusGen N x k|
    · obtain ⟨k, hk, hk2⟩ := hcl
      refine mem_iUnion.mpr ⟨e (Sum.inr (Sum.inl (j, k))), ?_⟩
      rw [Equiv.symm_apply_apply]
      simp only [Uf, Sum.elim_inr, Sum.elim_inl, Cl, hk, ↓reduceIte]
      exact ⟨⟨hx, by linarith⟩, hx, hk2⟩
    · push Not at hcl
      refine mem_iUnion.mpr ⟨e (Sum.inr (Sum.inr j)), ?_⟩
      rw [Equiv.symm_apply_apply]
      refine ⟨⟨hx, by linarith⟩, fun k => ?_⟩
      by_cases h : genPar cp sp j k
      · simp only [T, h, ↓reduceIte]; exact hx
      · simp only [T, h, ↓reduceIte]; exact ⟨hx, by linarith [hcl k h]⟩
  · -- the alternatives
    dsimp only
    generalize e.symm i = ι0
    rcases ι0 with _ | ⟨j, k⟩ | j
    · exact Or.inl fun x hx => hx.2
    · by_cases h : genPar cp sp j k
      · left
        intro x hx
        simp only [Uf, Sum.elim_inr, Sum.elim_inl, Cl, h, ↓reduceIte] at hx
        exact hx.2
      · right; left
        refine ⟨cellRatio N δ j k, cellTau N δ j k, cellZ N δ j k,
          cellTau_definable hε.le N hN hδ.le j k, cellZ_definable hε.le N hN hδ.le j k,
          fun x hx => ?_⟩
        simp only [Uf, Sum.elim_inr, Sum.elim_inl, Cl, h, ↓reduceIte] at hx
        exact cell_window N hx.1.1 hδ hδε.le j k h hx.1.2 hx.2.2
    · by_cases hs : sp j = 0
      · -- a pure-time generator
        have ha : cp j ≠ 0 := (N.profiles.nonconstant j).resolve_right (not_not.mpr hs)
        right; right; left
        refine ⟨(2 * ε / δ) ^ |((1 / cp j : ℚ) : ℝ)|, stripLow N δ j (cp j),
          stripLow_definable hε.le N hN hδ.le j _, fun x hx => ?_⟩
        obtain ⟨⟨hxP, hjx⟩, hT'⟩ := hx
        have hve : (P.coordinate x).1 ^ (cp j : ℝ) = (P.coordinate x).1 ^ (cp j : ℝ) *
            (P.coordinate x).2 ^ (sp j : ℝ) := by rw [hs]; simp
        obtain ⟨h1, h2, h3⟩ := strip_window N hxP hδ hδε.le j hjx ha
          (P.positive_clock x hxP) hve
        refine ⟨h1, h2, h3, fun k hk => ?_⟩
        have hnp : ¬ genPar cp sp j k := by
          simp only [genPar, hs, mul_zero, sub_zero]; exact mul_ne_zero ha hk
        have := hT' k
        simp only [T, hnp, ↓reduceIte] at this
        exact this.2
      · -- a weighted generator
        right; right; right
        refine ⟨j, hs, (2 * ε / δ) ^ |((1 / sp j : ℚ) : ℝ)|, stripLow N δ j (sp j),
          stripLow_definable hε.le N hN hδ.le j _, fun x hx => ?_⟩
        obtain ⟨⟨hxP, hjx⟩, hT'⟩ := hx
        have hτ := P.positive_clock x hxP
        have hz := N.positive_state x hxP
        have hsR : (sp j : ℝ) ≠ 0 := by exact_mod_cast hs
        have hve : (annulusWeightedState P (cp j / sp j) x) ^ (sp j : ℝ) =
            (P.coordinate x).1 ^ (cp j : ℝ) * (P.coordinate x).2 ^ (sp j : ℝ) := by
          rw [annulusWeightedState]
          simp only [Real.rpow_eq_pow]
          rw [Real.mul_rpow hz.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le]
          have : ((cp j / sp j : ℚ) : ℝ) * (sp j : ℝ) = (cp j : ℝ) := by
            push_cast; field_simp
          rw [this, mul_comm]
        obtain ⟨h1, h2, h3⟩ := strip_window N hxP hδ hδε.le j hjx hs
          (mul_pos hz (Real.rpow_pos_of_pos hτ _)) hve
        refine ⟨h1, h2, h3, fun k hk => ?_⟩
        have hnp : ¬ genPar cp sp j k := by
          intro hp
          apply hk
          simp only [genPar] at hp
          field_simp
          linarith
        have := hT' k
        simp only [T, hnp, ↓reduceIte] at this
        exact this.2

/-- A non-resonant annulus with definable data and the rate relations has one
frame before every later tolerance.
Source: 09-subdivision.tex:233–254,556–650. -/
theorem annulus_nonresonant_later_frame {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4)
    (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    {κ : ℝ} (hκ : 0 < κ) (hres : annulusNonResonant N κ)
    {rateMargin : ℝ} (hrateMargin : 0 < rateMargin)
    (hno_second : N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ P.region, ∀ q, N.profiles.clockPower q ≠ 0 →
        rateMargin ≤ |(N.profiles.clockPower q : ℝ) +
          (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|)
    (hrate : N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ P.region,
        4 * ε * |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ rateMargin ∧
        ∀ q, N.profiles.clockPower q ≠ 0 →
          4 * ε * |(N.profiles.statePower q : ℝ) *
            N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ rateMargin) :
    HasLaterFrame P ε := by
  classical
  -- Frames fixed before the later tolerance.
  obtain ⟨KS, hKS, hsmall⟩ := annulus_small_framed hε N
  obtain ⟨FC, hFC⟩ := annulus_cell_framed hε hε4 N hN hatlas
  obtain ⟨FT, KT, hKT, hFT⟩ := annulus_timeStrip_framed hε hε4 N hN hatlas
  let κj : Fin N.profiles.count → ℝ := fun j =>
    min κ (3 * rateMargin / (4 * |(N.profiles.statePower j : ℝ)|))
  have hW : ∀ j, ∃ (F : TerminalAnalyticFrame) (K : ℝ), 0 < K ∧
      (N.profiles.statePower j ≠ 0 → ∀ η : ℝ, 0 < η → η ≤ ε →
        ∀ (Λ : ℝ) (u₀ : Space a → ℝ), GloballySubanalyticOn univ u₀ →
          ∀ Q : ScalarIdentityPiece A, Q.region ⊆ P.region → Q.coordinate = P.coordinate →
            Q.scalar = P.scalar →
            (∀ x ∈ Q.region, 0 < u₀ (fun i => x (Fin.castAdd 2 i)) ∧
              u₀ (fun i => x (Fin.castAdd 2 i)) ≤
                annulusWeightedState P (N.profiles.clockPower j / N.profiles.statePower j) x ∧
              annulusWeightedState P (N.profiles.clockPower j / N.profiles.statePower j) x ≤
                Λ * u₀ (fun i => x (Fin.castAdd 2 i)) ∧
              (∀ k, N.profiles.clockPower k -
                  (N.profiles.clockPower j / N.profiles.statePower j) *
                    N.profiles.statePower k ≠ 0 →
                |annulusGen N x k| < η / K) ∧
              ((N.clockPower : ℝ) - ((N.statePower : ℝ) - 1) *
                  ((N.profiles.clockPower j / N.profiles.statePower j : ℚ) : ℝ) = 0 →
                (N.profiles.clockPower j / N.profiles.statePower j : ℚ) ≠ 0 →
                κj j ≤ |annulusStateRate N x +
                  ((N.profiles.clockPower j / N.profiles.statePower j : ℚ) : ℝ)|)) →
            HasFramedSubdivision Q F η) := by
    intro j
    by_cases hj : N.profiles.statePower j = 0
    · exact ⟨unitFrame, 1, one_pos, fun h => (h hj).elim⟩
    · have hsj : 0 < |(N.profiles.statePower j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
      have hκj : 0 < κj j := lt_min hκ (by positivity)
      obtain ⟨F, K, hK, h⟩ := annulus_weightedStrip_framed hε hε4 N hN hatlas
        (N.profiles.clockPower j / N.profiles.statePower j) hκj
      exact ⟨F, K, hK, fun _ => h⟩
  choose FW KW hKW hFW using hW
  -- One common frame.
  let FN := annulusOwnFrame N hrateMargin
  let fam : Fin (3 + N.profiles.count) → TerminalAnalyticFrame := Fin.append ![FN, FC, FT] FW
  obtain ⟨G, hG⟩ := exists_common_coarser_frame fam
  have hGN : FrameCoarser FN G := by simpa [fam] using hG (Fin.castAdd _ 0)
  have hGC : FrameCoarser FC G := by simpa [fam] using hG (Fin.castAdd _ 1)
  have hGT : FrameCoarser FT G := by simpa [fam] using hG (Fin.castAdd _ 2)
  have hGW : ∀ j, FrameCoarser (FW j) G := fun j => by simpa [fam] using hG (Fin.natAdd 3 j)
  have hfitN := annulusOwnFrame_fits N hrateMargin hno_second
  -- The later tolerance.
  set K := KS + KT + ∑ j, KW j with hK
  have hKWs : 0 ≤ ∑ j, KW j := Finset.sum_nonneg fun j _ => (hKW j).le
  have hK1 : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hKSK : KS ≤ K := by linarith
  have hKTK : KT ≤ K := by linarith
  have hKWK : ∀ j, KW j ≤ K := fun j => by
    have := Finset.single_le_sum (fun i _ => (hKW i).le) (Finset.mem_univ j)
    linarith
  refine hasLaterFrame_of_framed ⟨G, fun η hη hηε => ?_⟩
  set δ := η / K with hδ
  have hδ0 : 0 < δ := div_pos hη hK0
  have hδε : δ < ε := by
    rw [hδ, div_lt_iff₀ hK0]
    nlinarith
  have hle : ∀ {K' : ℝ}, 0 < K' → K' ≤ K → δ ≤ η / K' := fun hK' hK'K =>
    div_le_div_of_nonneg_left hη.le hK' hK'K
  obtain ⟨n, U, hsub, hopen, hdef, hcover, hU⟩ := annulus_band_cover hε N hN hδ0 hδε
  refine hasFramedSubdivision_of_cover U hsub hopen hdef hcover (fun i => ?_)
  set Q := restrictScalarPiece P (U i) (hsub i) (hopen i) (hdef i)
  rcases hU i with hS | ⟨Λ, τ₀, z₀, hτ₀, hz₀, hcell⟩ | ⟨Λ, τ₀, hτ₀, htime⟩ |
      ⟨j, hj, Λ, u₀, hu₀, hw⟩
  · obtain ⟨M, hM, hMamp⟩ := hsmall hfitN η hη hηε Q (hsub i) rfl rfl
      (fun x hx k => (hS x hx k).trans_le (hle (by linarith) hKSK))
    have hamp : Preparation.GloballySubanalyticOn Q.region
        (fun x => M.amplitude (fun i => x (Fin.castAdd 2 i))) := by
      rw [hMamp]
      exact parameter_definable_on_piece Q hN.2.2
    exact hasFramedSubdivision_of_form
      (FramedPieceForm.mono hGN (Or.inr (Or.inr ⟨M, hM, hatlas.mono_eq (hsub i) rfl, hamp⟩)))
  · exact (hFC η hη hηε Λ τ₀ z₀ hτ₀ hz₀ Q (hsub i) rfl rfl hcell).mono hGC
  · refine (hFT η hη hηε Λ τ₀ hτ₀ Q (hsub i) rfl rfl (fun x hx => ?_)).mono hGT
    obtain ⟨h1, h2, h3, h4⟩ := htime x hx
    exact ⟨h1, h2, h3, fun k hk => (h4 k hk).trans_le (hle hKT hKTK)⟩
  · refine (hFW j hj η hη hηε Λ u₀ hu₀ Q (hsub i) rfl rfl (fun x hx => ?_)).mono (hGW j)
    obtain ⟨h1, h2, h3, h4⟩ := hw x hx
    exact ⟨h1, h2, h3, fun k hk => (h4 k hk).trans_le (hle (hKW j) (hKWK j)),
      weighted_resonance_margin N hres hno_second hrate j hj x (hsub i hx)⟩

#print axioms annulus_band_cover
#print axioms annulus_nonresonant_later_frame

end Hilbert16.TerminalModels
