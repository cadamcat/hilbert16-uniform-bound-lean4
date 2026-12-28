import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusCells
import Hilbert16.TerminalModels.AnnulusCharts
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusGrid
import Hilbert16.TerminalModels.AnnulusStrips
import Hilbert16.TerminalModels.AnnulusWeightBin
import Hilbert16.TerminalModels.AnnulusWeightForms
import Hilbert16.TerminalModels.AnnulusWeightWindows
import Hilbert16.TerminalModels.CommonCoarserFrame
import Hilbert16.TerminalModels.LaterFrameBasic
/-! # Weighted strips of a monomial annulus

A weighted strip is cut into relative bins of the weighted state. At zero
weighted clock power each bin is a non-resonant weighted annulus; with zero
weight it is a fast annulus; otherwise each bin is cut by the size of the
pure-time part `Z = ρ τ^λ'` of the state rate into a slow annulus, a fast
annulus and a comparable part, which is a bounded cell.
Source: 09-subdivision.tex:233–254,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A ratio range of a fiberwise continuous definable function is covered by
relative bins of any small width. -/
theorem grid_framed {Q : ScalarIdentityPiece A} {F : TerminalAnalyticFrame} {η : ℝ}
    (f : Space (a + 2) → ℝ) (hfdef : GloballySubanalyticOn Q.region f)
    (hfcont : ∀ p, ContinuousOn (fun z : Plane => f (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ Q.region})
    (u₀ : Space a → ℝ) (hu₀ : GloballySubanalyticOn univ u₀) (Λ : ℝ)
    (hQ : ∀ x ∈ Q.region, 0 < u₀ (fun i => x (Fin.castAdd 2 i)) ∧
      u₀ (fun i => x (Fin.castAdd 2 i)) ≤ f x ∧ f x ≤ Λ * u₀ (fun i => x (Fin.castAdd 2 i)))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hbin : ∀ (uc : Space a → ℝ), GloballySubanalyticOn univ uc →
      ∀ (U : Set (Space (a + 2))) (hU : U ⊆ Q.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, 0 < uc (fun i => x (Fin.castAdd 2 i)) ∧ uc (fun i => x (Fin.castAdd 2 i)) < f x ∧
          f x < uc (fun i => x (Fin.castAdd 2 i)) * (1 + h)) →
        HasFramedSubdivision (restrictScalarPiece Q U hU hopen hdef) F η) :
    HasFramedSubdivision Q F η := by
  classical
  set g := h / 3 with hgdef
  have hg : 0 < g := by positivity
  have hg1 : g ≤ 1 := by rw [hgdef]; linarith
  set ρ := 1 + g with hρdef
  have hρ : 1 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : ρ * ρ ≤ 1 + h := by
    have : g * g ≤ g := mul_le_of_le_one_right hg.le hg1
    rw [hρdef]; nlinarith
  obtain ⟨I, hI⟩ := exists_grid_bin (Λ := Λ) hρ
  let uc : Fin I → Space a → ℝ := fun n p => |u₀ p| * (ρ ^ (n : ℕ) / ρ)
  have huc : ∀ n, GloballySubanalyticOn univ (uc n) := fun n =>
    globallySubanalyticOn_mul (globallySubanalyticOn_abs hu₀)
      (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  have huc2 : ∀ n, GloballySubanalyticOn univ (fun p => uc n p * (ρ * ρ)) := fun n =>
    globallySubanalyticOn_mul (huc n) (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  let U : Fin I → Set (Space (a + 2)) := fun n =>
    cutRegion Q.region f (uc n) (fun p => uc n p * (ρ * ρ))
  have hUsub : ∀ n, U n ⊆ Q.region := fun n => cutRegion_subset _ _ _ _
  have hUdef : ∀ n, GloballySubanalytic (U n) := fun n =>
    cutRegion_definable Q.region_definable hfdef (huc n) (huc2 n)
  have hUopen : ∀ n p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U n} := fun n =>
    cutRegion_fiber_open Q.region_fiber_open hfcont _ _
  refine hasFramedSubdivision_of_cover U hUsub hUopen hUdef ?_ (fun n => ?_)
  · intro x hx
    obtain ⟨hu0, h1, h2⟩ := hQ x hx
    set p : Space a := fun i => x (Fin.castAdd 2 i)
    obtain ⟨n, hn1, hn2⟩ := hI (f x / u₀ p) ((one_le_div hu0).mpr h1)
      ((div_le_iff₀ hu0).mpr (by linarith))
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hua : |u₀ p| = u₀ p := abs_of_pos hu0
    rw [lt_div_iff₀ hu0, div_lt_iff₀ hu0] at *
    refine ⟨hx, ?_, ?_⟩
    · show |u₀ p| * (ρ ^ (n : ℕ) / ρ) < _; rw [hua]; linarith
    · show _ < |u₀ p| * (ρ ^ (n : ℕ) / ρ) * (ρ * ρ); rw [hua]
      have : u₀ p * (ρ ^ (n : ℕ) / ρ) * (ρ * ρ) = ρ ^ (n : ℕ) * ρ * u₀ p := by field_simp
      linarith
  · refine hbin (uc n) (huc n) (U n) (hUsub n) (hUopen n) (hUdef n) (fun x hx => ?_)
    obtain ⟨hxQ, ht1, ht2⟩ := hx
    obtain ⟨hu0, -, -⟩ := hQ x hxQ
    have hpn : 0 < ρ ^ ((n : ℕ)) / ρ := by positivity
    have hc : 0 < uc n (fun i => x (Fin.castAdd 2 i)) := mul_pos (abs_pos.mpr hu0.ne') hpn
    exact ⟨hc, ht1, lt_of_lt_of_le ht2 (mul_le_mul_of_nonneg_left hρ2 hc.le)⟩

theorem weightedState_definable {P Q : ScalarIdentityPiece A} (hcoord : Q.coordinate = P.coordinate)
    (q : ℚ) : GloballySubanalyticOn Q.region (annulusWeightedState P q) := by
  have h1 := coordinate_fst_definable Q
  have h2 := coordinate_snd_definable Q
  have h3 := globallySubanalyticOn_rpow_rat h1 (fun x hx => (Q.positive_clock x hx).le) q
  rw [hcoord] at h2 h3
  exact globallySubanalyticOn_mul h2 h3

theorem weightedState_continuousOn {P Q : ScalarIdentityPiece A}
    (hcoord : Q.coordinate = P.coordinate) (q : ℚ) (p : Space a) :
    ContinuousOn (fun z : Plane => annulusWeightedState P q (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ Q.region} := by
  intro z hz
  have hc := (Q.coordinate_analytic p z hz).continuousAt
  have hτ := Q.positive_clock _ hz
  rw [hcoord] at hc hτ
  simp only [annulusWeightedState]
  exact (hc.snd.mul (hc.fst.rpow_const (Or.inl hτ.ne'))).continuousWithinAt

set_option maxHeartbeats 1600000 in
/-- Weighted strips: for a weight `q`, one frame frames every
coordinate-preserving subpiece on which the weighted state `z τ^q` stays
within a ratio of a definable parameter-only value, every generator not
parallel to the weight is below `η / K`, and, at zero weighted clock power
with nonzero weight, the state rate keeps the margin `κ` from the resonance.
Source: 09-subdivision.tex:233–254,556–650. -/
theorem annulus_weightedStrip_framed {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas)
    (q : ℚ) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ F : TerminalAnalyticFrame, ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → η ≤ ε →
      ∀ (Λ : ℝ) (u₀ : Space a → ℝ), GloballySubanalyticOn univ u₀ →
        ∀ Q : ScalarIdentityPiece A, Q.region ⊆ P.region → Q.coordinate = P.coordinate →
          Q.scalar = P.scalar →
          (∀ x ∈ Q.region, 0 < u₀ (fun i => x (Fin.castAdd 2 i)) ∧
            u₀ (fun i => x (Fin.castAdd 2 i)) ≤ annulusWeightedState P q x ∧
            annulusWeightedState P q x ≤ Λ * u₀ (fun i => x (Fin.castAdd 2 i)) ∧
            (∀ k, N.profiles.clockPower k - q * N.profiles.statePower k ≠ 0 →
              |annulusGen N x k| < η / K) ∧
            ((N.clockPower : ℝ) - ((N.statePower : ℝ) - 1) * (q : ℝ) = 0 → q ≠ 0 →
              κ ≤ |annulusStateRate N x + q|)) →
          HasFramedSubdivision Q F η := by
  classical
  by_cases hq : q = 0
  · -- zero weight: the fast form everywhere
    obtain ⟨F, θ, K, hθ, hθ8, hK, hbin⟩ := weightBin_fast hε4 N hN hatlas q (fun _ => hq)
    refine ⟨F, K, hK, fun η hη hηε Λ u₀ hu₀ Q hsub hcoord hscalar hstrip => ?_⟩
    have hη1 : η ≤ 1 := by linarith
    refine grid_framed (annulusWeightedState P q) (weightedState_definable hcoord q)
      (weightedState_continuousOn hcoord q) u₀ hu₀ Λ
      (fun x hx => ⟨(hstrip x hx).1, (hstrip x hx).2.1, (hstrip x hx).2.2.1⟩) (h := θ * η)
      (by positivity) ((mul_le_of_le_one_right hθ.le hη1).trans (by linarith))
      (fun uc huc U hU hopen hdef hb => ?_)
    refine hbin η hη hη1 uc huc U (hU.trans hsub) hopen hdef (fun x hx => ?_) _ rfl
    obtain ⟨h1, h2, h3⟩ := hb x hx
    refine ⟨h1, h2, h3, (hstrip x (hU hx)).2.2.2.1, ?_⟩
    simp only [hq, Rat.cast_zero, zero_div, zero_mul, abs_zero]
    positivity
  by_cases hl : wLam N q = 0
  · -- zero weighted clock power: the non-resonant form
    obtain ⟨F, θ, K, hθ, hθ8, hK, hbin⟩ := weightBin_nonres hε4 N hN hatlas q hq hl hκ
    refine ⟨F, K, hK, fun η hη hηε Λ u₀ hu₀ Q hsub hcoord hscalar hstrip => ?_⟩
    have hη1 : η ≤ 1 := by linarith
    have hlR : (N.clockPower : ℝ) - ((N.statePower : ℝ) - 1) * (q : ℝ) = 0 := by
      have h : ((wLam N q : ℚ) : ℝ) = 0 := by rw [hl]; simp
      simpa [wLam] using h
    refine grid_framed (annulusWeightedState P q) (weightedState_definable hcoord q)
      (weightedState_continuousOn hcoord q) u₀ hu₀ Λ
      (fun x hx => ⟨(hstrip x hx).1, (hstrip x hx).2.1, (hstrip x hx).2.2.1⟩) (h := θ * η)
      (by positivity) ((mul_le_of_le_one_right hθ.le hη1).trans (by linarith))
      (fun uc huc U hU hopen hdef hb => ?_)
    refine hbin η hη hη1 uc huc U (hU.trans hsub) hopen hdef (fun x hx => ?_) _ rfl
    obtain ⟨h1, h2, h3⟩ := hb x hx
    exact ⟨h1, h2, h3, (hstrip x (hU hx)).2.2.2.1, (hstrip x (hU hx)).2.2.2.2 hlR hq⟩
  · -- slow, fast and comparable parts
    obtain ⟨FF, θF, KF, hθF, hθF8, hKF, hfast⟩ := weightBin_fast hε4 N hN hatlas q (fun h => (hl h).elim)
    obtain ⟨FS, θS, KS, hθS, hθS8, hKS, hslow⟩ := weightBin_slow hε4 N hN hatlas q hq hl
    obtain ⟨FC, hFC⟩ := annulus_cell_framed hε hε4 N hN hatlas
    obtain ⟨G, hG⟩ := exists_common_coarser_frame ![FF, FS, FC]
    have hGF : FrameCoarser FF G := hG 0
    have hGS : FrameCoarser FS G := hG 1
    have hGC : FrameCoarser FC G := hG 2
    refine ⟨G, KF + KS + 1, by positivity,
      fun η hη hηε Λ u₀ hu₀ Q hsub hcoord hscalar hstrip => ?_⟩
    have hη1 : η ≤ 1 := by linarith
    set θ := min θF θS with hθdef
    have hθ0 : 0 < θ := lt_min hθF hθS
    have hθη : θ * η ≤ 1 / 8 :=
      (mul_le_of_le_one_right hθ0.le hη1).trans ((min_le_left _ _).trans hθF8)
    have hKF' : η / (KF + KS + 1) ≤ η / KF :=
      div_le_div_of_nonneg_left hη.le hKF (by linarith)
    have hKS' : η / (KF + KS + 1) ≤ η / KS :=
      div_le_div_of_nonneg_left hη.le hKS (by linarith)
    have hqa : 0 < |(q : ℝ)| := abs_pos.mpr (by exact_mod_cast hq)
    set lam : ℝ := (wLam N q : ℝ) with hlamdef
    have hlam : lam ≠ 0 := Rat.cast_ne_zero.mpr hl
    set L := |(q : ℝ)| * η / (2 * (KS + 1)) with hLdef
    set H := 2 * |(q : ℝ)| * (KF + 1) / η with hHdef
    have hL0 : 0 < L := by positivity
    have hLH : L ≤ H := by
      have h1 : L ≤ |(q : ℝ)| := by
        rw [hLdef, div_le_iff₀ (by positivity)]; nlinarith
      have h2 : |(q : ℝ)| ≤ H := by
        rw [hHdef, le_div_iff₀ hη]; nlinarith
      linarith
    set Λτ := (H / L) ^ (1 / |lam|) with hΛτ
    have hΛτ1 : 1 ≤ Λτ := Real.one_le_rpow (by rw [le_div_iff₀ hL0]; linarith) (by positivity)
    set Λc := 2 * Λτ ^ (2 * |(q : ℝ)|) * Λτ with hΛc
    have hΛq : 1 ≤ Λτ ^ (2 * |(q : ℝ)|) := Real.one_le_rpow hΛτ1 (by positivity)
    refine grid_framed (annulusWeightedState P q) (weightedState_definable hcoord q)
      (weightedState_continuousOn hcoord q) u₀ hu₀ Λ
      (fun x hx => ⟨(hstrip x hx).1, (hstrip x hx).2.1, (hstrip x hx).2.2.1⟩) (h := θ * η)
      (by positivity) (by linarith) (fun uc huc U hU hopen hdef hb => ?_)
    -- the size of the pure-time part of the state rate
    set f2 : Space (a + 2) → ℝ := fun x =>
      |wRho N uc (fun i => x (Fin.castAdd 2 i))| * Real.rpow (P.coordinate x).1 lam with hf2
    have hρdef := wRho_definable N hN huc
    have hf2def : GloballySubanalyticOn U f2 := by
      have h1 := parameter_definable_on hdef (globallySubanalyticOn_abs hρdef)
      have h2 := globallySubanalyticOn_rpow_rat
        (globallySubanalyticOn_mono (coordinate_fst_definable Q) hdef hU)
        (fun x hx => (Q.positive_clock x (hU hx)).le) (wLam N q)
      rw [hcoord] at h2
      exact globallySubanalyticOn_mul h1 h2
    have hf2cont : ∀ p, ContinuousOn (fun z : Plane => f2 (Fin.append p (planeCoordinates z)))
        {z | Fin.append p (planeCoordinates z) ∈ U} := by
      intro p z hz
      have hc := (Q.coordinate_analytic p z (hU hz)).continuousAt
      have hτ := Q.positive_clock _ (hU hz)
      rw [hcoord] at hc hτ
      have hp : (fun i => (Fin.append p (planeCoordinates z) : Space (a + 2)) (Fin.castAdd 2 i)) = p :=
        by funext i; simp [Fin.append_left]
      have : (fun z : Plane => f2 (Fin.append p (planeCoordinates z))) =
          fun z => |wRho N uc p| * Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1 lam := by
        funext w; simp only [hf2, Fin.append_left]
      rw [this]
      exact (continuousAt_const.mul (hc.fst.rpow_const (Or.inl hτ.ne'))).continuousWithinAt
    set QU := restrictScalarPiece Q U hU hopen hdef
    let V1 := cutRegion U f2 (fun _ => -1) (fun _ => |(q : ℝ)| * η / (KS + 1))
    let V2 := cutAbove U f2 (fun _ => |(q : ℝ)| * (KF + 1) / η)
    let V3 := cutRegion U f2 (fun _ => L) (fun _ => H)
    let V : Fin 3 → Set (Space (a + 2)) := ![V1, V2, V3]
    have hcst : ∀ c : ℝ, GloballySubanalyticOn univ (fun _ : Space a => c) := fun c =>
      GloballySubanalyticOn.const (globallySubanalytic_univ a) c
    have hVsub : ∀ i, V i ⊆ QU.region := by
      intro i; fin_cases i
      · show V1 ⊆ U; exact cutRegion_subset _ _ _ _
      · show V2 ⊆ U; exact cutAbove_subset _ _ _
      · show V3 ⊆ U; exact cutRegion_subset _ _ _ _
    have hVdef : ∀ i, GloballySubanalytic (V i) := by
      intro i; fin_cases i
      · show GloballySubanalytic V1; exact cutRegion_definable hdef hf2def (hcst _) (hcst _)
      · show GloballySubanalytic V2; exact cutAbove_definable hdef hf2def (hcst _)
      · show GloballySubanalytic V3; exact cutRegion_definable hdef hf2def (hcst _) (hcst _)
    have hVopen : ∀ i p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ V i} := by
      intro i; fin_cases i
      · intro p; show IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ V1}
        exact cutRegion_fiber_open hopen hf2cont _ _ p
      · intro p; show IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ V2}
        exact cutAbove_fiber_open hopen hf2cont _ p
      · intro p; show IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ V3}
        exact cutRegion_fiber_open hopen hf2cont _ _ p
    -- pointwise facts
    have hτpos : ∀ x ∈ U, 0 < (P.coordinate x).1 := fun x hx => P.positive_clock x (hsub (hU hx))
    have hρne : ∀ x ∈ U, wRho N uc (fun i => x (Fin.castAdd 2 i)) ≠ 0 := fun x hx =>
      mul_ne_zero (N.amplitude_nonzero x (hsub (hU hx)))
        (Real.rpow_pos_of_pos (abs_pos.mpr (hb x hx).1.ne') _).ne'
    have hf2pos : ∀ x ∈ U, 0 < f2 x := fun x hx =>
      mul_pos (abs_pos.mpr (hρne x hx)) (Real.rpow_pos_of_pos (hτpos x hx) _)
    refine hasFramedSubdivision_of_cover V hVsub hVopen hVdef ?_ (fun i => ?_)
    · intro x hx
      have hf0 := hf2pos x hx
      by_cases hs : f2 x < |(q : ℝ)| * η / (KS + 1)
      · exact mem_iUnion.mpr ⟨0, hx, by show (-1 : ℝ) < f2 x; linarith, hs⟩
      by_cases hf : |(q : ℝ)| * (KF + 1) / η < f2 x
      · exact mem_iUnion.mpr ⟨1, hx, hf⟩
      have hs' := not_lt.mp hs
      have hf' := not_lt.mp hf
      refine mem_iUnion.mpr ⟨2, hx, ?_, ?_⟩
      · show L < f2 x
        have : L < |(q : ℝ)| * η / (KS + 1) := by
          rw [hLdef]; apply div_lt_div_of_pos_left (by positivity) (by positivity); linarith
        linarith
      · show f2 x < H
        have : |(q : ℝ)| * (KF + 1) / η < H := by
          rw [hHdef, div_lt_div_iff_of_pos_right hη]; nlinarith
        linarith
    have hθF' : θ * η ≤ θF * η := mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le
    have hθS' : θ * η ≤ θS * η := mul_le_mul_of_nonneg_right (min_le_right _ _) hη.le
    fin_cases i
    · -- slow
      refine (hslow η hη hη1 uc huc V1 ((hVsub 0).trans (hU.trans hsub)) (hVopen 0) (hVdef 0)
        (fun x hx => ?_) _ rfl).mono hGS
      obtain ⟨hxU, -, hx2⟩ := hx
      obtain ⟨h1, h2, h3⟩ := hb x hxU
      refine ⟨h1, h2, lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left (by linarith) h1.le),
        fun j hj => ((hstrip x (hU hxU)).2.2.2.1 j hj).trans_le hKS', ?_⟩
      have heq : |wRho N uc (fun i => x (Fin.castAdd 2 i)) / q *
          Real.rpow (P.coordinate x).1 (wLam N q : ℝ)| = f2 x / |(q : ℝ)| := by
        have hr : |Real.rpow (P.coordinate x).1 (wLam N q : ℝ)| =
            Real.rpow (P.coordinate x).1 (wLam N q : ℝ) :=
          abs_of_pos (Real.rpow_pos_of_pos (hτpos x hxU) _)
        rw [abs_mul, abs_div, hr]
        simp only [hf2, hlamdef]; ring
      rw [heq, div_lt_iff₀ hqa]
      have h5 : η / (KS + 1) ≤ η / KS := div_le_div_of_nonneg_left hη.le hKS (by linarith)
      have hx2' : f2 x < |(q : ℝ)| * η / (KS + 1) := hx2
      have : |(q : ℝ)| * η / (KS + 1) = η / (KS + 1) * |(q : ℝ)| := by ring
      nlinarith
    · -- fast
      refine (hfast η hη hη1 uc huc V2 ((hVsub 1).trans (hU.trans hsub)) (hVopen 1) (hVdef 1)
        (fun x hx => ?_) _ rfl).mono hGF
      obtain ⟨hxU, hx2⟩ := hx
      obtain ⟨h1, h2, h3⟩ := hb x hxU
      refine ⟨h1, h2, lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left (by linarith) h1.le),
        fun j hj => ((hstrip x (hU hxU)).2.2.2.1 j hj).trans_le hKF', ?_⟩
      have hfe : (fastExp N q : ℝ) = -lam := by simp [fastExp, hl, hlamdef]
      have hτ := hτpos x hxU
      have heq : |(q : ℝ) / wRho N uc (fun i => x (Fin.castAdd 2 i)) *
          Real.rpow (P.coordinate x).1 (fastExp N q : ℝ)| = |(q : ℝ)| / f2 x := by
        rw [hfe, show Real.rpow (P.coordinate x).1 (-lam) = (Real.rpow (P.coordinate x).1 lam)⁻¹
          from Real.rpow_neg hτ.le _]
        have hr : |Real.rpow (P.coordinate x).1 lam| = Real.rpow (P.coordinate x).1 lam :=
          abs_of_pos (Real.rpow_pos_of_pos hτ _)
        rw [abs_mul, abs_div, abs_inv, hr]
        simp only [hf2]
        have : Real.rpow (P.coordinate x).1 lam ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
        have : |wRho N uc (fun i => x (Fin.castAdd 2 i))| ≠ 0 := abs_ne_zero.mpr (hρne x hxU)
        field_simp
      rw [heq, div_lt_iff₀ (hf2pos x hxU)]
      have hx2' : |(q : ℝ)| * (KF + 1) / η < f2 x := hx2
      rw [div_lt_iff₀ hη] at hx2'
      have h5 : η / (KF + 1) ≤ η / KF := div_le_div_of_nonneg_left hη.le hKF (by linarith)
      have h6 : |(q : ℝ)| < η / (KF + 1) * f2 x := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; linarith
      nlinarith [hf2pos x hxU]
    · -- comparable: a bounded cell
      refine (hFC η hη hηε Λc
        (fun p => powWindowLow lam L H |wRho N uc p|)
        (fun p => |uc p| * (powWindowLow lam L H |wRho N uc p|) ^ (-(q : ℝ)) *
          Λτ ^ (-|(q : ℝ)|)) ?_ ?_ (restrictScalarPiece QU V3 (hVsub 2) (hVopen 2) (hVdef 2))
        ((hVsub 2).trans (hU.trans hsub)) hcoord hscalar (fun x hx => ?_)).mono hGC
      · have hc : GloballySubanalyticOn univ (fun p => |wRho N uc p|) := globallySubanalyticOn_abs hρdef
        have hexp : (((1 / wLam N q : ℚ)) : ℝ) = 1 / lam := by rw [hlamdef]; push_cast; ring
        by_cases hpos : 0 < lam
        · have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_div (hcst L) hc)
            (fun p _ => div_nonneg hL0.le (abs_nonneg _)) (1 / wLam N q)
          rw [hexp] at h
          simpa only [powWindowLow, hpos, ↓reduceIte, Real.rpow_eq_pow] using h
        · have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_div (hcst H) hc)
            (fun p _ => div_nonneg (hL0.le.trans hLH) (abs_nonneg _)) (1 / wLam N q)
          rw [hexp] at h
          simpa only [powWindowLow, hpos, ↓reduceIte, Real.rpow_eq_pow] using h
      · have hc : GloballySubanalyticOn univ (fun p => |wRho N uc p|) := globallySubanalyticOn_abs hρdef
        have hexp : (((1 / wLam N q : ℚ)) : ℝ) = 1 / lam := by rw [hlamdef]; push_cast; ring
        have hτ₀ : GloballySubanalyticOn univ (fun p => powWindowLow lam L H |wRho N uc p|) := by
          by_cases hpos : 0 < lam
          · have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_div (hcst L) hc)
              (fun p _ => div_nonneg hL0.le (abs_nonneg _)) (1 / wLam N q)
            rw [hexp] at h
            simpa only [powWindowLow, hpos, ↓reduceIte, Real.rpow_eq_pow] using h
          · have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_div (hcst H) hc)
              (fun p _ => div_nonneg (hL0.le.trans hLH) (abs_nonneg _)) (1 / wLam N q)
            rw [hexp] at h
            simpa only [powWindowLow, hpos, ↓reduceIte, Real.rpow_eq_pow] using h
        have h2 := globallySubanalyticOn_rpow_rat hτ₀
          (fun p _ => powWindowLow_nonneg _ _ _ _ hL0.le (hL0.le.trans hLH) (abs_nonneg _)) (-q)
        have hq' : (((-q : ℚ)) : ℝ) = -(q : ℝ) := by push_cast; ring
        rw [hq'] at h2
        exact globallySubanalyticOn_mul (globallySubanalyticOn_mul (globallySubanalyticOn_abs huc) h2)
          (hcst _)
      · obtain ⟨hxU, hx1, hx2⟩ := hx
        obtain ⟨huc0, hb2, hb3⟩ := hb x hxU
        set p : Space a := fun i => x (Fin.castAdd 2 i)
        set c := |wRho N uc p|
        have hc0 : 0 < c := abs_pos.mpr (hρne x hxU)
        have hτ := hτpos x hxU
        have hz : 0 < (P.coordinate x).2 := N.positive_state x (hsub (hU hxU))
        have hx1' : L < c * (P.coordinate x).1 ^ lam := hx1
        have hx2' : c * (P.coordinate x).1 ^ lam < H := hx2
        obtain ⟨hw1, hw2⟩ := pow_window hlam hL0 hLH hc0 hτ hx1' hx2'
        set τ₀ := powWindowLow lam L H c
        have hτ₀pos : 0 < τ₀ := by
          simp only [τ₀, powWindowLow]
          split_ifs
          · exact Real.rpow_pos_of_pos (div_pos hL0 hc0) _
          · exact Real.rpow_pos_of_pos (div_pos (hL0.trans_le hLH) hc0) _
        have hu1 : uc p ≤ (P.coordinate x).2 * (P.coordinate x).1 ^ (q : ℝ) := hb2.le
        have hu2 : (P.coordinate x).2 * (P.coordinate x).1 ^ (q : ℝ) ≤ 2 * uc p := by
          have : uc p * (1 + θ * η) ≤ 2 * uc p := by
            calc uc p * (1 + θ * η) ≤ uc p * 2 := mul_le_mul_of_nonneg_left (by linarith) huc0.le
              _ = 2 * uc p := by ring
          exact (le_of_lt hb3).trans this
        obtain ⟨hz1, hz2⟩ := weight_window hτ₀pos hΛτ1 huc0 hz hw1 hw2 hu1 hu2
        have hucabs : |uc p| = uc p := abs_of_pos huc0
        have hz₀pos : 0 < uc p * τ₀ ^ (-(q : ℝ)) * Λτ ^ (-|(q : ℝ)|) := by
          have := Real.rpow_pos_of_pos hτ₀pos (-(q : ℝ))
          have := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hΛτ1) (-|(q : ℝ)|)
          positivity
        have hΛle : Λτ ≤ Λc := by
          rw [hΛc]; exact le_mul_of_one_le_left (by linarith) (by linarith)
        have hΛle2 : 2 * Λτ ^ (2 * |(q : ℝ)|) ≤ Λc := by
          rw [hΛc]; exact le_mul_of_one_le_right (by linarith) hΛτ1
        refine ⟨hτ₀pos, ?_, hw1, hw2.trans (mul_le_mul_of_nonneg_right hΛle hτ₀pos.le), ?_, ?_⟩
        · show 0 < |uc p| * τ₀ ^ (-(q : ℝ)) * Λτ ^ (-|(q : ℝ)|); rw [hucabs]; exact hz₀pos
        · show |uc p| * τ₀ ^ (-(q : ℝ)) * Λτ ^ (-|(q : ℝ)|) ≤ _; rw [hucabs]; exact hz1
        · show _ ≤ Λc * (|uc p| * τ₀ ^ (-(q : ℝ)) * Λτ ^ (-|(q : ℝ)|)); rw [hucabs]
          exact hz2.trans (mul_le_mul_of_nonneg_right hΛle2 hz₀pos.le)

#print axioms annulus_weightedStrip_framed

end Hilbert16.TerminalModels
