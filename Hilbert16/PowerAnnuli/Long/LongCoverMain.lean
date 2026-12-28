import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongActual
import Hilbert16.PowerAnnuli.Long.LongCover
import Hilbert16.PowerAnnuli.Long.LongFamily
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongMain
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Long.LongSystem
import Hilbert16.PowerAnnuli.Long.LongTerminal
import Hilbert16.PowerAnnuli.Long.Pending.LongAmpBound
import Hilbert16.PowerAnnuli.Long.Pending.LongCoefBound
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortCover
import Hilbert16.PowerAnnuli.Short.ShortRealized
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# The long-passage cover of annuli with time power one

Assembly of the long-passage cover: room data of the long layer specs, a
finite family of library rooms, the trim length, the trim operations and the
letters; every long subarc with bounded end coefficients and bounded state
ratio is represented by one of them.
Source: 10-terminal.tex:160-194, 386-398, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.BoxKernels Set Filter Metric
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation
open scoped Topology

theorem sgnB_cases (b : Bool) : sgnB b = 1 ∨ sgnB b = -1 := by cases b <;> simp [sgnB]

theorem sgnB_mul_self_abs (x : ℝ) : sgnB (decide (0 < x)) * x = |x| := by
  by_cases h : 0 < x
  · simp [sgnB, h, abs_of_pos h]
  · simp [sgnB, h, abs_of_nonpos (not_lt.mp h)]

set_option maxHeartbeats 4000000 in
theorem annulus_long_cover_proof (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∀ B R : ℝ, 0 < B → 1 ≤ R →
        ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ CoversClass P (LongClass N Λ₀ B R) := by
  have hK := frameExpBound_pos F
  have hroom := F.room_positive
  refine ⟨min 1 (F.room / (4 * frameExpBound F)), lt_min one_pos (by positivity), ?_⟩
  intro d a A P ε hε hη N hfit hc L0 B R hB hR
  have hε1 : ε ≤ 1 := le_trans hη (min_le_left _ _)
  have hε2 : ε ≤ F.room / (4 * frameExpBound F) := le_trans hη (min_le_right _ _)
  set S := stepDataOf N with hS
  have hRad : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hεr : ∀ j, ε * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2 := by
    intro j
    have hq := hfit.1.2 j
    have hle := le_frameExpBound F hq
    have h1 : ε * Real.exp (2 * |S.a j| + 2 * |S.β j|) ≤ ε * frameExpBound F :=
      mul_le_mul_of_nonneg_left hle hε.le
    have h2 : ε * frameExpBound F ≤ F.room / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have := (le_div_iff₀ (by positivity : 0 < 4 * frameExpBound F)).mp hε2
      linarith
    have h3 : F.room / 4 < S.radius / 2 := by
      show F.room / 4 < N.factor.radius / 2
      linarith
    linarith
  obtain ⟨M, hM⟩ := N.ordinary_bound
  have hR0 : 0 ≤ Real.log R := Real.log_nonneg hR
  -- room data of the long layer specs
  set β : Fin N.profiles.count → ℝ := fun j => (N.profiles.statePower j : ℝ) with hβ
  set e : ℝ := (N.statePower : ℝ) - 1 with he
  set Kβ : ℝ := 1 + ∑ j, Real.exp (|β j| * (Real.log R + 2)) with hKβ
  have hKβj : ∀ j, Real.exp (|β j| * (Real.log R + 2)) ≤ Kβ := by
    intro j
    have := Finset.single_le_sum (f := fun j => Real.exp (|β j| * (Real.log R + 2)))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    simp only [hKβ]; linarith
  have hKβ1 : 1 ≤ Kβ := by
    have : 0 ≤ ∑ j, Real.exp (|β j| * (Real.log R + 2)) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    simp only [hKβ]; linarith
  have hR₀ := N.factor.radius_positive
  set ρ : ℝ := N.factor.radius / (8 * Kβ) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρle : ρ ≤ N.factor.radius := by
    rw [hρdef, div_le_iff₀ (by positivity)]; nlinarith
  let W : LongRoom N.profiles.count N.factor.ordinaryCount :=
    { F := N.factor.field
      R₀ := N.factor.radius
      R₀_pos := hR₀
      ordSet := S.ordSet
      room := S.room
      aq := N.profiles.clockPower
      e := e
      β := β
      εc := ε
      M := M
      Y := Real.log R
      Z := Real.log R + 2
      ρs := 1 / 2
      ρp := ρ
      ρm := ρ
      ρs_pos := by norm_num
      ρs_le := le_rfl
      ρp_pos := hρ
      ρp_le := hρle
      ρm_pos := hρ
      Z_ge := le_rfl
      hε := fun j => by
        have h1 := hεr j
        have h2 : Real.exp (2 * |β j|) ≤ Real.exp (2 * |S.a j| + 2 * |S.β j|) :=
          Real.exp_le_exp.mpr (by
            have h1 := abs_nonneg (S.a j)
            have h2 : S.β j = β j := rfl
            rw [h2]; linarith)
        have h3 := mul_le_mul_of_nonneg_left h2 hε.le
        show ε * Real.exp (2 * |β j|) < N.factor.radius / 2
        exact lt_of_le_of_lt h3 h1
      hsmall := fun j => by
        have h1 := hKβj j
        have h2 : (2 * ρ + ρ) * Real.exp (|β j| * (Real.log R + 2)) ≤ 3 * ρ * Kβ := by
          nlinarith [Real.exp_pos (|β j| * (Real.log R + 2))]
        have h3 : 3 * ρ * Kβ = 3 / 8 * N.factor.radius := by
          rw [hρdef]; field_simp
        show (2 * ρ + ρ) * Real.exp (|β j| * (Real.log R + 2)) < N.factor.radius / 2
        linarith }
  have hW : LongFit N W := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨Fm⟩ := exists_longFamily W
  -- uniform constants of the family
  obtain ⟨amp0, hamp0, hamp⟩ := exists_pos_lower
    (fun x : Fin Fm.count × Bool => (Fm.M x.1 x.2).amp) (fun x => (Fm.M x.1 x.2).amp_pos)
  obtain ⟨thr0, hthr⟩ := exists_upper (fun x : Fin Fm.count × Bool => (Fm.M x.1 x.2).thr)
  obtain ⟨κ0, hκ0, hκ0j⟩ := exists_pos_lower
    (fun j : Fin N.profiles.count =>
      if N.profiles.clockPower j = 0 then 1 else |(N.profiles.clockPower j : ℝ)|)
    (fun j => by
      split_ifs with h
      · norm_num
      · exact abs_pos.mpr (by exact_mod_cast h))
  set κ : ℝ := min 1 κ0 with hκdef
  have hκ : 0 < κ := lt_min one_pos hκ0
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκj : ∀ j, N.profiles.clockPower j ≠ 0 → κ ≤ |(N.profiles.clockPower j : ℝ)| := by
    intro j hj
    have := hκ0j j
    simp only [hj, if_false] at this
    exact le_trans (min_le_right _ _) this
  set Cmax : ℝ := (B + ε) * Real.exp ((|e| + ∑ j, |β j|) * Real.log R) with hCmax
  have hCmax0 : 0 ≤ Cmax := by positivity
  set Δ : ℝ := (Cmax / amp0 + 1) / κ with hΔdef
  have hΔ : 0 < Δ := by positivity
  have hampΔ : Cmax * Real.exp (-(κ * Δ)) < amp0 := by
    have hκΔ : κ * Δ = Cmax / amp0 + 1 := by rw [hΔdef]; field_simp
    have h1 : Cmax / amp0 + 1 + 1 ≤ Real.exp (κ * Δ) := by
      rw [hκΔ]; exact Real.add_one_le_exp _
    have h2 : Cmax < amp0 * Real.exp (κ * Δ) := by
      have : Cmax = amp0 * (Cmax / amp0) := by field_simp
      rw [this]
      have := mul_lt_mul_of_pos_left (show Cmax / amp0 < Real.exp (κ * Δ) by linarith) hamp0
      linarith
    rw [Real.exp_neg]
    rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  set D : ℝ := (lmDen N.profiles.clockPower : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact_mod_cast lmDen_pos N.profiles.clockPower
  set Λ₀ : ℝ := 2 * Δ + D * max thr0 0 + 1 with hΛ₀
  have hΛ₀pos : 0 < Λ₀ := by
    have : 0 ≤ D * max thr0 0 := mul_nonneg hD.le (le_max_right _ _)
    linarith
  refine ⟨Λ₀, hΛ₀pos, ?_⟩
  -- trim operations
  set B₁ : ℝ := B * Real.exp (2 * |e| * Real.log R) with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  obtain ⟨n, hn, hΔn, hsmall⟩ := exists_step_count hΔ
    (by have := S.field.bound_positive; positivity :
      0 ≤ B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound)
  have hBn : Δ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2 := by
    have : Δ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound =
        Δ / n * (B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound) := by ring
    rw [this]; exact hsmall
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hΔn1 : Δ / n ≤ 1 := by rw [div_le_one hnR]; exact hΔn
  have hKc := S.isCompact_boundSet (Λ := Δ) (B := B) (M := M) hn hΔn hBn hεr n
  have hKsub := S.boundSet_sub_opDom (Λ := Δ) (B := B) (M := M) hn hΔn hBn hεr
  obtain ⟨nb, cb, ρb, hρb, h2ρb, hcov⟩ := exists_dom_ball_cover hKc (S.opDom_open n) hKsub
  set op : Fin nb → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount) :=
    fun b => opOn (S.logValue n) (S.logValue_analytic n) (cb b) (ρb b) (hρb b) (h2ρb b) with hop
  have hopv : ∀ b, ∀ w ∈ ball (op b).center (op b).radius, w ∈ S.opDom n ∧
      (op b).value w = S.total n (StepData.startStep n w) := fun b w hw =>
    ⟨h2ρb b (ball_subset_ball (by show ρb b ≤ 2 * ρb b; linarith [hρb b]) hw), rfl⟩
  set G : Fin Fm.count → Bool → Fin nb → Fin nb →
      LongLetterData N.profiles.count N.factor.ordinaryCount :=
    fun q σ bF bB => ⟨W, sgnB σ, Δ, op bF, op bB, Fm.c q, Fm.hc q, Fm.M q σ⟩ with hG
  refine ⟨((Finset.univ : Finset (Fin L0.count × Fin L0.count × Fin Fm.count × Bool × Fin nb ×
    Fin nb)).toList.map fun x => annLongLetter L0 x.1 x.2.1 N
      (G x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) (sgnB_sq x.2.2.2.1)
      (Fm.thr_pos x.2.2.1 x.2.2.2.1) (Fm.lib x.2.2.1 x.2.2.2.1)), ?_⟩
  intro V curve start finish hs hcl
  obtain ⟨hlen, hbs, hbf, hr1, hr2⟩ := hcl
  have hV := hs.degree
  have hreg := hs.admissible
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hs.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hs.ordered.le
  set p := A.parameter V with hp
  set lTs := Real.log (clockAt P V (curve start)) with hlTs
  set lTf := Real.log (clockAt P V (curve finish)) with hlTf
  set lus := Real.log (stateAt P V (curve start)) with hlus
  have hE := long_coef_bound hε1 N hc V curve start finish hs hR hbs hbf hr1 hr2
  -- admitted step parameters at every point
  have hpt : ∀ t ∈ Icc start finish, ∀ ℓ : ℝ, |ℓ| = Δ / n →
      pointStep N V ℓ (curve t) ∈ S.params := by
    intro t ht ℓ hℓ
    refine pointStep_params_of_bound N V (B₁ := B₁) (M := M) (curve t) (hreg t ht) hM
      (hE t ht).2 (by rw [hℓ]; exact hΔn1) (by rw [hℓ]; exact hBn) hεr
  -- orientation
  set σb : Bool := decide (0 < lTf - lTs) with hσb
  set σ : ℝ := sgnB σb with hσdef
  have hσl : σ * (lTf - lTs) = |lTf - lTs| := sgnB_mul_self_abs _
  have hσ2 : σ * σ = 1 := sgnB_sq σb
  have hσc : σ = 1 ∨ σ = -1 := sgnB_cases σb
  have hσΔ : |σ * Δ| = Δ := by
    rcases hσc with h | h <;> rw [h] <;> simp [abs_of_pos hΔ]
  have hσ0 : σ ≠ 0 := by rcases hσc with h | h <;> rw [h] <;> norm_num
  -- the oriented logarithmic clock and the trim times
  set τf : ℝ → ℝ := fun s => clockAt P V (curve s) with hτf
  have hd : ∀ s ∈ Icc start finish, HasDerivAt (fun s => σ * Real.log (τf s))
      (σ * (P.clockVelocity (Fin.append p (planeCoordinates (curve s))) / τf s)) s ∧
      σ * (P.clockVelocity (Fin.append p (planeCoordinates (curve s))) / τf s) ≠ 0 := by
    intro s hs'
    obtain ⟨hτd, hcv, -⟩ := unit_clock_dynamics N hc V hV curve s (hs.solution s) (hreg s hs')
    exact ⟨hτd.const_mul σ, mul_ne_zero hσ0 hcv⟩
  have hcθ : ContinuousOn (fun s => σ * Real.log (τf s)) (Icc start finish) := fun s hs' =>
    (hd s hs').1.continuousAt.continuousWithinAt
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc (v := fun _ => (0 : ℝ)) (G := fun _ => 0)
    hs.ordered (fun s hs' => (hd s hs').1) (fun s hs' => (hd s hs').2)
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))
  have hgap : σ * Real.log (τf start) + 2 * Δ < σ * Real.log (τf finish) := by
    have h1 : Λ₀ ≤ |lTf - lTs| := hlen
    have h2 : 0 ≤ D * max thr0 0 := mul_nonneg hD.le (le_max_right _ _)
    have h3 : σ * lTf - σ * lTs = |lTf - lTs| := by rw [← hσl]; ring
    show σ * lTs + 2 * Δ < σ * lTf
    linarith
  obtain ⟨t₁, t₂, ht₁, ht₂, hθ₁, hθ₂, hne₁, hne₁₂, hne₂⟩ :=
    exists_trim_times hs.ordered hcθ hmono hgap hΔ
  have hl₁ : Real.log (clockAt P V (curve t₁)) = lTs + σ * Δ := by
    have h' : σ * Real.log (τf t₁) = σ * Real.log (τf start) + Δ := hθ₁
    linear_combination σ * h' - (Real.log (τf t₁) - Real.log (τf start)) * hσ2
  have hl₂ : Real.log (clockAt P V (curve t₂)) = lTf - σ * Δ := by
    have h' : σ * Real.log (τf t₂) = σ * Real.log (τf finish) - Δ := hθ₂
    linear_combination σ * h' - (Real.log (τf t₂) - Real.log (τf finish)) * hσ2
  have hst₁ : start < t₁ := lt_of_le_of_ne ht₁.1 hne₁
  have ht₂f : t₂ < finish := lt_of_le_of_ne ht₂.2 (Ne.symm hne₂)
  -- forward trim
  have hratF : (Real.log (clockAt P V (curve t₁)) - lTs) / n = σ * Δ / n := by rw [hl₁]; ring
  obtain ⟨hseqF, hvalF⟩ := actual_total N hc V curve start t₁ (Hilbert16.PowerAnnuli.ScalarSubarc.restrict hs hst₁ le_rfl ht₁.2) n hn
    (fun t ht => by
      rw [hratF]
      exact hpt t ⟨ht.1, le_trans ht.2 ht₁.2⟩ _ (by rw [abs_div, hσΔ, Nat.abs_cast]))
  set wF := clockPar (coefAt N V (curve start)) (Real.exp (σ * Δ)) (profAt N V (curve start))
    (N.factor.ordinary p) with hwFdef
  have hstF : StepData.startStep n wF = pointStep N V
      ((Real.log (clockAt P V (curve t₁)) - lTs) / n) (curve start) := by
    rw [hwFdef, startStep_clockPar, Real.log_exp, hratF]; rfl
  have hlogF : S.total n (StepData.startStep n wF) =
      Real.log (stateAt P V (curve t₁)) - lus := by
    rw [hstF]
    have hUs : 0 < stateAt P V (curve start) := N.positive_state _ (hreg start hst)
    have hU1 : 0 < stateAt P V (curve t₁) := N.positive_state _ (hreg t₁ ht₁)
    rw [← exp_log_ratio hUs hU1] at hvalF
    exact Real.exp_injective hvalF
  have hbase : ∀ (z : Plane) (c : ℝ), z = curve start ∨ z = curve finish →
      |coefAt N V z| ≤ B → |Real.log c| ≤ Δ → 0 < c →
      clockPar (coefAt N V z) c (profAt N V z) (N.factor.ordinary p) ∈ S.baseBox Δ B ε M := by
    intro z c hz hcz hc hc0
    have hzr : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region := by
      rcases hz with rfl | rfl
      · exact hreg start hst
      · exact hreg finish hfi
    refine ⟨by simpa using hcz, ?_, ?_, fun j => ?_, ?_, ?_⟩
    · simp only [cpRatio_clockPar]
      rw [← Real.exp_log hc0]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hc).1])
    · simp only [cpRatio_clockPar]
      rw [← Real.exp_log hc0]; exact Real.exp_le_exp.mpr (abs_le.mp hc).2
    · simp only [cpStart_clockPar]; exact (profAt_abs_lt N V z hzr j).le
    · simp only [cpOrd_clockPar]
      exact subset_closure ⟨_, hzr, by rw [append_castAdd_param]⟩
    · simp only [cpOrd_clockPar]
      have := hM _ hzr
      rwa [append_castAdd_param] at this
  have hwF : wF ∈ S.boundSet n Δ B B₁ ε M n := by
    refine mem_boundSet_of S (hbase _ _ (Or.inl rfl) hbs (by rw [Real.log_exp, hσΔ])
      (Real.exp_pos _)) (fun i hi => ?_) n le_rfl
    rw [hstF]
    obtain ⟨t, ht, heq⟩ := hseqF i hi.le
    rw [heq]
    have ht' : t ∈ Icc start finish := ⟨ht.1, le_trans ht.2 ht₁.2⟩
    exact ⟨by rw [cpInc_pointStep]; exact (hE t ht').2, fun j => by
      rw [cpStart_pointStep]; exact (profAt_abs_lt N V _ (hreg t ht') j).le⟩
  obtain ⟨bF, hbF⟩ := hcov _ hwF
  -- backward trim
  have hratB : (Real.log (clockAt P V (curve t₂)) - lTf) / n = -(σ * Δ) / n := by rw [hl₂]; ring
  obtain ⟨hseqB, hvalB⟩ := actual_total_end N hc V curve t₂ finish
    (Hilbert16.PowerAnnuli.ScalarSubarc.restrict hs ht₂f ht₂.1 le_rfl) n hn
    (fun t ht => by
      rw [hratB]
      exact hpt t ⟨le_trans ht₂.1 ht.1, ht.2⟩ _ (by rw [abs_div, abs_neg, hσΔ, Nat.abs_cast]))
  set wB := clockPar (coefAt N V (curve finish)) (Real.exp (-(σ * Δ))) (profAt N V (curve finish))
    (N.factor.ordinary p) with hwBdef
  have hstB : StepData.startStep n wB = pointStep N V
      ((Real.log (clockAt P V (curve t₂)) - lTf) / n) (curve finish) := by
    rw [hwBdef, startStep_clockPar, Real.log_exp, hratB]; rfl
  have hwB : wB ∈ S.boundSet n Δ B B₁ ε M n := by
    refine mem_boundSet_of S (hbase _ _ (Or.inr rfl) hbf (by rw [Real.log_exp, abs_neg, hσΔ])
      (Real.exp_pos _)) (fun i hi => ?_) n le_rfl
    rw [hstB]
    obtain ⟨t, ht, heq⟩ := hseqB i hi.le
    rw [heq]
    have ht' : t ∈ Icc start finish := ⟨le_trans ht₂.1 ht.1, ht.2⟩
    exact ⟨by rw [cpInc_pointStep]; exact (hE t ht').2, fun j => by
      rw [cpStart_pointStep]; exact (profAt_abs_lt N V _ (hreg t ht') j).le⟩
  obtain ⟨bB, hbB⟩ := hcov _ hwB
  -- the realized center
  set y₁ := Real.log (stateAt P V (curve t₁)) - lus with hy₁
  set cR : ℝ × Space N.factor.ordinaryCount × Space N.profiles.count :=
    (y₁, N.factor.ordinary p, lmConst N.profiles.clockPower β
      (fun j => N.profiles.coefficient j p) lus) with hcR
  have hcRm : cR ∈ W.centerSet := by
    refine ⟨(hE t₁ ht₁).1, ?_, ?_, fun j => ?_⟩
    · exact subset_closure ⟨_, hreg start hst, by rw [append_castAdd_param]⟩
    · have := hM _ (hreg start hst)
      rwa [append_castAdd_param] at this
    · rcases lmConst_actual N V (curve start) (curve t₁) (hreg start hst) (hreg t₁ ht₁) j with
        h | ⟨-, h0⟩
      · exact h.le
      · show |lmConst N.profiles.clockPower β (fun j => N.profiles.coefficient j p) lus j| *
          Real.exp (β j * y₁) ≤ ε
        rw [h0, abs_zero, zero_mul]; exact hε.le
  obtain ⟨q, hq⟩ := Fm.cover cR hcRm
  -- the letter
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) (hreg start hst)
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) (hreg finish hfi)
  set Gx := G q σb bF bB with hGx
  refine ⟨annLongLetter L0 i j N Gx (sgnB_sq σb) (Fm.thr_pos q σb) (Fm.lib q σb), ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨(i, j, q, σb, bF, bB), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  set x := Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) with hx
  have hTL := rdClockL_ann L0 N V hV i (curve start) (curve finish) (hreg start hst) hi
  have hUL := rdStateL_ann L0 N V hV i (curve start) (curve finish) (hreg start hst) hi
  have hTR := rdClockR_ann L0 N V hV j (curve start) (curve finish) (hreg finish hfi) hj
  have hUR := rdStateR_ann L0 N V hV j (curve start) (curve finish) (hreg finish hfi) hj
  have hargsF : Gx.argsF L0 i x = wF := by
    simp only [LongLetterData.argsF, LongLetterData.lgL, LongLetterData.lvL, hx, rdB_ann, rdC_ann, rdO_ann]
    rw [hTL, hUL]
    exact LongLetterData.trimRaw_actual N Gx hW V (curve start) (hreg start hst) _
  have hargsB : Gx.argsB L0 j x = wB := by
    simp only [LongLetterData.argsB, LongLetterData.lgR, LongLetterData.lvR, hx, rdB_ann, rdC_ann, rdO_ann]
    rw [hTR, hUR]
    exact LongLetterData.trimRaw_actual N Gx hW V (curve finish) (hreg finish hfi) _
  have hopF : Gx.opF.value (Gx.argsF L0 i x) = y₁ := by
    rw [hargsF]; exact hlogF
  have hkargs : Gx.kargs L0 i j x = longPoint (W.layerAt σ (Fm.c q) (Fm.hc q)) W.aq W.e W.β
      (lmDen W.aq) σ (N.amplitude p) (fun j => N.profiles.coefficient j p) (N.factor.ordinary p)
      (lTs + σ * Δ) (lTf - σ * Δ) lus y₁ := by
    simp only [LongLetterData.kargs, LongLetterData.kargRaw]
    rw [hopF]
    simp only [hx, LongLetterData.lgL, LongLetterData.lvL, LongLetterData.lgR, rdB_ann, rdC_ann, rdO_ann]
    rw [hTL, hUL, hTR]
  have hampb := fun i' => long_amp_bound N V (curve start) (curve finish) (hreg start hst)
    (hreg finish hfi) hε.le hσc hR hΔ.le hκ hκ1 hκj hbs hbf
    (by
      have h := (hE finish hfi).1
      exact h)
    (l₁ := lTs + σ * Δ) (l₂ := lTf - σ * Δ) rfl rfl i'
  have hamp' : amp0 ≤ (Fm.M q σb).amp := hamp (q, σb)
  have hdomK : Gx.kargs L0 i j x ∈ Gx.M.domain := by
    rw [hkargs]
    refine longPoint_mem_domain _ (Fm.M q σb) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · have h1 : Λ₀ ≤ |lTf - lTs| := hlen
      have h2 : σ * ((lTf - σ * Δ) - (lTs + σ * Δ)) = |lTf - lTs| - 2 * Δ := by
        rw [← hσl]; linear_combination (-(2 * Δ)) * hσ2
      rw [h2, lt_div_iff₀ hD]
      have h3 := hthr (q, σb)
      have h4 : (Fm.M q σb).thr ≤ max thr0 0 := le_trans h3 (le_max_left _ _)
      have h5 : (Fm.M q σb).thr * D ≤ max thr0 0 * D := mul_le_mul_of_nonneg_right h4 hD.le
      nlinarith
    · refine (pi_norm_lt_iff (Fm.M q σb).amp_pos).mpr fun i' => ?_
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_lt (hampb i').1 (lt_of_lt_of_le hampΔ hamp')
    · refine (pi_norm_lt_iff (Fm.M q σb).amp_pos).mpr fun i' => ?_
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_lt (hampb i').2 (lt_of_lt_of_le hampΔ hamp')
    · exact (hq σb).1
    · exact (hq σb).2
  have hb : x ∈ Gx.longBase L0 i j := by
    refine ⟨⟨⟨(chartSet_ann_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hdomK⟩
    · rw [hTL]; exact P.positive_clock _ (hreg start hst)
    · rw [hUL]; exact N.positive_state _ (hreg start hst)
    · rw [hTR]; exact P.positive_clock _ (hreg finish hfi)
    · rw [hUR]; exact N.positive_state _ (hreg finish hfi)
    · show Gx.argsF L0 i x ∈ ball (op bF).center (op bF).radius
      rw [hargsF]; exact hbF
    · show Gx.argsB L0 j x ∈ ball (op bB).center (op bB).radius
      rw [hargsB]; exact hbB
  exact LongLetterData.long_terminal_subarc L0 i j hc Gx hW (sgnB_sq σb) hΔ hn (hopv bF) (hopv bB)
    (Fm.thr_pos q σb) (Fm.lib q σb) V curve start finish hs hb
    (fun t ht => hpt t ht _ (by rw [abs_of_pos (div_pos hΔ hnR)]))

end Hilbert16.PowerAnnuli
