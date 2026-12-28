import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BaseLayer.BaseRoom
import Hilbert16.BoxKernels.PowerNozero.Catalog
import Hilbert16.BoxKernels.PowerNozero.CatalogParts
import Hilbert16.BoxKernels.PowerNozero.ClockActual
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.PowerNozero.SpecCover
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.ZeroNozero.LogActual
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.BoxKernels.ZeroNozero.LogSet
import Hilbert16.BoxKernels.ZeroNozero.ZCatalogFacts
import Hilbert16.BoxKernels.ZeroNozero.ZFamily
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
import Hilbert16.BoxKernels.ZeroNozero.ZLongPres
import Hilbert16.BoxKernels.ZeroNozero.ZLongSubarc
import Hilbert16.BoxKernels.ZeroNozero.ZLongSys
import Hilbert16.BoxKernels.ZeroNozero.ZMainPath
import Hilbert16.BoxKernels.ZeroNozero.ZShortPres
import Hilbert16.BoxKernels.ZeroNozero.ZShortSubarc
import Hilbert16.BoxKernels.ZeroNozero.ZShortSys
import Hilbert16.BoxKernels.ZeroNozero.ZSpecCover
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.CatalogPack
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The finite terminal catalog of a nozero box with zero time exponent

The letters are: for every pair of literal charts and every operation ball
of the logarithmic-clock transfer, a short letter; and for every pair of
charts, both orientations, every small-base library room of the finite
family and every pair of operation balls, a long trimmed one-rate letter.
The trim length is fixed by the smallest library amplitude, the short-long
threshold by the largest library threshold. Every actual subarc is
represented by one of them.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

variable (N : TerminalBoxForm P ε) (hlam : N.clockPower = 0) {m : ℝ} (hm : 0 < m)
  (center : Space a → ℝ)
  (hcen : ∀ x ∈ P.region,
      |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
      m ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
  (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)

include hlam hm hcen in
/-- Subarcs of bounded logarithmic length are represented by short letters. -/
theorem zshort_cover (C : LogFlowData N.profiles.count N.factor.ordinaryCount)
    (hCf : C.field = N.factor.field) (hCρ : C.ρ = boxρ N) (Λ : ℝ)
    (hK : logSet N (2 * ε / m) Λ ⊆ C.inputsM) {nops : ℕ}
    (op : Fin nops → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1))
    (hopv : ∀ b, (op b).value = C.transferM)
    (hcov : ∀ y ∈ logSet N (2 * ε / m) Λ, ∃ b, y ∈ ball (op b).center (op b).radius)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hshort : |Real.log (chartAlong P V curve finish).1 -
      Real.log (chartAlong P V curve start).1| ≤ Λ) :
    ∃ i j b, Nonempty (TerminalSubarc (zShortLetter L0 i j N C (op b)) V curve start finish) := by
  have hV := h.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hreg : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region := h.admissible
  have hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s :=
    fun s _ => h.solution s
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) (hreg start hst)
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) (hreg finish hfi)
  have hargs := zShortArgs_actual L0 i j N V hV curve (hreg start hst) (hreg finish hfi) hi hj
  have hmem := actual_mem_logSet N hlam V hV curve start finish hγ hreg hm center hcen hst hfi
    h.ordered.ne Λ hshort
  rw [← hargs] at hmem
  obtain ⟨b, hb⟩ := hcov _ hmem
  refine ⟨i, j, b, ?_⟩
  have hτL := rdClockL_letter L0 N V i (curve start) (curve finish) hV (hreg start hst) hi
  have hτR := rdClockR_letter L0 N V j (curve start) (curve finish) hV (hreg finish hfi) hj
  have hbase : Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      zShortBase L0 i j N.profiles.clockPower C (op b) := by
    refine ⟨⟨(chartSet_letter_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_⟩, hb, hK hmem⟩
    · rw [hτL]; exact P.positive_clock _ (hreg start hst)
    · rw [hτR]; exact P.positive_clock _ (hreg finish hfi)
  have hρ : ∀ jj, C.ρ jj = (N.profiles.clockPower jj : ℝ) := fun jj => by rw [hCρ]; rfl
  exact zshort_terminal_subarc L0 i j N hlam C hCf hρ (op b) (hopv b) V hV curve start finish h
    hbase

/-- The long letter data of an orientation, a library room and two operations. -/
def zLongDataOf (C : LogFlowData N.profiles.count N.factor.ordinaryCount) (Δ : ℝ) {nops : ℕ}
    (op : Fin nops → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1))
    (LF : ZLongFamily N) (σb : Bool) (q : Fin LF.count) (bF bB : Fin nops) :
    ZLongData N.profiles.count N.factor.ordinaryCount where
  ρ := N.profiles.clockPower
  σ := sgnB σb
  Δ := Δ
  D := monoDen N
  C := C
  opF := op bF
  opB := op bB
  L := LF.L q
  M := LF.M q

/-- A decaying profile after a trim, at the left end. -/
theorem leftAmp0_trim (σ Δ : ℝ) (p : Space a) {τ : ℝ} (hτ : 0 < τ) (hσ : σ * σ = 1)
    (jj : Fin N.profiles.count) :
    |leftAmp0 N σ p (Real.exp (Real.log τ + σ * Δ)) jj| ≤
      |N.profiles.value p τ 1 jj| * Real.exp (-(|(N.profiles.clockPower jj : ℝ)| * Δ)) := by
  simp only [leftAmp0]
  split_ifs with hneg
  · rw [profiles_rpow_form, profiles_rpow_form]
    exact (mono_trim_left hτ hσ hneg).le
  · rw [abs_zero]; positivity

theorem rightAmp0_trim (σ Δ : ℝ) (p : Space a) {τ : ℝ} (hτ : 0 < τ) (hσ : σ * σ = 1)
    (jj : Fin N.profiles.count) :
    |rightAmp0 N σ p (Real.exp (Real.log τ - σ * Δ)) jj| ≤
      |N.profiles.value p τ 1 jj| * Real.exp (-(|(N.profiles.clockPower jj : ℝ)| * Δ)) := by
  simp only [rightAmp0]
  split_ifs with hneg
  · rw [abs_zero]; positivity
  · rw [profiles_rpow_form, profiles_rpow_form]
    exact (mono_trim_right hτ hσ hneg).le

include hlam hm hcen in
/-- Subarcs of large logarithmic length are represented by long letters. -/
theorem zlong_cover (C : LogFlowData N.profiles.count N.factor.ordinaryCount)
    (hCf : C.field = N.factor.field) (hCρ : C.ρ = boxρ N)
    (hε' : 0 < ε) (Δ Θ Λ : ℝ) (hΔ : 0 < Δ) (hΘ : 0 ≤ Θ)
    (hΛ : Λ = 2 * Δ + (monoDen N : ℝ) * Θ + 1)
    (hK : logSet N (2 * ε / m) Λ ⊆ C.inputsM) {nops : ℕ}
    (op : Fin nops → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1))
    (hopv : ∀ b, (op b).value = C.transferM)
    (hcov : ∀ y ∈ logSet N (2 * ε / m) Λ, ∃ b, y ∈ ball (op b).center (op b).radius)
    (LF : ZLongFamily N) (hβ : 2 * ε / m ≤ zβ N)
    {ρm : ℝ} (hρm : ∀ jj, ρm ≤ |(N.profiles.clockPower jj : ℝ)|)
    (hamp : ∀ q, ε * Real.exp (-(ρm * Δ)) < (LF.M q).amp)
    (hthr : ∀ q, (LF.M q).thr ≤ Θ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hlong : Λ < |Real.log (chartAlong P V curve finish).1 -
      Real.log (chartAlong P V curve start).1|) :
    ∃ i j σb q bF bB, Nonempty (TerminalSubarc (zLongLetter L0 i j N
      (zLongDataOf N C Δ op LF σb q bF bB) (LF.thr_pos q) (LF.lib q)) V curve start finish) := by
  set p := A.parameter V with hp
  have hV := h.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hreg : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region := h.admissible
  have hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s :=
    fun s _ => h.solution s
  set τf : ℝ → ℝ := fun s => (chartAlong P V curve s).1 with hτf
  set zf : ℝ → ℝ := fun s => (chartAlong P V curve s).2 with hzf
  have hτpos : ∀ s ∈ Icc start finish, 0 < τf s := fun s hs => P.positive_clock _ (hreg s hs)
  set lL := Real.log (τf start) with hlL
  set lR := Real.log (τf finish) with hlR
  set D : ℝ := (monoDen N : ℝ) with hD
  have hDpos : 0 < D := by rw [hD]; exact_mod_cast monoDen_pos N
  have hDΘ : 0 ≤ D * Θ := by positivity
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith
  have hdiff : 2 * Δ + D * Θ < |lR - lL| := by
    have := hlong; rw [hΛ] at this; linarith
  have hcen' : ∀ s ∈ Icc start finish, |(chartAlong P V curve s).2 - center p| < ε ∧
      m ≤ |N.factor.value p (N.profiles.value p (chartAlong P V curve s).1 1)
        (chartAlong P V curve s).2| := by
    intro s hs
    have h := hcen _ (hreg s hs)
    rw [append_castAdd_param] at h
    exact h
  have hzdiff : ∀ s₁ ∈ Icc start finish, ∀ s₂ ∈ Icc start finish, |zf s₂ - zf s₁| < 2 * ε := by
    intro s₁ h₁ s₂ h₂
    have a1 := (hcen' s₁ h₁).1
    have a2 := (hcen' s₂ h₂).1
    calc |zf s₂ - zf s₁| ≤ |zf s₂ - center p| + |center p - zf s₁| := abs_sub_le _ _ _
      _ < ε + ε := by rw [abs_sub_comm (center p)]; exact add_lt_add a2 a1
      _ = 2 * ε := by ring
  -- orientation
  set σb : Bool := decide (lL < lR) with hσb
  set σ : ℝ := sgnB σb with hσdef
  have hσσ : σ * σ = 1 := sgnB_sq σb
  have hσ0 : σ ≠ 0 := by intro h0; rw [h0] at hσσ; simp at hσσ
  have hσabs : |σ| = 1 := by
    have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσσ, abs_one]
    nlinarith [abs_nonneg σ]
  have hσL : σ * (lR - lL) = |lR - lL| := by
    by_cases hlt : lL < lR
    · have : σ = 1 := by simp [hσdef, hσb, sgnB, hlt]
      rw [this, one_mul, abs_of_pos (by linarith)]
    · have : σ = -1 := by simp [hσdef, hσb, sgnB, hlt]
      rw [this, abs_of_nonpos (by linarith)]; ring
  obtain ⟨hcθ, hmono⟩ := path_log_clock N σ hσ0 V hV curve start finish h.ordered hγ hreg
  have hgap : σ * Real.log (chartAlong P V curve start).1 + 2 * Δ <
      σ * Real.log (chartAlong P V curve finish).1 := by
    have : σ * lR - σ * lL = |lR - lL| := by rw [← mul_sub]; exact hσL
    show σ * lL + 2 * Δ < σ * lR
    linarith
  obtain ⟨t₁, t₂, ht₁, ht₂, hθ₁, hθ₂, hne₁, hne₁₂, hne₂⟩ :=
    exists_trim_times h.ordered hcθ hmono hgap hΔ
  have hl₁ : Real.log (τf t₁) = lL + σ * Δ := by
    have h' : σ * Real.log (τf t₁) = σ * lL + Δ := hθ₁
    linear_combination σ * h' - (Real.log (τf t₁) - lL) * hσσ
  have hl₂ : Real.log (τf t₂) = lR + -(σ * Δ) := by
    have h' : σ * Real.log (τf t₂) = σ * lR - Δ := hθ₂
    linear_combination σ * h' - (Real.log (τf t₂) - lR) * hσσ
  have hτ₁ : τf t₁ = Real.exp (lL + σ * Δ) := by rw [← hl₁, Real.exp_log (hτpos t₁ ht₁)]
  have hτ₂ : τf t₂ = Real.exp (lR - σ * Δ) := by
    rw [← sub_eq_add_neg] at hl₂; rw [← hl₂, Real.exp_log (hτpos t₂ ht₂)]
  have hσΔ : |σ * Δ| ≤ Λ := by
    rw [abs_mul, hσabs, one_mul, abs_of_pos hΔ, hΛ]; linarith
  -- the three trim tuples
  have hmemF := actual_mem_logSet N hlam V hV curve start finish hγ hreg hm center hcen hst ht₁
    hne₁ Λ (by
      rw [show Real.log (chartAlong P V curve t₁).1 - Real.log (chartAlong P V curve start).1
        = σ * Δ by rw [show (chartAlong P V curve t₁).1 = τf t₁ from rfl, hl₁]; ring]
      exact hσΔ)
  have hmemB := actual_mem_logSet N hlam V hV curve start finish hγ hreg hm center hcen hfi ht₂
    hne₂ Λ (by
      rw [show Real.log (chartAlong P V curve t₂).1 - Real.log (chartAlong P V curve finish).1
        = -(σ * Δ) by rw [show (chartAlong P V curve t₂).1 = τf t₂ from rfl, hl₂]; ring]
      rw [abs_neg]; exact hσΔ)
  have hmemR := actual_mem_logSet N hlam V hV curve start finish hγ hreg hm center hcen ht₂ hfi
    (Ne.symm hne₂) Λ (by
      rw [show Real.log (chartAlong P V curve finish).1 - Real.log (chartAlong P V curve t₂).1
        = σ * Δ by rw [show (chartAlong P V curve t₂).1 = τf t₂ from rfl, hl₂]; ring]
      exact hσΔ)
  obtain ⟨bF, hbF⟩ := hcov _ hmemF
  obtain ⟨bB, hbB⟩ := hcov _ hmemB
  have hBpos : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hreg start hst)
    rwa [append_castAdd_param] at this
  -- the prefactors of the main passage are small
  have hb1 : |N.amplitude p * (Real.log (τf t₂) - Real.log (τf t₁))| ≤ zβ N := by
    have hinc := log_increment_le N hlam V hV curve start finish hγ hreg
      (fun s hs => (hcen' s hs).2) ht₁ ht₂ hne₁₂
    have hz := hzdiff t₁ ht₁ t₂ ht₂
    have : |N.amplitude p * (Real.log (τf t₂) - Real.log (τf t₁))| ≤ 2 * ε / m := by
      rw [le_div_iff₀ hm]
      exact le_trans hinc hz.le
    linarith
  have hb2 : |σ * N.amplitude p| ≤ zβ N := by
    have hinc := log_increment_le N hlam V hV curve start finish hγ hreg
      (fun s hs => (hcen' s hs).2) hst hfi h.ordered.ne
    have hz := hzdiff start hst finish hfi
    have h1 : |N.amplitude p * (lR - lL)| * m ≤ |zf finish - zf start| := hinc
    have h2 : |N.amplitude p * (lR - lL)| = N.amplitude p * |lR - lL| := by
      rw [abs_mul, abs_of_pos hBpos]
    have h3 : N.amplitude p * 1 ≤ N.amplitude p * |lR - lL| :=
      mul_le_mul_of_nonneg_left (by linarith) hBpos.le
    have h4 : N.amplitude p * m ≤ 2 * ε := by nlinarith
    rw [abs_mul, hσabs, one_mul, abs_of_pos hBpos]
    have : N.amplitude p ≤ 2 * ε / m := by rw [le_div_iff₀ hm]; exact h4
    linarith
  -- the library room of the trimmed input
  have hroom₁ := N.room _ (hreg t₁ ht₁)
  rw [append_castAdd_param] at hroom₁
  have hhead := factor_args_head_lt hroom₁
  set cpar := zPar N σ p (Real.exp (lL + σ * Δ)) (Real.exp (lR - σ * Δ)) with hcpar
  have hc : (zf t₁, cpar) ∈ zCenterSet N (zβ N) := by
    refine ⟨hhead.2.le, fun l => ?_, ?_, ?_⟩
    · have h1 := (pi_norm_lt_iff N.factor.radius_positive).mp hhead.1 (Fin.castAdd _ l)
      simp only [complexify_append, Pi.sub_apply, Fin.append_left] at h1
      simp only [hcpar, zPar, extPar, Fin.append_left]
      exact h1.le
    · simp only [hcpar, zPar, extPar_b, Real.log_exp]
      rw [show lR - σ * Δ - (lL + σ * Δ) = Real.log (τf t₂) - Real.log (τf t₁) by
        rw [hl₁, hl₂]; ring]
      exact hb1
    · simp only [hcpar, zPar, extPar_b']
      exact hb2
  obtain ⟨q, hq⟩ := LF.cover _ hc
  set G := zLongDataOf N C Δ op LF σb q bF bB with hG
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) (hreg start hst)
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) (hreg finish hfi)
  have hρ : ∀ jj, C.ρ jj = (N.profiles.clockPower jj : ℝ) := fun jj => by rw [hCρ]; rfl
  have hfit : ZLongFit N G := {
    rho := rfl
    sigma := hσσ
    D_pos := hDpos
    Δ_pos := hΔ
    Cf := hCf
    Cρ := hρ
    opF := hopv bF
    opB := hopv bB
    Lf := LF.factor_eq q
    Lκ := LF.κ_eq q
    Lw := fun jj => by
      show ((LF.L q).weight jj : ℝ) = _
      rw [LF.weight_eq]; exact (zWeight_spec N jj).2
    rate := profileRate_ne N }
  refine ⟨i, j, σb, q, bF, bB, ?_⟩
  set x := Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) with hx
  have hargsF : G.argsF L0 i x = Fin.append (logAt N V curve start t₁)
      (fun _ : Fin 1 => zf start) :=
    zargsF_actual L0 i N V hV curve G rfl (hreg start hst) hi hl₁
  have hargsB : G.argsB L0 j x = Fin.append (logAt N V curve finish t₂)
      (fun _ : Fin 1 => zf finish) :=
    zargsB_actual L0 j N V hV curve G rfl (hreg finish hfi) hj hl₂
  have hinF : (logAt N V curve start t₁, zf start) ∈ C.flow.inputs := by
    have := hK hmemF
    simp only [LogFlowData.inputsM, mem_setOf_eq, blk1_append, blk2_append] at this
    exact this
  have hinB : (logAt N V curve finish t₂, zf finish) ∈ C.flow.inputs := by
    have := hK hmemB
    simp only [LogFlowData.inputsM, mem_setOf_eq, blk1_append, blk2_append] at this
    exact this
  have hinR : (logAt N V curve t₂ finish, zf t₂) ∈ C.flow.inputs := by
    have := hK hmemR
    simp only [LogFlowData.inputsM, mem_setOf_eq, blk1_append, blk2_append] at this
    exact this
  have htrF := box_log_transfer N hlam C hCf hρ V hV curve start finish hγ hreg hst ht₁ hne₁ hinF
  have htrB := box_log_transfer N hlam C hCf hρ V hV curve start finish hγ hreg hfi ht₂ hne₂ hinB
  have hzin : G.opF.value (G.argsF L0 i x) = zf t₁ := by
    show (op bF).value _ = _
    rw [hopv bF, hargsF]
    simp only [LogFlowData.transferM, blk1_append, blk2_append]
    exact htrF
  have hkargs := zkargs_actual L0 i j N V hV curve G rfl hσσ (hreg start hst) (hreg finish hfi)
    hi hj hzin
  have hdecay : ∀ jj, Real.exp (-(|(N.profiles.clockPower jj : ℝ)| * Δ)) ≤
      Real.exp (-(ρm * Δ)) := fun jj => Real.exp_le_exp.mpr (by nlinarith [hρm jj])
  have hdom : zMainPoint N G.L G.D G.σ p (Real.exp (lL + G.σ * G.Δ)) (zf t₁)
      (Real.exp (lR - G.σ * G.Δ)) ∈ G.M.domain := by
    apply zMainPoint_mem_domain
    · -- rate
      show (LF.M q).thr < _
      simp only [Real.log_exp]
      have e : σ * (lR - σ * Δ - (lL + σ * Δ)) / D = (|lR - lL| - 2 * Δ) / D := by
        rw [← hσL]; congr 1; linear_combination (-2 * Δ) * hσσ
      show (LF.M q).thr < σ * (lR - σ * Δ - (lL + σ * Δ)) / D
      rw [e, lt_div_iff₀ hDpos]
      have h1 : (LF.M q).thr * D ≤ Θ * D := mul_le_mul_of_nonneg_right (hthr q) hDpos.le
      linarith
    · -- left amplitudes
      refine (pi_norm_lt_iff (LF.M q).amp_pos).mpr fun jj => ?_
      rw [Real.norm_eq_abs]
      have h1 := leftAmp0_trim N σ Δ p (hτpos start hst) hσσ jj
      have h2 := N.profile_small _ (hreg start hst) jj
      rw [append_castAdd_param] at h2
      calc |leftAmp0 N σ p (Real.exp (lL + σ * Δ)) jj|
          ≤ |N.profiles.value p (τf start) 1 jj| *
              Real.exp (-(|(N.profiles.clockPower jj : ℝ)| * Δ)) := h1
        _ ≤ ε * Real.exp (-(ρm * Δ)) :=
            mul_le_mul h2.le (hdecay jj) (Real.exp_pos _).le hε'.le
        _ < (LF.M q).amp := hamp q
    · -- right amplitudes
      refine (pi_norm_lt_iff (LF.M q).amp_pos).mpr fun jj => ?_
      rw [Real.norm_eq_abs]
      have h1 := rightAmp0_trim N σ Δ p (hτpos finish hfi) hσσ jj
      have h2 := N.profile_small _ (hreg finish hfi) jj
      rw [append_castAdd_param] at h2
      calc |rightAmp0 N σ p (Real.exp (lR - σ * Δ)) jj|
          ≤ |N.profiles.value p (τf finish) 1 jj| *
              Real.exp (-(|(N.profiles.clockPower jj : ℝ)| * Δ)) := h1
        _ ≤ ε * Real.exp (-(ρm * Δ)) :=
            mul_le_mul h2.le (hdecay jj) (Real.exp_pos _).le hε'.le
        _ < (LF.M q).amp := hamp q
    · exact hq.1
    · exact hq.2
  have hbase : x ∈ G.longBase L0 i j := by
    refine ⟨⟨⟨⟨(chartSet_letter_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
    · rw [rdClockL_letter L0 N V i _ _ hV (hreg start hst) hi]; exact hτpos start hst
    · rw [rdClockR_letter L0 N V j _ _ hV (hreg finish hfi) hj]; exact hτpos finish hfi
    · rw [hargsF]; exact hbF
    · rw [hargsF]; exact hK hmemF
    · rw [hargsB]; exact hbB
    · rw [hargsB]; exact hK hmemB
    · show G.kargs L0 i j x ∈ G.M.domain
      rw [hkargs]; exact hdom
    · show (C.rev (blk1 _ 1 (G.argsB L0 j x)), (op bB).value (G.argsB L0 j x)) ∈ C.flow.inputs
      rw [hargsB, hopv bB]
      simp only [LogFlowData.transferM, blk1_append, blk2_append]
      rw [htrB, logAt_rev N V curve C hCρ (hτpos finish hfi) (hτpos t₂ ht₂)]
      exact hinR
  exact zlong_terminal_subarc L0 i j N hlam G hfit (LF.thr_pos q) (LF.lib q) V hV curve start
    finish h hbase

include hm hcen L0 in
/-- A nozero box with zero time exponent, small tolerance and a literal chart
presentation has a finite terminal catalog. -/
theorem nozero_zero_catalog_core (hε : 0 < ε) (hlam : N.clockPower = 0)
    (hsmall : 128 * ε * N.factor.field.bound ≤ m * N.factor.radius)
    (hερ : ε ≤ N.factor.radius / 2) :
    Nonempty (TerminalPieceCatalog P) := by
  classical
  by_cases hne : P.region.Nonempty
  swap
  · exact catalog_of_covering [] fun V curve start finish h =>
      absurd ⟨_, h.admissible start (left_mem_Icc.mpr h.ordered.le)⟩ hne
  obtain ⟨x₀, hx₀⟩ := hne
  have hroom₀ := N.room x₀ hx₀
  unfold ScalarFactor.arguments at hroom₀
  have hhead := factor_args_head_lt hroom₀
  have hρ := N.factor.radius_positive
  have hFb := N.factor.field.bound_positive
  have him : |(N.factor.center (Fin.last _)).im| < N.factor.radius := by
    have e : (N.factor.center (Fin.last _)).im =
        -((((P.coordinate x₀).2 : ℝ) : ℂ) - N.factor.center (Fin.last _)).im := by simp
    rw [e, abs_neg]
    exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hhead.2
  have hX : ∀ jj, ‖centerX N jj‖ < 3 / 2 * N.factor.radius := by
    intro jj
    have h1 := (pi_norm_lt_iff hρ).mp hhead.1 (Fin.natAdd _ jj)
    simp only [complexify_append, Pi.sub_apply, Fin.append_right] at h1
    have h2 := N.profile_small x₀ hx₀ jj
    have h3 : ‖centerX N jj‖ ≤ ‖((N.profiles.value (fun j => x₀ (Fin.castAdd 2 j))
        (P.coordinate x₀).1 1 jj : ℝ) : ℂ)‖ +
        ‖((N.profiles.value (fun j => x₀ (Fin.castAdd 2 j)) (P.coordinate x₀).1 1 jj : ℝ) : ℂ) -
          centerX N jj‖ := by
      calc ‖centerX N jj‖ = ‖((N.profiles.value (fun j => x₀ (Fin.castAdd 2 j))
            (P.coordinate x₀).1 1 jj : ℝ) : ℂ) - (((N.profiles.value (fun j => x₀ (Fin.castAdd 2 j))
            (P.coordinate x₀).1 1 jj : ℝ) : ℂ) - centerX N jj)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    have h1' : ‖((N.profiles.value (fun j => x₀ (Fin.castAdd 2 j)) (P.coordinate x₀).1 1 jj : ℝ) : ℂ) -
        centerX N jj‖ < N.factor.radius := by
      simpa [complexify, centerX] using h1
    linarith
  set LF := Classical.choice (exists_zLongFamily N hX) with hLF
  obtain ⟨amin, hamin, hamin'⟩ := exists_pos_lower
    (fun q : Fin LF.count => (LF.M q).amp) (fun q => (LF.M q).amp_pos)
  obtain ⟨Θ₀, hΘ₀⟩ := exists_upper (fun q : Fin LF.count => (LF.M q).thr)
  set Θ := max Θ₀ 0 with hΘ
  obtain ⟨ρm, hρm, hρm'⟩ := exists_pos_lower (fun jj => |(N.profiles.clockPower jj : ℝ)|)
    (fun jj => abs_pos.mpr (profileRate_ne N jj))
  obtain ⟨Δ, hΔ, hΔamp⟩ := exists_trim_length hε hamin hρm
  set Λ := 2 * Δ + (monoDen N : ℝ) * Θ + 1 with hΛ
  set inc := 3 * ε / m with hinc
  have hincpos : 0 < inc := by positivity
  have hsmall' : inc * N.factor.field.bound < N.factor.radius / 2 := by
    rw [hinc, div_mul_eq_mul_div, div_lt_iff₀ hm]
    nlinarith
  set b0 := 2 * ε / m with hb0
  have hb0' : b0 < inc := by
    rw [hb0, hinc]
    exact div_lt_div_of_pos_right (by linarith) hm
  obtain ⟨δ, hδ, hslack⟩ := logSet_slack N b0 Λ
  set C := boxLogData N him inc hincpos hsmall' δ hδ with hC
  have hK := logSet_sub_inputs N him inc hincpos hsmall' b0 Λ δ hδ hb0' hslack
  obtain ⟨nops, op, hopv, hcov⟩ := LiteralChartPresentation.exists_boundedAnalyticOperation_cover
    (logSet_isCompact N b0 Λ) (f := C.transferM) (fun y hy => C.transferM_analytic y (hK hy))
  have hβ : 2 * ε / m ≤ zβ N := by
    unfold zβ
    rw [div_le_div_iff₀ hm (by positivity)]
    nlinarith
  let shortList : List TerminalLetter :=
    (List.finRange L0.count).flatMap fun i => (List.finRange L0.count).flatMap fun j =>
      (List.finRange nops).map fun b => zShortLetter L0 i j N C (op b)
  let longList : List TerminalLetter :=
    (List.finRange L0.count).flatMap fun i => (List.finRange L0.count).flatMap fun j =>
      [false, true].flatMap fun σb => (List.finRange LF.count).flatMap fun q =>
        (List.finRange nops).flatMap fun bF => (List.finRange nops).map fun bB =>
          zLongLetter L0 i j N (zLongDataOf N C Δ op LF σb q bF bB) (LF.thr_pos q) (LF.lib q)
  refine catalog_of_covering (shortList ++ longList) fun V curve start finish h => ?_
  by_cases hshort : |Real.log (chartAlong P V curve finish).1 -
      Real.log (chartAlong P V curve start).1| ≤ Λ
  · obtain ⟨i, j, b, hrep⟩ := zshort_cover N hlam hm center hcen L0 C rfl rfl Λ hK op hopv hcov
      V curve start finish h hshort
    refine ⟨_, List.mem_append_left _ ?_, hrep⟩
    simp only [shortList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, j, b, rfl⟩
  · obtain ⟨i, j, σb, q, bF, bB, hrep⟩ := zlong_cover N hlam hm center hcen L0 C rfl rfl hε Δ Θ Λ
      hΔ (le_max_right _ _) rfl hK op hopv hcov LF hβ hρm'
      (fun q => lt_of_lt_of_le hΔamp (hamin' q))
      (fun q => le_trans (hΘ₀ q) (le_max_left _ _)) V curve start finish h
      (not_le.mp hshort)
    refine ⟨_, List.mem_append_right _ ?_, hrep⟩
    simp only [longList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨i, j, σb, ?_, q, bF, bB, rfl⟩
    cases σb <;> simp

#print axioms zlong_cover
#print axioms nozero_zero_catalog_core

end Hilbert16.BoxKernels
