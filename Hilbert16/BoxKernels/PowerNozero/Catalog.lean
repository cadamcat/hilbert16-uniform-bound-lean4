import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.CatalogFacts
import Hilbert16.BoxKernels.PowerNozero.CatalogParts
import Hilbert16.BoxKernels.PowerNozero.ClockActual
import Hilbert16.BoxKernels.PowerNozero.ClockCover
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockPath
import Hilbert16.BoxKernels.PowerNozero.ClockSet
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.LongPres
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.BoxKernels.PowerNozero.LongSys
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.PowerNozero.ShortSubarc
import Hilbert16.BoxKernels.PowerNozero.ShortSys
import Hilbert16.BoxKernels.PowerNozero.SpecCover
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.CatalogPack
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The finite terminal catalog of a nozero box with nonzero time exponent

The letters are: for every pair of literal charts and every operation ball of
the power-clock transfer, a short letter; and for every pair of charts, both
orientations, every library room of the finite family and every pair of
operation balls, a long trimmed one-rate letter. The trim length is fixed by
the smallest library amplitude, the short-long threshold by the largest
library threshold. Every actual subarc is represented by one of them.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The trim length below which the decaying monomials enter the library rooms. -/
theorem exists_trim_length {Amp0 amin ρm : ℝ} (hA : 0 < Amp0) (ha : 0 < amin) (hρ : 0 < ρm) :
    ∃ Δ > 0, Amp0 * Real.exp (-(ρm * Δ)) < amin := by
  set Lg := Real.log (Amp0 / amin) with hLg
  set Δ := max 1 (Lg / ρm + 1) with hΔdef
  refine ⟨Δ, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  have h1 : Lg < ρm * Δ := by
    have : Lg / ρm < Δ := by have := le_max_right 1 (Lg / ρm + 1); linarith
    rw [div_lt_iff₀ hρ] at this; linarith
  have hl : Real.log (amin / Amp0) = -Lg := by
    rw [hLg, Real.log_div ha.ne' hA.ne', Real.log_div hA.ne' ha.ne']; ring
  have h2 : Real.exp (-(ρm * Δ)) < amin / Amp0 := by
    rw [← Real.exp_log (div_pos ha hA), hl]
    exact Real.exp_lt_exp.mpr (by linarith)
  calc Amp0 * Real.exp (-(ρm * Δ)) < Amp0 * (amin / Amp0) := mul_lt_mul_of_pos_left h2 hA
    _ = amin := by field_simp

variable (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0) {m : ℝ} (hm : 0 < m)
  (center : Space a → ℝ)
  (hcen : ∀ x ∈ P.region,
      |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
      m ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
  (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)

include hlam in
/-- Subarcs of bounded clock ratio and bounded power-clock increment are
represented by short letters. -/
theorem short_cover (inc0 : ℝ) (C : ClockFlowData N.profiles.count N.factor.ordinaryCount)
    (hCf : C.field = N.factor.field) (hCl : C.lam = N.clockPower) (hCμ : C.μ = boxμ N) (Λ : ℝ)
    (hK : clockSet N inc0 Λ ⊆ C.inputsM) {nops : ℕ}
    (op : Fin nops → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1))
    (hopv : ∀ b, (op b).value = C.transferM)
    (hcov : ∀ y ∈ clockSet N inc0 Λ, ∃ b,
      y ∈ ball (op b).center (op b).radius)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hinc : ∀ t₁ ∈ Icc start finish, ∀ t₂ ∈ Icc start finish,
      |powerClockAlong N V curve t₂ - powerClockAlong N V curve t₁| ≤ inc0)
    (hshort : |(N.clockPower : ℝ) * (Real.log (chartAlong P V curve finish).1 -
      Real.log (chartAlong P V curve start).1)| ≤ Λ) :
    ∃ i j b, Nonempty (TerminalSubarc (shortLetter L0 i j N C (op b)) V curve start finish) := by
  have hV := h.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hreg : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region := h.admissible
  have hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s :=
    fun s _ => h.solution s
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) (hreg start hst)
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) (hreg finish hfi)
  have hargs := shortArgs_actual L0 i j N V hV curve (hreg start hst) (hreg finish hfi) hi hj
  have hmem := actual_mem_clockSet_inc N hlam V hV curve start finish hγ hreg inc0 hst hfi
    h.ordered.ne Λ (hinc _ hst _ hfi) hshort
  rw [← hargs] at hmem
  obtain ⟨b, hb⟩ := hcov _ hmem
  refine ⟨i, j, b, ?_⟩
  have hτL := rdClockL_letter L0 N V i (curve start) (curve finish) hV (hreg start hst) hi
  have hτR := rdClockR_letter L0 N V j (curve start) (curve finish) hV (hreg finish hfi) hj
  have hbase : Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      shortBase L0 i j N.clockPower N.profiles.clockPower C (op b) := by
    refine ⟨⟨(chartSet_letter_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_⟩, hb, hK hmem⟩
    · rw [hτL]; exact P.positive_clock _ (hreg start hst)
    · rw [hτR]; exact P.positive_clock _ (hreg finish hfi)
  have hμ : ∀ jj, C.μ jj = (N.profiles.clockPower jj : ℝ) / N.clockPower := fun jj => by
    rw [hCμ]; rfl
  exact short_terminal_subarc L0 i j N hlam C hCf hCl hμ (op b) (hopv b) V hV curve start finish h
    hbase

#print axioms short_cover

/-- The long letter data of an orientation, a library room and two operations. -/
def longDataOf (C : ClockFlowData N.profiles.count N.factor.ordinaryCount) (Δ : ℝ) {nops : ℕ}
    (op : Fin nops → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1))
    (LF : LongFamily N) (σb : Bool) (q : Fin LF.count) (bF bB : Fin nops) :
    LongData N.profiles.count N.factor.ordinaryCount where
  lam := N.clockPower
  ρ := N.profiles.clockPower
  σ := sgnB σb
  Δ := Δ
  D := monoDen N
  C := C
  opF := op bF
  opB := op bB
  L := LF.L q σb
  M := LF.M q σb

include hlam in
/-- Subarcs of large clock ratio and bounded power-clock increment are
represented by long letters. -/
theorem long_cover (inc0 : ℝ) (C : ClockFlowData N.profiles.count N.factor.ordinaryCount)
    (hCf : C.field = N.factor.field) (hCl : C.lam = N.clockPower) (hCμ : C.μ = boxμ N)
    (Δ Θ Λ : ℝ) (hΔ : 0 < Δ) (hΘ : 0 ≤ Θ)
    (hΛ : Λ = |(N.clockPower : ℝ)| * (2 * Δ + (monoDen N : ℝ) * Θ) + 1)
    (hK : clockSet N inc0 Λ ⊆ C.inputsM) {nops : ℕ}
    (op : Fin nops → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount + 1))
    (hopv : ∀ b, (op b).value = C.transferM)
    (hcov : ∀ y ∈ clockSet N inc0 Λ, ∃ b,
      y ∈ ball (op b).center (op b).radius)
    (LF : LongFamily N) {ρm : ℝ} (hρm : ∀ i, ρm ≤ |monoRate N i|)
    (hamp : ∀ q σ, max ε (2 * inc0) * Real.exp (-(ρm * Δ)) <
      (LF.M q σ).amp)
    (hthr : ∀ q σ, (LF.M q σ).thr ≤ Θ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hinc : ∀ t₁ ∈ Icc start finish, ∀ t₂ ∈ Icc start finish,
      |powerClockAlong N V curve t₂ - powerClockAlong N V curve t₁| ≤ inc0)
    (hlong : Λ < |(N.clockPower : ℝ) * (Real.log (chartAlong P V curve finish).1 -
      Real.log (chartAlong P V curve start).1)|) :
    ∃ i j σb q bF bB, Nonempty (TerminalSubarc (longLetter L0 i j N
      (longDataOf N C Δ op LF σb q bF bB) (LF.thr_pos q σb) (LF.lib q σb)) V curve start finish) := by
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
  have hlamabs : 0 < |(N.clockPower : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam)
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]
    have : 0 ≤ D * Θ := by positivity
    have : 0 ≤ |(N.clockPower : ℝ)| * (2 * Δ + D * Θ) := by positivity
    linarith
  have hdiff : 2 * Δ + D * Θ < |lR - lL| := by
    have h1 : |(N.clockPower : ℝ) * (lR - lL)| = |(N.clockPower : ℝ)| * |lR - lL| := abs_mul _ _
    have h2 : |(N.clockPower : ℝ)| * (2 * Δ + D * Θ) < |(N.clockPower : ℝ)| * |lR - lL| := by
      have := hlong; rw [hΛ] at this; simp only [h1] at this; linarith
    exact lt_of_mul_lt_mul_left h2 hlamabs.le
  -- orientation
  set σb : Bool := decide (lL < lR) with hσb
  set σ : ℝ := sgnB σb with hσdef
  have hσσ : σ * σ = 1 := sgnB_sq σb
  have hσ0 : σ ≠ 0 := by intro h0; rw [h0] at hσσ; simp at hσσ
  have hσL : σ * (lR - lL) = |lR - lL| := by
    by_cases hlt : lL < lR
    · have : σ = 1 := by simp [hσdef, hσb, sgnB, hlt]
      rw [this, one_mul, abs_of_pos (by linarith)]
    · have : σ = -1 := by simp [hσdef, hσb, sgnB, hlt]
      rw [this, abs_of_nonpos (by linarith)]; ring
  obtain ⟨hcθ, hmono⟩ := path_log_clock N σ hσ0 V hV curve start finish h.ordered hγ hreg
  have hDΘ : 0 ≤ D * Θ := by positivity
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
  have hlamΔ : |(N.clockPower : ℝ) * (σ * Δ)| ≤ Λ := by
    have : |(N.clockPower : ℝ) * (σ * Δ)| = |(N.clockPower : ℝ)| * Δ := by
      rw [abs_mul, abs_mul, abs_of_pos hΔ]
      have : |σ| = 1 := by
        have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσσ, abs_one]
        nlinarith [abs_nonneg σ]
      rw [this, one_mul]
    rw [this, hΛ]; nlinarith
  -- the three trim tuples
  have hmemF := actual_mem_clockSet_inc N hlam V hV curve start finish hγ hreg inc0 hst ht₁
    hne₁ Λ (hinc _ hst _ ht₁) (by rw [show Real.log (chartAlong P V curve t₁).1 - Real.log (chartAlong P V curve start).1
      = σ * Δ by rw [show (chartAlong P V curve t₁).1 = τf t₁ from rfl, hl₁]; ring]; exact hlamΔ)
  have hmemB := actual_mem_clockSet_inc N hlam V hV curve start finish hγ hreg inc0 hfi ht₂
    hne₂ Λ (hinc _ hfi _ ht₂) (by
      rw [show Real.log (chartAlong P V curve t₂).1 - Real.log (chartAlong P V curve finish).1
        = -(σ * Δ) by rw [show (chartAlong P V curve t₂).1 = τf t₂ from rfl, hl₂]; ring]
      rw [mul_neg, abs_neg]; exact hlamΔ)
  have hmemR := actual_mem_clockSet_inc N hlam V hV curve start finish hγ hreg inc0 ht₂ hfi
    (Ne.symm hne₂) Λ (hinc _ ht₂ _ hfi) (by
      rw [show Real.log (chartAlong P V curve finish).1 - Real.log (chartAlong P V curve t₂).1
        = σ * Δ by rw [show (chartAlong P V curve t₂).1 = τf t₂ from rfl, hl₂]; ring]
      exact hlamΔ)
  obtain ⟨bF, hbF⟩ := hcov _ hmemF
  obtain ⟨bB, hbB⟩ := hcov _ hmemB
  -- the library room of the trimmed input
  have hroom₁ := N.room _ (hreg t₁ ht₁)
  rw [append_castAdd_param] at hroom₁
  have hhead := factor_args_head_lt hroom₁
  have hc : (zf t₁, N.factor.ordinary p) ∈ centerSet N := by
    refine ⟨hhead.2.le, fun l => ?_⟩
    have h1 := (pi_norm_lt_iff N.factor.radius_positive).mp hhead.1 (Fin.castAdd _ l)
    simp only [complexify_append, Pi.sub_apply, Fin.append_left] at h1
    exact h1.le
  obtain ⟨q, hq⟩ := LF.cover _ hc
  set G := longDataOf N C Δ op LF σb q bF bB with hG
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) (hreg start hst)
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) (hreg finish hfi)
  have hfit : LongFit N G := {
    lam := rfl
    rho := rfl
    sigma := hσσ
    D_pos := hDpos
    Δ_pos := hΔ
    Cf := hCf
    Cl := hCl
    Cμ := fun jj => by show C.μ jj = _; rw [hCμ]; rfl
    opF := hopv bF
    opB := hopv bB
    Lf := LF.factor_eq q σb
    Lκ := LF.κ_eq q σb
    Lw := fun i => by
      show ((LF.L q σb).weight i : ℝ) = _
      rw [LF.weight_eq]; exact (monoWeight_spec N hlam i).2
    rate := monoRate_ne N hlam }
  refine ⟨i, j, σb, q, bF, bB, ?_⟩
  set x := Fin.append (letterParam L0 N V) (endpointPair (curve start) (curve finish)) with hx
  have hargsF : G.argsF L0 i x = Fin.append (clockAt N V curve start t₁) (fun _ : Fin 1 => zf start) :=
    argsF_actual L0 i N V hV curve G rfl rfl (hreg start hst) hi (hτpos t₁ ht₁) hl₁
  have hargsB : G.argsB L0 j x = Fin.append (clockAt N V curve finish t₂)
      (fun _ : Fin 1 => zf finish) :=
    argsB_actual L0 j N V hV curve G rfl rfl (hreg finish hfi) hj (hτpos t₂ ht₂) hl₂
  have hμ : ∀ jj, C.μ jj = (N.profiles.clockPower jj : ℝ) / N.clockPower := fun jj => by
    rw [hCμ]; rfl
  have hinF : (clockAt N V curve start t₁, zf start) ∈ C.flow.inputs := by
    have := hK hmemF
    simp only [ClockFlowData.inputsM, mem_setOf_eq, blk1_append, blk2_append] at this
    exact this
  have hinB : (clockAt N V curve finish t₂, zf finish) ∈ C.flow.inputs := by
    have := hK hmemB
    simp only [ClockFlowData.inputsM, mem_setOf_eq, blk1_append, blk2_append] at this
    exact this
  have hinR : (clockAt N V curve t₂ finish, zf t₂) ∈ C.flow.inputs := by
    have := hK hmemR
    simp only [ClockFlowData.inputsM, mem_setOf_eq, blk1_append, blk2_append] at this
    exact this
  have htrF := box_clock_transfer N hlam C hCf hCl hμ V hV curve start finish hγ hreg hst ht₁ hne₁ hinF
  have htrB := box_clock_transfer N hlam C hCf hCl hμ V hV curve start finish hγ hreg hfi ht₂
    hne₂ hinB
  have hzin : G.opF.value (G.argsF L0 i x) = zf t₁ := by
    show (op bF).value _ = _
    rw [hopv bF, hargsF]
    simp only [ClockFlowData.transferM, blk1_append, blk2_append]
    exact htrF
  have hkargs := kargs_actual L0 i j N V hV curve G rfl rfl hσσ (hreg start hst) (hreg finish hfi)
    hi hj hzin
  have hBpos : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hreg start hst)
    rwa [append_castAdd_param] at this
  have hends := long_endpoint_values_inc N V hV curve start finish hγ hreg inc0 h.ordered
    (hinc _ hst _ hfi) (le_trans hΛ1 hlong.le)
  set Amp0 := max ε (2 * inc0) with hAmp0
  -- the monomials at the ends are below the amplitude bound
  have hmonoL : ∀ i, |monoAt N p (τf start) i| ≤ Amp0 := by
    intro i
    refine Fin.cases ?_ (fun jj => ?_) i
    · have hv : 0 < N.amplitude p * Real.rpow (τf start) (N.clockPower : ℝ) :=
        mul_pos hBpos (Real.rpow_pos_of_pos (hτpos start hst) _)
      rw [monoAt_zero, abs_of_pos hv]
      exact le_trans hends.1 (le_max_right _ _)
    · rw [monoAt_succ]
      have := N.profile_small _ (hreg start hst) jj
      rw [append_castAdd_param] at this
      exact le_trans this.le (le_max_left _ _)
  have hmonoR : ∀ i, |monoAt N p (τf finish) i| ≤ Amp0 := by
    intro i
    refine Fin.cases ?_ (fun jj => ?_) i
    · have hv : 0 < N.amplitude p * Real.rpow (τf finish) (N.clockPower : ℝ) :=
        mul_pos hBpos (Real.rpow_pos_of_pos (hτpos finish hfi) _)
      rw [monoAt_zero, abs_of_pos hv]
      exact le_trans hends.2 (le_max_right _ _)
    · rw [monoAt_succ]
      have := N.profile_small _ (hreg finish hfi) jj
      rw [append_castAdd_param] at this
      exact le_trans this.le (le_max_left _ _)
  have hdecay : ∀ i, Real.exp (-(|monoRate N i| * Δ)) ≤ Real.exp (-(ρm * Δ)) := fun i =>
    Real.exp_le_exp.mpr (by nlinarith [hρm i])
  have hAmp0 : 0 ≤ Amp0 := le_trans (abs_nonneg _) (hmonoL 0)
  have hdom : mainPoint N G.L G.D G.σ p (Real.exp (lL + G.σ * G.Δ)) (zf t₁)
      (Real.exp (lR - G.σ * G.Δ)) ∈ G.M.domain := by
    apply mainPoint_mem_domain
    · -- rate
      show (LF.M q σb).thr < _
      simp only [Real.log_exp]
      have e : σ * (lR - σ * Δ - (lL + σ * Δ)) / D = (|lR - lL| - 2 * Δ) / D := by
        rw [← hσL]; congr 1; linear_combination (-2 * Δ) * hσσ
      show (LF.M q σb).thr < σ * (lR - σ * Δ - (lL + σ * Δ)) / D
      rw [e, lt_div_iff₀ hDpos]
      have h1 : (LF.M q σb).thr * D ≤ Θ * D := mul_le_mul_of_nonneg_right (hthr q σb) hDpos.le
      linarith
    · -- left amplitudes
      refine (pi_norm_lt_iff (LF.M q σb).amp_pos).mpr fun i => ?_
      show |leftAmp N σ p (Real.exp (lL + σ * Δ)) i| < (LF.M q σb).amp
      simp only [leftAmp]
      split_ifs with hneg
      · rw [monoAt, mono_trim_left (hτpos start hst) hσσ hneg]
        calc |monoAt N p (τf start) i| * Real.exp (-(|monoRate N i| * Δ))
            ≤ Amp0 * Real.exp (-(ρm * Δ)) :=
              mul_le_mul (hmonoL i) (hdecay i) (Real.exp_pos _).le hAmp0
          _ < (LF.M q σb).amp := hamp q σb
      · rw [abs_zero]; exact (LF.M q σb).amp_pos
    · -- right amplitudes
      refine (pi_norm_lt_iff (LF.M q σb).amp_pos).mpr fun i => ?_
      show |rightAmp N σ p (Real.exp (lR - σ * Δ)) i| < (LF.M q σb).amp
      simp only [rightAmp]
      split_ifs with hneg
      · rw [abs_zero]; exact (LF.M q σb).amp_pos
      · rw [monoAt, mono_trim_right (hτpos finish hfi) hσσ hneg]
        calc |monoAt N p (τf finish) i| * Real.exp (-(|monoRate N i| * Δ))
            ≤ Amp0 * Real.exp (-(ρm * Δ)) :=
              mul_le_mul (hmonoR i) (hdecay i) (Real.exp_pos _).le hAmp0
          _ < (LF.M q σb).amp := hamp q σb
    · exact (hq σb).1
    · exact (hq σb).2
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
      simp only [ClockFlowData.transferM, blk1_append, blk2_append]
      rw [htrB, clockAt_rev N V curve C hCμ hlam hBpos (hτpos finish hfi) (hτpos t₂ ht₂)]
      exact hinR
  exact long_terminal_subarc L0 i j N hlam G hfit (LF.thr_pos q σb) (LF.lib q σb) V hV curve start
    finish h hbase

#print axioms long_cover

include L0 in
/-- A box with nonzero time exponent, a literal chart presentation and a small
bound on the increment of the power clock `B τ^λ` along every actual subarc has
a finite terminal catalog. -/
theorem power_increment_catalog_core (hε : 0 < ε) (hlam : N.clockPower ≠ 0)
    (inc0 : ℝ) (hinc0 : 0 < inc0)
    (hsmall : 3 / 2 * inc0 * N.factor.field.bound / |(N.clockPower : ℝ)| < N.factor.radius / 2)
    (hερ : ε ≤ N.factor.radius / 2)
    (hincr : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      ∀ t₁ ∈ Icc start finish, ∀ t₂ ∈ Icc start finish,
        |powerClockAlong N V curve t₂ - powerClockAlong N V curve t₁| ≤ inc0) :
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
  set LF := Classical.choice (exists_longFamily N hlam hX) with hLF
  obtain ⟨amin, hamin, hamin'⟩ := exists_pos_lower
    (fun qσ : Fin LF.count × Bool => (LF.M qσ.1 qσ.2).amp) (fun qσ => (LF.M qσ.1 qσ.2).amp_pos)
  obtain ⟨Θ₀, hΘ₀⟩ := exists_upper (fun qσ : Fin LF.count × Bool => (LF.M qσ.1 qσ.2).thr)
  set Θ := max Θ₀ 0 with hΘ
  obtain ⟨ρm, hρm, hρm'⟩ := exists_pos_lower (fun i => |monoRate N i|)
    (fun i => abs_pos.mpr (monoRate_ne N hlam i))
  set Amp0 := max ε (2 * inc0) with hAmp0
  have hAmp0pos : 0 < Amp0 := lt_of_lt_of_le hε (le_max_left _ _)
  obtain ⟨Δ, hΔ, hΔamp⟩ := exists_trim_length hAmp0pos hamin hρm
  set Λ := |(N.clockPower : ℝ)| * (2 * Δ + (monoDen N : ℝ) * Θ) + 1 with hΛ
  have hl : 0 < |(N.clockPower : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam)
  set inc := 3 / 2 * inc0 with hinc
  have hincpos : 0 < inc := by positivity
  have hsmall' : inc * N.factor.field.bound / |(N.clockPower : ℝ)| < N.factor.radius / 2 := hsmall
  have hinc0' : inc0 < inc := by rw [hinc]; linarith
  obtain ⟨δ, hδ, hslack⟩ := clockSet_slack N inc0 Λ
  set C := boxClockData N hlam him inc hincpos hsmall' δ hδ with hC
  have hK := clockSet_sub_inputs N hlam him inc hincpos hsmall' inc0 Λ δ hδ hinc0' hslack
  obtain ⟨nops, op, hopv, hcov⟩ := LiteralChartPresentation.exists_boundedAnalyticOperation_cover
    (clockSet_isCompact N inc0 Λ) (f := C.transferM) (fun y hy => C.transferM_analytic y (hK hy))
  let shortList : List TerminalLetter :=
    (List.finRange L0.count).flatMap fun i => (List.finRange L0.count).flatMap fun j =>
      (List.finRange nops).map fun b => shortLetter L0 i j N C (op b)
  let longList : List TerminalLetter :=
    (List.finRange L0.count).flatMap fun i => (List.finRange L0.count).flatMap fun j =>
      [false, true].flatMap fun σb => (List.finRange LF.count).flatMap fun q =>
        (List.finRange nops).flatMap fun bF => (List.finRange nops).map fun bB =>
          longLetter L0 i j N (longDataOf N C Δ op LF σb q bF bB) (LF.thr_pos q σb) (LF.lib q σb)
  refine catalog_of_covering (shortList ++ longList) fun V curve start finish h => ?_
  by_cases hshort : |(N.clockPower : ℝ) * (Real.log (chartAlong P V curve finish).1 -
      Real.log (chartAlong P V curve start).1)| ≤ Λ
  · obtain ⟨i, j, b, hrep⟩ := short_cover N hlam L0 inc0 C rfl rfl rfl Λ hK op hopv hcov
      V curve start finish h (hincr V curve start finish h) hshort
    refine ⟨_, List.mem_append_left _ ?_, hrep⟩
    simp only [shortList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, j, b, rfl⟩
  · obtain ⟨i, j, σb, q, bF, bB, hrep⟩ := long_cover N hlam L0 inc0 C rfl rfl rfl Δ Θ Λ
      hΔ (le_max_right _ _) rfl hK op hopv hcov LF hρm'
      (fun q σ => lt_of_lt_of_le hΔamp (hamin' (q, σ)))
      (fun q σ => le_trans (hΘ₀ (q, σ)) (le_max_left _ _)) V curve start finish h
      (hincr V curve start finish h) (not_le.mp hshort)
    refine ⟨_, List.mem_append_right _ ?_, hrep⟩
    simp only [longList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨i, j, σb, ?_, q, bF, bB, rfl⟩
    cases σb <;> simp

#print axioms power_increment_catalog_core

include hm hcen L0 in
/-- A nozero box with nonzero time exponent, small tolerance and a literal chart
presentation has a finite terminal catalog. -/
theorem nozero_power_catalog_core (hε : 0 < ε) (hlam : N.clockPower ≠ 0)
    (hsmall : 3 * ε * N.factor.field.bound / m < N.factor.radius / 2)
    (hερ : ε ≤ N.factor.radius / 2) :
    Nonempty (TerminalPieceCatalog P) := by
  have hl : 0 < |(N.clockPower : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam)
  refine power_increment_catalog_core N L0 hε hlam (2 * ε * |(N.clockPower : ℝ)| / m)
    (by positivity) ?_ hερ ?_
  · have e : 3 / 2 * (2 * ε * |(N.clockPower : ℝ)| / m) * N.factor.field.bound /
        |(N.clockPower : ℝ)| = 3 * ε * N.factor.field.bound / m := by
      field_simp
    rw [e]; exact hsmall
  · intro V curve start finish h t₁ h₁ t₂ h₂
    exact nozero_clock_increment N hlam V h.degree curve start finish (fun s _ => h.solution s)
      h.admissible hm center hcen h₁ h₂

#print axioms nozero_power_catalog_core

end Hilbert16.BoxKernels
