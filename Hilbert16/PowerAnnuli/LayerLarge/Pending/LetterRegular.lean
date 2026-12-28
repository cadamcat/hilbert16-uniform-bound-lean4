import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.LetterDef
import Hilbert16.PowerAnnuli.LayerLarge.PTrim
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LetterAnalytic
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PTrimInverse
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Long.LongTerminal
import Hilbert16.PowerAnnuli.Long.StepRev
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Residual layer letters are regular at the finish: `lyMismatch_regular`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

/- Proof sketch. Closest template: the proof of `AnnularResidual.addMismatch_regular`
(Additive/Pending/LetterRegular.lean), the same argument for the residual additive letter. Also: the regularity half of `LongLetterData.long_terminal_subarc`
(Long/LongTerminal.lean), with the product-step trim map in place of `trimMap`. With the right
endpoint `z` varying, the left readings `B, C, O, T_L, u_L` and the forward trim value
`y_F = opF.value (argsF x)` are constant (`hconst` there), and the mismatch is
`F (Θ z, Υ z)` with `Θ, Υ` the clock and state slots of chart `j` and
`F (T, u) = log u + opB.value (argsBRaw B C O T u) - log u_L - κ inc₂ B C O T_L T -
R.solution (kargRaw B C O T_L u_L T y_F) 1` (`mismatch`, `output`, `outRaw`, `kargs`,
`LayerRoom.kernel_transfer`; `kargRaw` does not read `u_R`). `F` is analytic at
`(Θ z₀, Υ z₀)` (`lyLetter_analytic`-type facts at the base point: `opB.analytic` on the ball,
`R.transfer_analytic` on `R.domain`, `inc₂` analytic in `T` near `T_R`). On the state slice,
near `u₀ = Υ z₀`, `opB.value (argsBRaw B C O T₀ u) = ptotal n (pstartStep n (argsBRaw …))`
(`hopB`, ball open) and `pstartStep n (argsBRaw B C O T₀ (exp v)) = (stepDataOf N).ptrimPar π ℓ χ O v`
with `π = B (T₂ - T₀) logSlope (T₂ / T₀) / n`, `ℓ = log (T₂ / T₀) / n`,
`χ_j = C_j T₀^{a_j}` (`pstartStep`, `lgArgsRaw`, `(stepDataOf N).e = 0` by `hm`,
`β_j = b_j`, `Real.rpow_def_of_pos`); so `F (T₀, u) = ptrimMap n π ℓ χ O (log u) - const`, whose
derivative is `d · u⁻¹ ≠ 0` by `ptrimMap_hasDerivAt_ne` with `hseq`. Conclude with
`literal_chart_regular` exactly as there (`dΘ w = 0`, `dΥ w ≠ 0`). -/
set_option maxHeartbeats 2000000 in
/-- With state power one, the first product step of a backward trim argument is
the product-step trim at the logarithmic right state. -/
private theorem pstartStep_argsB_eq (G : LyLetterData N) (hm : N.statePower = 1)
    (B : ℝ) (Cf : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    {T u : ℝ} (hu : 0 < u) (n : ℕ) :
    StepData.pstartStep n (G.argsBRaw B Cf O T u) =
      (stepDataOf N).ptrimPar
        (B * (G.T₂ B T - T) * logSlope (G.T₂ B T / T) / n)
        (Real.log (G.T₂ B T / T) / n)
        (fun j => Cf j * Real.rpow T ((N.profiles.clockPower j : ℝ))) O
        (Real.log u) := by
  set S := stepDataOf N
  have he : S.e = 0 := by
    show (N.statePower : ℝ) - 1 = 0
    rw [hm]
    norm_num
  have hratio : G.T₂ B T * Real.rpow T ((-1 : ℚ) : ℝ) = G.T₂ B T / T := by
    have hcast : ((-1 : ℚ) : ℝ) = (-1 : ℝ) := by norm_num
    rw [hcast, Real.rpow_eq_pow, Real.rpow_neg_one]
    exact (div_eq_mul_inv (G.T₂ B T) T).symm
  have hβexp (j : Fin N.profiles.count) :
      Real.exp (S.β j * Real.log u) = Real.rpow u ((N.profiles.statePower j : ℝ)) := by
    have hβ : S.β j = (N.profiles.statePower j : ℝ) := by
      unfold S stepDataOf
      rfl
    rw [hβ, Real.rpow_eq_pow, Real.rpow_def_of_pos hu, mul_comm]
  apply clockPar_ext
  · simp only [StepData.pstartStep, StepData.ptrimPar, LyLetterData.argsBRaw, lgArgsRaw,
      cpInc_clockPar, cpRatio_clockPar, he, hratio, zero_mul, Real.exp_zero, mul_one]
  · simp only [StepData.pstartStep, StepData.ptrimPar, LyLetterData.argsBRaw, lgArgsRaw,
      cpRatio_clockPar, hratio]
  · funext j
    simp only [StepData.pstartStep, StepData.ptrimPar, LyLetterData.argsBRaw, lgArgsRaw,
      cpStart_clockPar, hβexp]
  · simp only [StepData.pstartStep, StepData.ptrimPar, LyLetterData.argsBRaw, lgArgsRaw,
      cpOrd_clockPar]

set_option maxHeartbeats 2000000 in
/-- The mismatch of a residual layer letter at an actual subarc in its base
has nonzero derivative in the right endpoint, provided the backward chain at
the finish is admitted with its parameters after `n` steps. -/
theorem LyLetterData.lyMismatch_regular (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hc : N.clockPower = 1) (hm : N.statePower = 1) {n : ℕ} (hn : 0 < n)
    (hopB : ∀ w ∈ ball G.opB.center G.opB.radius, w ∈ (stepDataOf N).popDom n ∧
      G.opB.value w = (stepDataOf N).ptotal n (StepData.pstartStep n w))
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      G.base L0 i j)
    (hseq : ∀ m ≤ n, (stepDataOf N).pseq (StepData.pstartStep n (G.argsB L0 j
      (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))) m ∈
        (stepDataOf N).pparams) :
    fderiv ℝ (fun z => G.mismatch L0 i j
      (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) z))) (curve finish) ≠ 0 := by
  have hV := h.degree
  set eL := curve start with heL
  set z₀ := curve finish with hz₀
  set xOf := fun z : Plane =>
    Fin.append (annLetterParam L0 N V) (endpointPair eL z) with hxOf
  set φ : Plane → ℝ := fun z => G.mismatch L0 i j (xOf z) with hφ
  suffices fderiv ℝ φ z₀ ≠ 0 by simpa [hφ, hxOf, heL, hz₀] using this
  set xl := xOf z₀ with hxl
  have hb' : xl ∈ G.base L0 i j := by simpa [hxl, hxOf, heL, hz₀] using hb
  have hpre : xl ∈ G.preSet L0 i j := hb'.1
  have hdom : G.kargs L0 i j xl ∈ G.R.domain := hb'.2
  have hfin : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region :=
    h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hch := (chartSet_ann_iff L0 N V i j eL z₀).mp hpre.1.1
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ :=
    literal_chart_regular L0 V hV j z₀ hfin hch.2
  set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
  set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
  set Bv := rdB L0 N.profiles.count N.factor.ordinaryCount xl with hBv
  set Cv := rdC L0 N.profiles.count N.factor.ordinaryCount xl with hCv
  set Ov := rdO L0 N.profiles.count N.factor.ordinaryCount xl with hOv
  set TLv := rdClockL L0 N.profiles.count N.factor.ordinaryCount i xl with hTLv
  set uLv := rdStateL L0 N.profiles.count N.factor.ordinaryCount i xl with huLv
  set yF := G.opF.value (G.argsF L0 i xl) with hyF
  have hconst : ∀ z : Plane,
      rdB L0 N.profiles.count N.factor.ordinaryCount (xOf z) = Bv ∧
      rdC L0 N.profiles.count N.factor.ordinaryCount (xOf z) = Cv ∧
      rdO L0 N.profiles.count N.factor.ordinaryCount (xOf z) = Ov ∧
      rdClockL L0 N.profiles.count N.factor.ordinaryCount i (xOf z) = TLv ∧
      rdStateL L0 N.profiles.count N.factor.ordinaryCount i (xOf z) = uLv ∧
      rdClockR L0 N.profiles.count N.factor.ordinaryCount j (xOf z) = Θ z ∧
      rdStateR L0 N.profiles.count N.factor.ordinaryCount j (xOf z) = Υ z := by
    intro z
    refine ⟨by simp [hBv, hxl, hxOf], by simp [hCv, hxl, hxOf], by simp [hOv, hxl, hxOf], ?_, ?_, ?_, ?_⟩
    · simp only [hTLv, rdClockL, tgBI, hxl, hxOf, chL_ann]
    · simp only [huLv, rdStateL, tgBI, hxl, hxOf, chL_ann]
    · simp only [rdClockR, tgBJ, chR_ann, hΘdef, hxOf]; rfl
    · simp only [rdStateR, tgBJ, chR_ann, hΥdef, hxOf]; rfl
  have hΘd : HasFDerivAt Θ dΘ z₀ := by simpa [hΘdef] using hΘ
  have hΥd : HasFDerivAt Υ dΥ z₀ := by simpa [hΥdef] using hΥ
  have hT0pos : 0 < Θ z₀ := by
    have hh : 0 < rdClockR L0 N.profiles.count N.factor.ordinaryCount j (xOf z₀) := by
      simpa [hxl] using hpre.1.2.2.2.1
    rw [(hconst z₀).2.2.2.2.2.1] at hh
    exact hh
  have hu0pos : 0 < Υ z₀ := by
    have hh : 0 < rdStateR L0 N.profiles.count N.factor.ordinaryCount j (xOf z₀) := by
      simpa [hxl] using hpre.1.2.2.2.2
    rw [(hconst z₀).2.2.2.2.2.2] at hh
    exact hh
  have hargB : G.argsB L0 j xl ∈ ball G.opB.center G.opB.radius := by
    have hbig := hpre.2
    simp only [mem_ofPred_eq] at hbig
    exact hbig.2.2.2.2.2.2.2.2.2.1
  have hargsB_eq : G.argsB L0 j xl = G.argsBRaw Bv Cv Ov (Θ z₀) (Υ z₀) := by
    simp only [LyLetterData.argsB]
    rw [(hconst z₀).2.2.2.2.2.1, (hconst z₀).2.2.2.2.2.2]
  have hform (z : Plane) :
      φ z = Real.log (Υ z) + G.opB.value (G.argsBRaw Bv Cv Ov (Θ z) (Υ z)) -
        Real.log uLv - sgnB G.κ * G.inc₂ Bv Cv Ov TLv (Θ z) -
        G.R.kernel.transfer (G.kargRaw Bv Cv Ov TLv uLv (Θ z) yF) := by
    obtain ⟨hB, hC, hO, hTL, huL, hTR, hUR⟩ := hconst z
    have hAF : G.argsF L0 i (xOf z) = G.argsF L0 i xl := by
      simp only [LyLetterData.argsF, LyLetterData.argsFRaw]
      rw [hB, hC, hO, hTL, huL, hBv, hCv, hOv, hTLv, huLv]
    simp only [hφ, LyLetterData.mismatch, LyLetterData.output, LyLetterData.outRaw,
      LyLetterData.kargs, LyLetterData.argsB, hB, hC, hO, hTL, huL, hTR, hUR, hAF, hyF]
  have hxan : AnalyticAt ℝ xOf z₀ := by
    rw [hxOf]
    refine genAppend_analytic analyticAt_const ?_
    refine AnalyticAt.pi fun idx => ?_
    fin_cases idx
    · simp only [endpointPair]; exact analyticAt_const
    · simp only [endpointPair]; exact analyticAt_const
    · simp only [endpointPair]; exact analyticAt_fst
    · simp only [endpointPair]; exact analyticAt_snd
  have hφan : AnalyticAt ℝ φ z₀ := by
    have hmismatch : AnalyticAt ℝ (G.mismatch L0 i j) xl :=
      ((G.lyLetter_analytic L0 i j).2.2 xl hpre).sub
        ((G.R.transfer_analytic _ hdom).comp ((G.lyLetter_analytic L0 i j).2.1 xl hpre))
    rw [hφ]
    refine (hmismatch.comp hxan).congr ?_
    filter_upwards with z
    rfl
  set pcoord := A.parameter V with hp
  set g : Plane → Plane := fun z => P.coordinate (Fin.append pcoord (planeCoordinates z)) with hg
  have hgan : AnalyticAt ℝ g z₀ := by simpa [hg, hp] using P.coordinate_analytic pcoord z₀ hfin
  have hbij : Function.Bijective (fderiv ℝ g z₀) := by
    simpa [hg, hp] using P.chart_regular pcoord z₀ hfin
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective (fderiv ℝ g z₀)
    (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)
  have hstrict : HasStrictFDerivAt g (e : Plane →L[ℝ] Plane) z₀ := by
    simpa only [hg, e, ContinuousLinearEquiv.coe_ofBijective] using hgan.hasStrictFDerivAt
  set ρ : Plane → Plane := hstrict.localInverse g e z₀ with hρ
  have hleft : ∀ᶠ z in 𝓝 z₀, ρ (g z) = z := by simpa [hρ] using hstrict.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (g z₀), g (ρ y) = y := by simpa [hρ] using hstrict.eventually_right_inverse
  have hρ0 : ρ (g z₀) = z₀ := by simpa [hρ] using hstrict.localInverse_apply_image
  have hρt : Tendsto ρ (𝓝 (g z₀)) (𝓝 z₀) := by simpa [hρ] using hstrict.localInverse_tendsto
  have hnear : ∀ᶠ z in 𝓝 z₀,
      Fin.append pcoord (planeCoordinates z) ∈ P.region ∧
        Fin.append (L0.param V) (planeCoordinates z) ∈ (L0.chart j).graph.base := by
    have hpc : Continuous (fun z : Plane => Fin.append (L0.param V) (planeCoordinates z)) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      refine (genAppend_analytic (f := fun _ : Plane => L0.param V) analyticAt_const ?_).continuousAt
      refine AnalyticAt.pi fun idx => ?_
      fin_cases idx
      · exact analyticAt_fst
      · exact analyticAt_snd
    exact Filter.Eventually.and
      ((P.region_fiber_open pcoord).mem_nhds (by simpa [hp] using hfin))
      (hpc.continuousAt.preimage_mem_nhds ((L0.chart j).graph.base_open.mem_nhds hch.2))
  have hslots : ∀ᶠ z in 𝓝 z₀, Θ z = (g z).1 ∧ Υ z = (g z).2 := by
    filter_upwards [hnear] with z hz
    constructor
    · simpa [hΘdef, hg, hp] using L0.slot_clock V hV j z hz.1 hz.2
    · simpa [hΥdef, hg, hp] using L0.slot_state V hV j z hz.1 hz.2
  have hslot0 : Θ z₀ = (g z₀).1 ∧ Υ z₀ = (g z₀).2 := by simpa using mem_of_mem_nhds hslots
  have hΘ0 : Θ z₀ = (g z₀).1 := hslot0.1
  have hΥ0 : Υ z₀ = (g z₀).2 := hslot0.2
  have hgz : g z₀ = (Θ z₀, Υ z₀) := Prod.ext hΘ0.symm hΥ0.symm
  have hslotρ : ∀ᶠ y in 𝓝 (g z₀), Θ (ρ y) = y.1 ∧ Υ (ρ y) = y.2 := by
    filter_upwards [hρt.eventually hslots, hright] with y hs hr
    rw [hr] at hs
    exact hs
  set S := stepDataOf N with hS
  set π : ℝ := Bv * (G.T₂ Bv (Θ z₀) - Θ z₀) * logSlope (G.T₂ Bv (Θ z₀) / Θ z₀) / n with hπ
  set ℓ : ℝ := Real.log (G.T₂ Bv (Θ z₀) / Θ z₀) / n with hℓ
  set χ : Space N.profiles.count :=
    fun j => Cv j * Real.rpow (Θ z₀) ((N.profiles.clockPower j : ℝ)) with hχ
  set C₀ : ℝ := Real.log uLv + sgnB G.κ * G.inc₂ Bv Cv Ov TLv (Θ z₀) +
    G.R.kernel.transfer (G.kargRaw Bv Cv Ov TLv uLv (Θ z₀) yF) with hC₀
  have hstart : StepData.pstartStep n (G.argsB L0 j xl) =
      S.ptrimPar π ℓ χ Ov (Real.log (Υ z₀)) := by
    rw [hargsB_eq]
    simpa only [hπ, hℓ, hχ, hS] using pstartStep_argsB_eq G hm Bv Cv Ov hu0pos n
  have hseq' : ∀ m ≤ n, S.pseq (S.ptrimPar π ℓ χ Ov (Real.log (Υ z₀))) m ∈ S.pparams := by
    intro m hm
    rw [← hstart]
    simpa [hS, hxl, hxOf, heL, hz₀] using hseq m hm
  obtain ⟨dT, hdT, hdTne⟩ :=
    S.ptrimMap_hasDerivAt_ne hn π ℓ χ Ov (Real.log (Υ z₀)) hseq'
  set F : Plane → ℝ := fun y => φ (ρ y) with hF
  have hfun : φ =ᶠ[𝓝 z₀] fun z => F (Θ z, Υ z) := by
    filter_upwards [hleft, hslots] with z hz hs
    have hpair : (Θ z, Υ z) = g z := Prod.ext hs.1 hs.2
    simp only [hF, hpair, hz]
  have htend : Tendsto (fun u : ℝ => ((Θ z₀, u) : Plane)) (𝓝 (Υ z₀)) (𝓝 (g z₀)) := by
    rw [hgz, nhds_prod_eq]
    have hpair : Tendsto (fun u : ℝ => ((Θ z₀, id u) : Plane)) (𝓝 (Υ z₀))
        (𝓝 (Θ z₀) ×ˢ 𝓝 (Υ z₀)) :=
      tendsto_const_nhds.prodMk tendsto_id
    simpa [id_eq] using hpair
  have hslot_line : ∀ᶠ u in 𝓝 (Υ z₀),
      Θ (ρ (Θ z₀, u)) = Θ z₀ ∧ Υ (ρ (Θ z₀, u)) = u := by
    filter_upwards [htend.eventually hslotρ] with u hs
    exact hs
  have hcont : ContinuousAt (fun u : ℝ => G.argsBRaw Bv Cv Ov (Θ z₀) u) (Υ z₀) := by
    simpa [LyLetterData.argsBRaw] using
      (lgArgsRaw_analytic (aq := N.profiles.clockPower) (bq := N.profiles.statePower)
        (B := fun _ : ℝ => Bv) (τL := fun _ => Θ z₀) (uL := id) (τR := fun _ => G.T₂ Bv (Θ z₀))
        (Cf := fun _ => Cv) (O := fun _ => Ov) (x := Υ z₀)
        analyticAt_const (fun _ => analyticAt_const) (fun _ => analyticAt_const)
        analyticAt_const analyticAt_id analyticAt_const hT0pos hu0pos).continuousAt
  have hball0 : G.argsBRaw Bv Cv Ov (Θ z₀) (Υ z₀) ∈ ball G.opB.center G.opB.radius := by
    rw [← hargsB_eq]; exact hargB
  have hball_line : ∀ᶠ u in 𝓝 (Υ z₀),
      G.argsBRaw Bv Cv Ov (Θ z₀) u ∈ ball G.opB.center G.opB.radius :=
    hcont.preimage_mem_nhds (isOpen_ball.mem_nhds hball0)
  have hposu : ∀ᶠ u in 𝓝 (Υ z₀), 0 < u :=
    continuousAt_id.preimage_mem_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hu0pos)
  have hev : (fun u => F (Θ z₀, u)) =ᶠ[𝓝 (Υ z₀)]
      fun u => S.ptrimMap n π ℓ χ Ov (Real.log u) - C₀ := by
    filter_upwards [hslot_line, hball_line, hposu] with u hs hball hpos
    rw [hF]
    have hΘu : Θ (ρ (Θ z₀, u)) = Θ z₀ := hs.1
    have hΥu : Υ (ρ (Θ z₀, u)) = u := hs.2
    change φ (ρ (Θ z₀, u)) = _
    rw [hform (ρ (Θ z₀, u)), hΘu, hΥu, (hopB _ hball).2]
    have hst : StepData.pstartStep n (G.argsBRaw Bv Cv Ov (Θ z₀) u) =
        S.ptrimPar π ℓ χ Ov (Real.log u) := by
      simpa only [hπ, hℓ, hχ, hS] using pstartStep_argsB_eq G hm Bv Cv Ov hpos n
    rw [hst]
    simp only [StepData.ptrimMap, hC₀, hS]
    ring
  have hslice' : HasDerivAt (fun u => F (Θ z₀, u)) (dT * (Υ z₀)⁻¹) (Υ z₀) := by
    have hlog : HasDerivAt (fun u => S.ptrimMap n π ℓ χ Ov (Real.log u))
        (dT * (Υ z₀)⁻¹) (Υ z₀) :=
      hdT.comp (Υ z₀) (Real.hasDerivAt_log hu0pos.ne')
    exact (hlog.sub_const C₀).congr_of_eventuallyEq hev
  have hφd : HasFDerivAt φ (fderiv ℝ φ z₀) z₀ := hφan.differentiableAt.hasFDerivAt
  have hρd : HasFDerivAt ρ (e.symm : Plane →L[ℝ] Plane) (g z₀) := by
    simpa [hρ] using hstrict.to_localInverse.hasFDerivAt
  have hFd0 : HasFDerivAt F ((fderiv ℝ φ z₀).comp (e.symm : Plane →L[ℝ] Plane)) (g z₀) := by
    have hφd' : HasFDerivAt φ (fderiv ℝ φ z₀) (ρ (g z₀)) := by simpa [hρ0] using hφd
    have hcomp := hφd'.comp (g z₀) hρd
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp [hF]
  set DF := fderiv ℝ F (g z₀) with hDF
  have hFderiv : HasFDerivAt F DF (g z₀) := by
    simpa [hDF] using hFd0.differentiableAt.hasFDerivAt
  have hFd : HasFDerivAt F DF (Θ z₀, Υ z₀) := by
    rw [← hgz]
    exact hFderiv
  have hline : HasDerivAt (fun u => F (Θ z₀, u)) (DF ((0 : ℝ), (1 : ℝ))) (Υ z₀) := by
    have hl : HasDerivAt (fun u : ℝ => ((Θ z₀, u) : Plane)) ((0 : ℝ), (1 : ℝ)) (Υ z₀) :=
      (hasDerivAt_const (Υ z₀) (Θ z₀)).prodMk (hasDerivAt_id (Υ z₀))
    exact (hFd.comp_hasDerivAt (Υ z₀) hl).congr_of_eventuallyEq (by
      filter_upwards with u
      rfl)
  have hDF01 : DF ((0 : ℝ), (1 : ℝ)) = dT * (Υ z₀)⁻¹ := hline.unique hslice'
  have hcomp : HasFDerivAt (fun z => F (Θ z, Υ z)) (DF.comp (dΘ.prod dΥ)) z₀ :=
    HasFDerivAt.comp (g := F) (f := fun z => (Θ z, Υ z)) z₀ hFd (hΘd.prodMk hΥd)
  have hφcomp : HasFDerivAt φ (DF.comp (dΘ.prod dΥ)) z₀ := hcomp.congr_of_eventuallyEq hfun
  rw [hφcomp.fderiv]
  intro h0
  have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hw0,
    zero_apply] at hval
  have hsm : ((0 : ℝ), dΥ w) = dΥ w • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hsm, map_smul, hDF01, smul_eq_mul] at hval
  exact mul_ne_zero hwne (mul_ne_zero hdTne (inv_ne_zero hu0pos.ne')) hval

end Hilbert16.PowerAnnuli
