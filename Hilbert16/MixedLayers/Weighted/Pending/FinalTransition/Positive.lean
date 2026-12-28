import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.BallBound
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.BallControls
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Scalar
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.ShiftPerturb
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Terms
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Threshold
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.FinalJetReserve
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.PlanRoom
/-! # Final transition estimates at a nonnegative chart charge -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

set_option maxHeartbeats 2000000 in
theorem positive_eventually (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hb : X.binLimit ≤ t.band.val)
    (hν : 0 ≤ X.charge t.prefixValues) (hmem : X.charge t.prefixValues ∈ X.chargeSet) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let ν := X.charge t.prefixValues
  let p := X.finalBin t.prefixValues
  let P := X.basePres ν hν
  let Q := widePres X ν hν p
  let cut : ℝ := max 0 t.budget + 1
  let terms := ((X.plan array R').truncation t ht).terms
  let nmax := maxDerivativeLength (X.plan array R').working
  let Nw := P.matchDegree t.band.val t.band.isLt.le t.prefixValues +
    P.transitionDegree t.band.val t.band.isLt t.prefixValues cut + 1
  let mass : ℝ := ∑ s, ∑ l, |P.exponent s l|
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨rhoZ, MZ, hrhoZ, hzero⟩ := X.final_zero_section_bound ν hν p
  have hMZ : 0 ≤ MZ := by
    have hh := hzero (fun i => (b i : ℂ)) X.germ_mem_boxRoom
      (0, fun i => (b i : ℂ)) (fun _ => by simpa using hrhoZ.le) (by simpa using hrhoZ.le)
    exact (norm_nonneg _).trans hh.2
  let rho : ℝ := min (rhoZ / 2) 1
  have hrho : 0 < rho := lt_min (half_pos hrhoZ) zero_lt_one
  have hrho1 : rho ≤ 1 := min_le_right _ _
  have hrhoHalf : rho ≤ rhoZ / 2 := min_le_left _ _
  have hfive : (5 / 4) * rho ≤ rhoZ := by linarith
  obtain ⟨Kf, hKf0, hKf⟩ := X.laterFactor_bound ν hν
  obtain ⟨Cmot, hCmot, hmotion⟩ := ball_controls X ν hν
  let Acoeff : ℝ := (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) - (nmax : ℝ) * Real.log rho +
    (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log Cmot + 1)
  let ccoeff : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  obtain ⟨muMin, hmu, hmu_le⟩ := minimum_exponent P
  let epsErr : ℝ := muMin / (2 * (1 + mass))
  have heps : 0 < epsErr := by dsimp [epsErr]; positivity
  let logTerm : ℝ := if Kf = 0 then 0 else max 0 (Real.log (Kf / (rho / 4)))
  have hlogSmall : Kf * Real.exp (-logTerm) ≤ rho / 4 :=
    sameStage_logTerm_small Kf (rho / 4) logTerm (by positivity) hKf0 rfl
  let Rneed : ℝ := max rho ((2 / muMin) * (mass * rho + logTerm))
  have hRneedRho : rho ≤ Rneed := le_max_left _ _
  have hRneed0 : 0 ≤ Rneed := hrho.le.trans hRneedRho
  have hRneedClear : mass * rho + logTerm ≤ (muMin / 2) * Rneed := by
    have hinv : (muMin / 2) * (2 / muMin) = 1 := by field_simp
    calc mass * rho + logTerm = ((muMin / 2) * (2 / muMin)) * (mass * rho + logTerm) := by rw [hinv, one_mul]
      _ = (muMin / 2) * ((2 / muMin) * (mass * rho + logTerm)) := by ring
      _ ≤ (muMin / 2) * Rneed := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨Kabs, H₀, hKabs, hH₀, hfringe⟩ :=
    fringe_threshold X array R' T E' t Rneed epsErr Acoeff ccoeff hRneed0 heps
  let Cshift : ℝ := Kf * Real.exp (mass * rho)
  let dropped := Q.droppedPairs t.band.val t.band.isLt t.prefixValues cut
    (Q.transitionDegree t.band.val t.band.isLt t.prefixValues cut)
  let Cpre : ℝ := (1 + (4 / 3 : ℝ) ^ Q.count) * MZ *
    (max 1 Cshift / rho) ^ Nw * (dropped.card : ℝ)
  have hCpre : 0 ≤ Cpre := by dsimp [Cpre]; positivity
  let Kfinal : ℝ := Kabs * Cpre * Real.exp (cut * rho)
  have hcut_terms : ∀ c ∈ terms, c < cut := (X.plan array R').truncation_terms t ht
  have hcover : ∀ c, c < cut →
      (∃ β, P.Matches (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) β) → c ∈ terms :=
    fun c hc hβ => term_of_match X array R' t ht ν hν hmem c hc hβ
  have hside := sameStage_pres_sideWeight_le X array R' t ht hν
  have hreserve := X.final_transition_jet_reserve array R' ht hν hb
  change 16 * ((Nw : ℝ) + (nmax : ℝ) * ((m : ℝ) + 1)) * mass ≤
    (X.plan array R').working.minimumSideWeight at hreserve
  have hfour : 4 * ((Nw : ℝ) * mass) ≤ (X.plan array R').working.minimumSideWeight := by
    have hNw : (0 : ℝ) ≤ Nw := Nat.cast_nonneg _
    have hrest : 0 ≤ (nmax : ℝ) * ((m : ℝ) + 1) := by positivity
    nlinarith [mul_nonneg hrest hmass0, mul_nonneg hNw hmass0]
  refine ⟨Kfinal, H₀, hH₀, ?_⟩
  intro Knew H hKnew hcomp i wd hwd z hz hready
  have hready₀ : H₀.Ready (T.test i).path z.re := fun e he => hready e (hcomp e he)
  obtain ⟨hplan, hscaleEq, hscales, hReGe, herr, habsorb⟩ := hfringe i z hz hready₀
  let T' := T.test i
  let geom := T'.geometry
  let x0 := T'.input z
  let Lj := T'.path.referenceLog t.band z.re
  let Rej := ((geom.determination t.sign t.band).scale t.band z).re
  change ∀ l, flagScales X.baseExtension x0 l =
    (geom.determination t.sign t.band).scale l z at hscaleEq
  have hbox : complexOrdinaryPart x0 ∈ X.boxRoom := hplan.1
  have hRej : Rneed ≤ Rej := hReGe t.band le_rfl
  have hRej0 : 0 ≤ Rej := hRneed0.trans hRej
  have hLj1 : 1 < Lj := geom.reference_positive t.sign t.band t.band z.re hz.1.1
  have hmassErr : mass * geom.error.value z.re ≤ muMin / 2 := by
    have hh : mass / (2 * (1 + mass)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc mass * geom.error.value z.re ≤ mass * epsErr := mul_le_mul_of_nonneg_left herr hmass0
      _ = muMin * (mass / (2 * (1 + mass))) := by dsimp [epsErr]; ring
      _ ≤ muMin * (1 / 2) := mul_le_mul_of_nonneg_left hh hmu.le
      _ = muMin / 2 := by ring
  have hSide : P.sideWeight ≤ geom.sideWeight := hside.trans T'.side_weight_guard
  obtain ⟨hReSum, _⟩ := sameStage_re_sum_lower P T' t.sign t.band z hz muMin Rneed hmu hRneed0
    hmu_le hReGe hmassErr hSide
  have hcenter : ∀ s, t.band.val ≤ flagFirstIndex (P.exponent s) → mass * rho + logTerm ≤
      ∑ l, P.exponent s l * (flagScales X.baseExtension x0 l).re := by
    intro s hs
    exact hRneedClear.trans (by simpa only [hscaleEq] using hReSum s hs)
  let theta : ℝ := mass / geom.sideWeight
  let thetaNw : ℝ := theta * (Nw : ℝ)
  have htheta0 : 0 ≤ theta * Rej := mul_nonneg (div_nonneg hmass0 geom.sideWeight_positive.le) hRej0
  have htheta : thetaNw ≤ 1 / 4 := by
    have hh := hfour.trans T'.side_weight_guard
    dsimp [thetaNw, theta]
    rw [div_mul_eq_mul_div, div_le_iff₀ geom.sideWeight_positive]
    nlinarith
  have hshift0 : ∀ s, ‖flagShiftFrom X.baseExtension (t.band.val + 1) (P.exponent s) x0‖ ≤
      Real.exp (theta * Rej) :=
    fun s => shift_at_fringe P T' t.sign t.band z hz hscaleEq
      (fun l hl => hRneed0.trans (hReGe l hl)) s
  let Wscale := Real.exp (Lj + 1)
  have hWscale : 1 ≤ Wscale := by
    change 1 ≤ Real.exp (Lj + 1)
    calc 1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Lj + 1) := Real.exp_le_exp.mpr (by linarith)
  let Rball : ℝ := rho / (Cmot * Wscale) ^ (m + 1)
  have hRball : 0 < Rball := by dsimp [Rball]; positivity
  have hRballRho : Rball ≤ rho := by
    exact div_le_self hrho.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCmot hWscale))
  have hRball1 : Rball ≤ 1 := hRballRho.trans hrho1
  have hcontrols := hmotion t.band Wscale rho Kf logTerm theta Rej x0 hWscale hrho hrho1 hKf0
    hbox (fun l hl => by rw [hscaleEq]; exact hscales l hl) hlogSmall hKf hcenter hshift0
  obtain ⟨hana, hnear⟩ := ball_bound X ν hν p t.band t.prefixValues cut terms
    rhoZ MZ rho Cshift theta Rej x0 (Metric.ball x0 Rball) hrho hrho1 hMZ (by dsimp [cut]; positivity)
    hfive hbox hzero hcut_terms hcover (hRneedRho.trans hRej) htheta0 (congrArg Complex.re (hscaleEq t.band)) hcontrols
  let g := remainder X array R' t ht hν
  let Mball : ℝ := Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho))
  have hMball0 : 0 ≤ Mball :=
    mul_nonneg (mul_nonneg hCpre (Real.exp_pos _).le) (Real.exp_pos _).le
  have hlen : wd.length ≤ nmax := Finset.le_sup hwd
  have hcauchy : ‖complexIndependentJet wd g x0‖ ≤ Mball * (((nmax : ℝ) + 1) / Rball) ^ nmax :=
    jet_bound_of_ball hRball hRball1 hMball0 hana hnear nmax wd hlen
  have hExp : (((nmax : ℝ) + 1) / Rball) ^ nmax = Real.exp (Acoeff + ccoeff * Lj) := by
    exact cauchy_exp nmax rho Cmot Lj hrho hCmot
  rw [hExp] at hcauchy
  have hmaj := budget_majorant t.budget cut thetaNw rho Rej Acoeff ccoeff Lj Kabs Cpre
    rfl htheta hRej0 hKabs hCpre habsorb
  have hjet := laterJet_eqOn (agreement_open X array R')
    (transition_eqOn X array R' t ht harray hpres hj hb hν) wd hplan
  rw [hjet]
  calc ‖complexIndependentJet wd g x0‖ ≤ Mball * Real.exp (Acoeff + ccoeff * Lj) := hcauchy
    _ ≤ Kfinal * Real.exp (-t.budget * Rej) := hmaj
    _ ≤ Knew * Real.exp (-t.budget * Rej) :=
      mul_le_mul_of_nonneg_right hKnew (Real.exp_pos _).le

end Hilbert16.MixedLayers.FinalTransitionProof
