import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.JetBoundConst
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeSeriesInputSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RateIncrementSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ScaleSeriesSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesEuler
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFiniteSum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesGeometric
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesApprox
import Hilbert16.OwningSymbols.Pending.BandApproxAdd
import Hilbert16.OwningSymbols.Pending.BandApproxCongr
import Hilbert16.OwningSymbols.Pending.BandApproxConstant
import Hilbert16.OwningSymbols.Pending.BandApproxDeriv
import Hilbert16.OwningSymbols.Pending.BandApproxExp
import Hilbert16.OwningSymbols.Pending.BandApproxGrowth
import Hilbert16.OwningSymbols.Pending.BandApproxLater
import Hilbert16.OwningSymbols.Pending.BandApproxListSum
import Hilbert16.OwningSymbols.Pending.BandApproxMono
import Hilbert16.OwningSymbols.Pending.BandApproxMul
import Hilbert16.OwningSymbols.Pending.BandApproxPosPart
import Hilbert16.OwningSymbols.Pending.BandApproxScale
import Hilbert16.OwningSymbols.Pending.BandApproxSolve
import Hilbert16.OwningSymbols.Pending.BandApproxZero
import Hilbert16.OwningSymbols.Pending.FringeBoundClosure
import Hilbert16.OwningSymbols.Pending.FringeSmoothClosure
import Hilbert16.OwningSymbols.Pending.SymbolApproxNonpositive
import Hilbert16.OwningSymbols.Pending.SymbolLaterScaleApprox
import Hilbert16.OwningSymbols.Pending.SymbolScaleDerivGerms
import Hilbert16.OwningSymbols.Pending.SymbolScaleGerms
import Hilbert16.OwningSymbols.Pending.SymbolScaleJetGrowth
import Hilbert16.OwningSymbols.Pending.SymbolSeriesComplete
import Hilbert16.OwningSymbols.Pending.SymbolStageZeroCoef
import Hilbert16.OwningSymbols.Pending.TailSeriesRepParts
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# The band approximation of a dependent owning symbol

The owning symbol `D log W_i = -X`, `X = D Z_{i,i}`, read on representatives at the
lift of band `i`, is approximated on the owning fringe by its band series
`-A_i ∑_n B_i^n` for every cutoff up to one above a requested transition budget,
with any prescribed exponent loss once the side weight pays the growth of the
background children. The cutoff of a transition at budget `M` is the first
exponent of the series above `M` (at most `M + 1`), so that the loss can be taken
below the gap. Source: 04-calculus.tex:101–109,141–158,315–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The current scale `Z_{l,j}` at the input point of a fringe point, read at the lift of
band `j`. -/
def scaleGerm (C : PacketCore Tag F n b) (j l : Fin m) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) :
    ι → Bool → ℂ → ComplexSpace (n + k) → ℂ :=
  fun a sign z => repValue (bandScale C sign j l) ((E a).lift sign j) ((A.test a).input z)

/-- The current background `b_{l,j}` (the zero-prefix raw of the background atlas) at the
input point of a fringe point, read at the lift of band `j`. -/
def backgroundGerm (C : PacketCore Tag F n b) (j l : Fin m) {W : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) :
    ι → Bool → ℂ → ComplexSpace (n + k) → ℂ :=
  fun a sign z => repValue ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩) ((E a).lift sign j)
    ((A.test a).input z)

/-- The slot derivative `X = D Z_{i,i}` at the input point of a fringe point. -/
def scaleJetGerm (C : PacketCore Tag F n b) (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ :=
  fun a sign z => scaleSlotJet C sign i ((E a).lift sign i) ((A.test a).input z) slot

theorem TailSeries.CoefAgree.refl {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (s : TailSeries C D i hi) (c : ℝ) : s.CoefAgree s c :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ _ =>
    ⟨fun r => ⟨r, Filter.EventuallyEq.rfl⟩, fun r' => ⟨r', Filter.EventuallyEq.rfl⟩⟩⟩

/-- The slot derivative of the band scale is smooth near every point of a band room. -/
theorem scaleJetGerm_smooth (C : PacketCore Tag F n b) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (a : ι)
    (sign : Bool) (z : ℂ) (hz : z ∈ ((A.test a).geometry.room sign i).domain) :
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (A.test a).input z ∈ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (scaleJetGerm C i slot A E a sign z) U := by
  classical
  obtain ⟨_, r, _, hzW, htag, hd⟩ := ((E a).logarithm sign i i).locally_represented z hz
  have hne : Nonempty (RepresentativeAt (C.logarithm sign i i) ((E a).lift sign i)
      ((A.test a).input z)) :=
    ⟨⟨r, (hd z ⟨hzW, hz⟩).1, htag.trans ((E a).logarithm_lift sign i i)⟩⟩
  set r₀ := hne.some
  refine ⟨(C.logarithm sign i i).domain r₀.representative,
    (C.logarithm sign i i).domain_open _, r₀.contains, ?_⟩
  have hfun : scaleJetGerm C i slot A E a sign z = complexIndependentJet [slot]
      (fun y => Complex.exp ((C.logarithm sign i i).value r₀.representative y)) := by
    funext y
    simp only [scaleJetGerm, scaleSlotJet, repValue, dif_pos hne]
    rfl
  rw [hfun]
  exact independentJet_smooth ((C.logarithm sign i i).domain_open _)
    (((C.logarithm sign i i).smooth _).cexp) [slot]

namespace TailSeries

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- The first exponent of the support above `M`, or `M + 1` if there is none below. -/
def cutoffAbove (s : TailSeries C D i hi) (M : ℝ) : ℝ :=
  ((s.terms (M + 1)).filter (fun a => M < a)).fold min (M + 1) id

theorem lt_cutoffAbove (s : TailSeries C D i hi) (M : ℝ) : M < s.cutoffAbove M := by
  unfold cutoffAbove
  rw [Finset.lt_fold_min]
  refine ⟨by linarith, fun a ha => (Finset.mem_filter.mp ha).2⟩

theorem cutoffAbove_le (s : TailSeries C D i hi) (M : ℝ) : s.cutoffAbove M ≤ M + 1 := by
  unfold cutoffAbove
  rw [Finset.fold_min_le]
  exact Or.inl le_rfl

theorem cutoffAbove_le_of_mem (s : TailSeries C D i hi) (M : ℝ) {a : ℝ} (ha : a ∈ s.support)
    (hMa : M < a) : s.cutoffAbove M ≤ a := by
  unfold cutoffAbove
  rw [Finset.fold_min_le]
  by_cases h : a < M + 1
  · exact Or.inr ⟨a, Finset.mem_filter.mpr ⟨(s.mem_terms _ _).mpr ⟨ha, h⟩, hMa⟩, le_rfl⟩
  · exact Or.inl (not_lt.mp h)

end TailSeries

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
    SymbolTail C D q slot')
  (hsource : LaterSlotSources C D i hi slot σ)

include slot σ hsource in
/-- The stage scales approximate the current scales `Z_{l,i}` of the dependent nodes `l ≥ i`
once the stage depth reaches the last node: `Z_{l,i} = Z_{l,i+1} exp(rate increment)` with the
increments of positive order. Any loss is reached from small enough base losses.
Source: 04-calculus.tex:315–354. -/
theorem stageZ_bandApprox (N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
        (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E),
        (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives) →
        (∀ l, BandApprox A E (backgroundGerm C i l A E) (backgroundSeries C D i hi l) N η₀ c) →
        (∀ l (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode),
          BandApprox A E (scaleGerm C ⟨i.val + 1, hi⟩ l A E) (scaleSeries C D i hi l hl hdep)
            N η₀ c) →
        ∀ l, m ≤ d + l.val → i ≤ l → l ∉ Set.range F.freeNode →
          BandApprox A E (scaleGerm C i l A E) (stageZ C D i hi d l) N η c := by
  classical
  intro d
  induction d with
  | zero =>
    intro η hη
    exact ⟨1, one_pos, fun A E _ _ _ _ l hl => absurd hl (by have := l.isLt; omega)⟩
  | succ d ih =>
    intro η hη
    have hpos := fun l => rateIncrement_positive C D i hi (stageZ C D i hi d) l
    let δinc : Fin m → ℝ := fun l =>
      ((rateIncrement C D i hi (stageZ C D i hi d) l).exists_lower (hpos l)).choose
    have hδinc : ∀ l, 0 < δinc l := fun l =>
      ((rateIncrement C D i hi (stageZ C D i hi d) l).exists_lower (hpos l)).choose_spec.1
    let ηl : Fin m → ℝ := fun l =>
      min (η / (6 * (((rateIncrement C D i hi (stageZ C D i hi d) l).expTerms (hpos l) c : ℝ) + 1)))
        (min (c / 2) (δinc l / 2))
    have hηl : ∀ l, 0 < ηl l := fun l =>
      lt_min (div_pos hη (by positivity)) (lt_min (half_pos hc) (half_pos (hδinc l)))
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_min_image Finset.univ ηl ⟨i, Finset.mem_univ i⟩
    obtain ⟨η₁, hη₁, hIH⟩ := ih (ηl l₀) (hηl l₀)
    refine ⟨min (η / 3) (min (ηl l₀) η₁), lt_min (by positivity) (lt_min (hηl l₀) hη₁), ?_⟩
    intro W ι A E B hNW hbg hlat l hml hil hdep
    set η₀ := min (η / 3) (min (ηl l₀) η₁) with hη₀def
    have h01 : η₀ ≤ η / 3 := min_le_left _ _
    have h02 : η₀ ≤ ηl l₀ := (min_le_right _ _).trans (min_le_left _ _)
    have h03 : η₀ ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
    have hη₀pos : 0 < η₀ := lt_min (by positivity) (lt_min (hηl l₀) hη₁)
    have hRC := symbolSeries_repComplete C D i hi slot σ hsource
    have hparts := tailSeries_repComplete_parts (C := C) (D := D) (i := i) (hi := hi)
    -- the stage scales of the later dependent nodes
    have hZ : ∀ q, l < q → q ∉ Set.range F.freeNode →
        BandApprox A E (scaleGerm C i q A E) (stageZ C D i hi d q) N (ηl l₀) c := by
      intro q hq hqd
      refine hIH A E B hNW (fun l' => (hbg l').mono le_rfl h03 le_rfl)
        (fun l' hl' hd' => (hlat l' hl' hd').mono le_rfl h03 le_rfl) q ?_
        (le_trans hil hq.le) hqd
      have := Fin.lt_def.mp hq
      omega
    -- representatives at the next band
    have hnext : ∀ a sign z, z ∈ bandFringe A E a sign i →
        z ∈ ((A.test a).geometry.room sign ⟨i.val + 1, hi⟩).domain :=
      fun a sign z hz => (A.test a).geometry.fringe_overlap sign i hi hz.1
    have hscaleRep : ∀ a sign z q, z ∈ bandFringe A E a sign i →
        Nonempty (RepresentativeAt (bandScale C sign ⟨i.val + 1, hi⟩ q)
          ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)) := by
      intro a sign z q hz
      obtain ⟨_, r, _, hzW, htag, hd⟩ :=
        bandScale_local_coverage (E a) sign ⟨i.val + 1, hi⟩ q z (hnext a sign z hz)
      exact ⟨⟨r, hd z ⟨hzW, hnext a sign z hz⟩, htag⟩⟩
    -- increments of the later scales
    let gq : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun q a sign z y =>
      scaleGerm C i q A E a sign z y - scaleGerm C ⟨i.val + 1, hi⟩ q A E a sign z y
    have hq : ∀ q ∈ (Finset.univ.filter (l < ·)).toList,
        BandApprox A E (gq q) (stageZ C D i hi d q).posPart N (ηl l₀) c := by
      intro q hqL
      have hlq : l < q := (Finset.mem_filter.mp (Finset.mem_toList.mp hqL)).2
      obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := by
        refine ⟨d - 1, ?_⟩
        have := q.isLt
        have := Fin.lt_def.mp hlq
        omega
      by_cases hqd : q ∈ Set.range F.freeNode
      · obtain ⟨e, rfl⟩ := hqd
        have hz0 : stageZ C D i hi d (F.freeNode e) = TailSeries.zero C D i hi := by
          rw [hd']
          have no : ¬ (i ≤ F.freeNode e ∧ F.freeNode e ∉ Set.range F.freeNode) :=
            fun h => h.2 ⟨e, rfl⟩
          simp only [stageZ, scaleDescent, dif_neg no]
        rw [hz0]
        refine ((bandApprox_zero (A := A) (E := E) (D := D) (hi := hi)).posPart hparts.2.2.1
          hc).congr (fun a sign z hz => ?_) (TailSeries.CoefAgree.refl _ c)
        have h1 := (symbolScale_germs C (E a) sign i slot z hz.1.1).2.1 e
        have h2 := (symbolScale_germs C (E a) sign ⟨i.val + 1, hi⟩ slot z (hnext a sign z hz)).2.1 e
        filter_upwards [h1, h2] with y hy1 hy2
        have h0 : repValue (((TailSeries.zero C D i hi).coef 0).fn sign)
            ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z) y = 0 := by
          unfold repValue
          split <;> rfl
        simp only [gq, scaleGerm, h0]
        rw [hy1, hy2]
        ring
      · have hpp := (hZ q hlq hqd).posPart (hRC.2.2.1 d q) hc
        refine hpp.congr (fun a sign z hz => ?_) (TailSeries.CoefAgree.refl _ c)
        have h0 := (symbolStage_zeroCoef C D i hi sign ((E a).lift sign ⟨i.val + 1, hi⟩)
          ((A.test a).input z)).1 d' q (le_trans hil hlq.le) hqd (hscaleRep a sign z q hz)
        rw [← hd'] at h0
        filter_upwards [h0] with y hy
        simp only [gq, scaleGerm, hy]
    have hlist := bandApprox_listSum_scale (A := A) (E := E) (N := N) (η := ηl l₀) (c := c)
      ((Finset.univ.filter (l < ·)).toList) (fun q => (F.coefficient l q : ℂ)) gq
      (fun q => (stageZ C D i hi d q).posPart) hq
    -- the increment of the background
    have hbgRep : ∀ a sign z, z ∈ bandFringe A E a sign i →
        Nonempty (RepresentativeAt (C.background sign ⟨i.val + 1, hi⟩ l)
          ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z)) := by
      intro a sign z hz
      obtain ⟨_, r, _, hzW, htag, hd⟩ :=
        ((E a).background sign ⟨i.val + 1, hi⟩ l).locally_represented z (hnext a sign z hz)
      exact ⟨⟨r, (hd z ⟨hzW, hnext a sign z hz⟩).1,
        htag.trans ((E a).background_lift sign ⟨i.val + 1, hi⟩ l)⟩⟩
    let gb : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun a sign z y =>
      backgroundGerm C i l A E a sign z y - backgroundGerm C ⟨i.val + 1, hi⟩ l A E a sign z y
    have hb : BandApprox A E gb (backgroundSeries C D i hi l).posPart N (ηl l₀) c := by
      have hpp := ((hbg l).posPart (hRC.1 l) hc).mono le_rfl h02 le_rfl
      refine hpp.congr (fun a sign z hz => ?_) (TailSeries.CoefAgree.refl _ c)
      have h0 := (symbolStage_zeroCoef C D i hi sign ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z)).2 l (hbgRep a sign z hz)
      filter_upwards [h0] with y hy
      simp only [gb, hy, backgroundGerm, C.background_raw_identity]
    -- the rate increment and its exponential
    have hinc := hlist.add hb (hparts.2.2.2 _ _ _) (hparts.2.1 _ (hRC.1 l))
    have hincRC : (rateIncrement C D i hi (stageZ C D i hi d) l).RepComplete :=
      hRC.2.2.2.1 _ (hRC.2.2.1 d) l
    have hηll : ηl l₀ ≤ ηl l := hl₀ l (Finset.mem_univ l)
    have src := rateIncrement_source_controls C D i hi (stageZ C D i hi d)
      (fun q => (scaleDescent C D i hi (laterScaleInput C D i hi) d q).property) l
    have pay := seriesPowerControl src
    have control := seriesProductControl (scaleSeries_source_controls C D i hi l hil hdep)
      (tailSeriesExp_source_controls _ (hpos l) src)
    have hexp := BandApprox.exp (hpos l) hinc B hNW hincRC (hηl l₀).le (by positivity : (0 : ℝ) < η / 6)
      ((hηll.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hc))
      ((hηll.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
        (half_lt_self (hδinc l))) pay
    have hPη : ((rateIncrement C D i hi (stageZ C D i hi d) l).expTerms (hpos l) c : ℝ) *
        ηl l₀ ≤ η / 6 := by
      set P := ((rateIncrement C D i hi (stageZ C D i hi d) l).expTerms (hpos l) c : ℝ)
      have hP : 0 ≤ P := Nat.cast_nonneg _
      have h1 : ηl l₀ ≤ η / (6 * (P + 1)) := hηll.trans (min_le_left _ _)
      calc P * ηl l₀ ≤ (P + 1) * (η / (6 * (P + 1))) :=
            mul_le_mul (by linarith) h1 (hηl l₀).le (by positivity)
        _ = η / 6 := by field_simp
    have hexp' := hexp.mono le_rfl (show _ ≤ η / 3 by linarith) le_rfl
    have hmul := ((hlat l hil hdep).mono le_rfl h01 le_rfl).mul hexp' B hNW (by positivity)
      (by positivity) (by positivity : (0 : ℝ) < η / 3) hc.le control
    have hstage : stageZ C D i hi (d + 1) l = TailSeries.mul (scaleSeries C D i hi l hil hdep)
        (TailSeries.exp (rateIncrement C D i hi (stageZ C D i hi d) l) (hpos l) pay) control := by
      simp only [stageZ, scaleDescent, dif_pos (show i ≤ l ∧ l ∉ Set.range F.freeNode from ⟨hil, hdep⟩)]
      rfl
    rw [hstage]
    refine (hmul.congr (fun a sign z hz => ?_) (TailSeries.CoefAgree.refl _ c)).mono le_rfl
      (by linarith) le_rfl
    have h1 := (symbolScale_germs C (E a) sign i slot z hz.1.1).1 l hdep
    have h2 := (symbolScale_germs C (E a) sign ⟨i.val + 1, hi⟩ slot z (hnext a sign z hz)).1 l hdep
    filter_upwards [h1, h2] with y hy1 hy2
    have key : (((Finset.univ.filter (l < ·)).toList.map fun q =>
        (F.coefficient l q : ℂ) * gq q a sign z y).sum) =
        ∑ q, (F.coefficient l q : ℂ) *
          (scaleGerm C i q A E a sign z y - scaleGerm C ⟨i.val + 1, hi⟩ q A E a sign z y) := by
      rw [Finset.sum_map_toList, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h
      · rfl
      · rw [F.triangular l q (not_lt.mp h)]
        simp
    show scaleGerm C i l A E a sign z y = scaleGerm C ⟨i.val + 1, hi⟩ l A E a sign z y *
      Complex.exp ((((Finset.univ.filter (l < ·)).toList.map fun q =>
        (F.coefficient l q : ℂ) * gq q a sign z y).sum) + gb a sign z y)
    rw [key]
    simp only [scaleGerm, gb, backgroundGerm] at hy1 hy2 ⊢
    rw [hy1, hy2, ← Complex.exp_add]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

/-- The triangular system with the remainder `D Z_{l,i} - a - b X` itself bounded (the form
carried through the induction). Source: 04-calculus.tex:356–390. -/
theorem stageAB_bandApprox_strong (N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
        (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E),
        (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives) →
        (∀ l, BandApprox A E (backgroundGerm C i l A E) (backgroundSeries C D i hi l) (N + 1)
          η₀ c) →
        (∀ l (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode),
          BandApprox A E (scaleGerm C ⟨i.val + 1, hi⟩ l A E) (scaleSeries C D i hi l hl hdep)
            N η₀ c) →
        ∀ l, m ≤ d + l.val → i ≤ l →
          ∃ a₀ b₀ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ,
            BandApprox A E a₀ (stageAB C D i hi slot σ hsource d l).1 N η c ∧
            BandApprox A E b₀ (stageAB C D i hi slot σ hsource d l).2 N η c ∧
            FringeBound A E i (fun a sign z y =>
              complexIndependentJet [slot] (scaleGerm C i l A E a sign z) y - a₀ a sign z y -
                b₀ a sign z y * scaleJetGerm C i slot A E a sign z y) N (-(c - η)) := by
  classical
  intro d
  induction d with
  | zero =>
    intro η hη
    exact ⟨1, one_pos, fun A E B _ _ _ l hl => absurd hl (by have := l.isLt; omega)⟩
  | succ d ih =>
    intro η hη
    obtain ⟨η₁, hη₁, hIH⟩ := ih (η / 3) (by positivity)
    obtain ⟨ηZ, hηZ, hZ⟩ := stageZ_bandApprox C D i hi slot σ hsource N c hc m (η / 3) (by positivity)
    refine ⟨min (η / 6) (min η₁ ηZ), lt_min (by positivity) (lt_min hη₁ hηZ), ?_⟩
    intro W ι A E B hNW hbg hlat l hml hil
    set η₀ := min (η / 6) (min η₁ ηZ) with hη₀def
    have h01 : η₀ ≤ η / 6 := min_le_left _ _
    have h02 : η₀ ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h03 : η₀ ≤ ηZ := (min_le_right _ _).trans (min_le_right _ _)
    have hη₀ : 0 < η₀ := lt_min (by positivity) (lt_min hη₁ hηZ)
    have hFB := fringeBound_closure (E := E) (A := A) (i := i) N
    have hFS := fringeSmooth_closure (E := E) (A := A) (i := i)
    have hX : FringeSmooth A E i (scaleJetGerm C i slot A E) := fun a sign z hz =>
      scaleJetGerm_smooth C i slot A E a sign z hz.1.1
    have hZiS : ∀ q, FringeSmooth A E i (scaleGerm C i q A E) := by
      intro q a sign z hz
      obtain ⟨_, r, _, hzW, htag, hd⟩ := bandScale_local_coverage (E a) sign i q z hz.1.1
      exact hFS.2.2.2.2.2.2 _ _ _ ⟨⟨r, hd z ⟨hzW, hz.1.1⟩, htag⟩⟩
    have hDZiS : ∀ q, FringeSmooth A E i
        (fun a sign z => complexIndependentJet [slot] (scaleGerm C i q A E a sign z)) :=
      fun q => hFS.2.2.2.2.1 slot (hZiS q)
    have hzeroFB : ∀ κ, FringeBound A E i (fun _ _ _ _ => (0 : ℂ)) N κ := by
      intro κ
      refine ⟨0, ⟨[]⟩, fun e he => absurd he (List.not_mem_nil), fun a sign z _ _ => ?_⟩
      have h := jetBound_const (0 : ℂ) ((A.test a).input z) N
      simpa using h
    by_cases hfree : l ∈ Set.range F.freeNode
    · obtain ⟨e, rfl⟩ := hfree
      have hst : stageAB C D i hi slot σ hsource (d + 1) (F.freeNode e) =
          (TailSeries.constant C D i hi (freeSlotConstant (F := F) slot (F.freeNode e)),
            TailSeries.zero C D i hi) := by
        have free : F.freeNode e ∈ Set.range F.freeNode := ⟨e, rfl⟩
        simp only [stageAB, affineDescent, if_pos free]
      rw [hst]
      refine ⟨fun _ _ _ _ => freeSlotConstant (F := F) slot (F.freeNode e),
        fun _ _ _ _ => 0, bandApprox_constant _ hη.le, bandApprox_zero, ?_⟩
      refine hFB.2.2.2.2.2 (hzeroFB _) fun a sign z hz => ?_
      have h := (symbolScale_derivGerms C (E a) sign i slot z hz.1.1).2 e
      filter_upwards [h] with y hy
      simp only [scaleGerm] at hy ⊢
      rw [hy]
      ring
    have hdep := hfree
    let prev := affineDescent C D i hi slot σ hsource (laterScaleInput C D i hi) d
    have Zsrc : TailSeriesSourceControls (stageZ C D i hi m l) :=
      (scaleDescent C D i hi (laterScaleInput C D i hi) m l).property
    have payA := seriesProductControl Zsrc (tailSeriesAdd_source_controls _ _
      (laterLinearSources C D i hi l (fun q => (stageAB C D i hi slot σ hsource d q).1)
        (fun q => (prev q).property.1))
      (derivativeSeries_from_source_controls C D i hi slot σ hsource l))
    have payB := seriesProductControl Zsrc (tailSeriesAdd_source_controls _ _
      (laterLinearSources C D i hi l (fun q => (stageAB C D i hi slot σ hsource d q).2)
        (fun q => (prev q).property.2.1))
      (tailSeriesScale_source_controls (-1) _
        (tailSeriesEuler_source_controls (backgroundSeries C D i hi l)
          (fun v => ⟨fun _ => 1, fun _ => zero_lt_one,
            backgroundSeries_factorTransport C D i hi l v, backgroundSeries_backstep C D i hi l v⟩))))
    have hst : stageAB C D i hi slot σ hsource (d + 1) l =
        (TailSeries.mul (stageZ C D i hi m l)
          (TailSeries.add (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map
            fun q => TailSeries.scale (F.coefficient l q : ℂ) (stageAB C D i hi slot σ hsource d q).1))
            (derivativeSeries C D i hi slot σ hsource l)) payA,
         TailSeries.mul (stageZ C D i hi m l)
          (TailSeries.add (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map
            fun q => TailSeries.scale (F.coefficient l q : ℂ) (stageAB C D i hi slot σ hsource d q).2))
            (TailSeries.scale (-1) (backgroundSeries C D i hi l).euler)) payB) := by
      simp only [stageAB, affineDescent, if_neg hfree]
      rfl
    rw [hst]
    have hRC := symbolSeries_repComplete C D i hi slot σ hsource
    have hparts := tailSeries_repComplete_parts (C := C) (D := D) (i := i) (hi := hi)
    -- the current scale of `l`
    have hZl : BandApprox A E (scaleGerm C i l A E) (stageZ C D i hi m l) N (η / 3) c :=
      hZ A E B hNW (fun l' => (hbg l').mono (Nat.le_succ N) h03 le_rfl)
        (fun l' hl' hd' => (hlat l' hl' hd').mono le_rfl h03 le_rfl) l (by omega) hil hdep
    -- the later nodes
    have hIHq : ∀ q, l < q → ∃ a₀ b₀ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ,
        BandApprox A E a₀ (stageAB C D i hi slot σ hsource d q).1 N (η / 3) c ∧
        BandApprox A E b₀ (stageAB C D i hi slot σ hsource d q).2 N (η / 3) c ∧
        FringeBound A E i (fun a sign z y =>
          complexIndependentJet [slot] (scaleGerm C i q A E a sign z) y - a₀ a sign z y -
            b₀ a sign z y * scaleJetGerm C i slot A E a sign z y) N (-(c - η / 3)) := by
      intro q hq
      refine hIH A E B hNW (fun l' => (hbg l').mono le_rfl h02 le_rfl)
        (fun l' hl' hd' => (hlat l' hl' hd').mono le_rfl h02 le_rfl) q ?_ (le_trans hil hq.le)
      have := Fin.lt_def.mp hq
      omega
    let aq : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun q =>
      if h : l < q then (hIHq q h).choose else fun _ _ _ _ => 0
    let bq : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun q =>
      if h : l < q then (hIHq q h).choose_spec.choose else fun _ _ _ _ => 0
    have haq : ∀ q, l < q → BandApprox A E (aq q) (stageAB C D i hi slot σ hsource d q).1 N (η / 3) c := by
      intro q h
      simp only [aq, dif_pos h]
      exact (hIHq q h).choose_spec.choose_spec.1
    have hbq : ∀ q, l < q → BandApprox A E (bq q) (stageAB C D i hi slot σ hsource d q).2 N (η / 3) c := by
      intro q h
      simp only [bq, dif_pos h]
      exact (hIHq q h).choose_spec.choose_spec.2.1
    let rq : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun q a sign z y =>
      complexIndependentJet [slot] (scaleGerm C i q A E a sign z) y - aq q a sign z y -
        bq q a sign z y * scaleJetGerm C i slot A E a sign z y
    have hrq : ∀ q, l < q → FringeBound A E i (rq q) N (-(c - η / 3)) := by
      intro q h
      simp only [rq, aq, bq, dif_pos h]
      exact (hIHq q h).choose_spec.choose_spec.2.2
    have hrqS : ∀ q, l < q → FringeSmooth A E i (rq q) := fun q h =>
      hFS.2.2.1 (hFS.2.2.1 (hDZiS q) (haq q h).smooth) (hFS.2.1 (hbq q h).smooth hX)
    set L := (Finset.univ.filter (l < ·)).toList with hLdef
    have hmemL : ∀ q ∈ L, l < q := fun q hq => (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
    have hL : ∀ f : Fin m → ℂ, (L.map fun q => (F.coefficient l q : ℂ) * f q).sum =
        ∑ q, (F.coefficient l q : ℂ) * f q := by
      intro f
      rw [hLdef, Finset.sum_map_toList, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h
      · rfl
      · rw [F.triangular l q (not_lt.mp h)]
        simp
    -- the background derivative
    have hcoef : ∀ a ∈ (backgroundSeries C D i hi l).support, ∀ sign,
        ((derivativeSeries C D i hi slot σ hsource l).coef a).fn sign =
          liftedIndependentJet (((backgroundSeries C D i hi l).coef a).fn sign) [slot] := by
      intro a ha sign
      rw [show (derivativeSeries C D i hi slot σ hsource l).coef a = derivativeCoef C D i hi slot σ hsource l a
          from if_pos ha,
        show (backgroundSeries C D i hi l).coef a = backgroundCoef C D i hi l a from if_pos ha]
      rfl
    obtain ⟨P, Q, rb, hP, hQ, hrb, hidb⟩ :=
      bandApprox_slot_derivative (s' := derivativeSeries C D i hi slot σ hsource l) slot (hbg l) B hNW hη₀.le
        (by positivity : (0 : ℝ) < η / 6) hc.le rfl hcoef
    let rb' : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun a sign z y =>
      complexIndependentJet [slot] (backgroundGerm C i l A E a sign z) y - P a sign z y -
        Q a sign z y * scaleJetGerm C i slot A E a sign z y
    have hrb' : FringeBound A E i rb' N (-(c - η / 3)) := by
      refine hFB.2.2.2.1 (by linarith) (hFB.2.2.2.2.2 hrb fun a sign z hz => ?_)
      filter_upwards [hidb a sign z hz] with y hy
      simp only [rb', scaleJetGerm]
      rw [hy]
      ring
    have hrb'S : FringeSmooth A E i rb' :=
      hFS.2.2.1 (hFS.2.2.1 (hFS.2.2.2.2.1 slot (hbg l).smooth) hP.smooth)
        (hFS.2.1 hQ.smooth hX)
    -- the two inner sums
    have hSA := bandApprox_listSum_scale (A := A) (E := E) (N := N) (η := η / 3) (c := c) L
      (fun q => (F.coefficient l q : ℂ)) aq (fun q => (stageAB C D i hi slot σ hsource d q).1)
      (fun q hq => haq q (hmemL q hq))
    have hSB := bandApprox_listSum_scale (A := A) (E := E) (N := N) (η := η / 3) (c := c) L
      (fun q => (F.coefficient l q : ℂ)) bq (fun q => (stageAB C D i hi slot σ hsource d q).2)
      (fun q hq => hbq q (hmemL q hq))
    have hinA := hSA.add (hP.mono le_rfl (show η₀ + η / 6 ≤ η / 3 by linarith) le_rfl) (hparts.2.2.2 _ _ _) (hRC.2.1 l)
    have hinB := hSB.add (hQ.mono le_rfl (show η₀ + η / 6 ≤ η / 3 by linarith) le_rfl) (hparts.2.2.2 _ _ _)
      (hparts.1 _ _)
    have ha₀ := (hZl.mul hinA B hNW (by positivity) (by positivity) (by positivity : (0 : ℝ) < η / 3)
      hc.le payA).mono le_rfl (show η / 3 + η / 3 + η / 3 ≤ η by linarith) le_rfl
    have hb₀ := (hZl.mul hinB B hNW (by positivity) (by positivity) (by positivity : (0 : ℝ) < η / 3)
      hc.le payB).mono le_rfl (show η / 3 + η / 3 + η / 3 ≤ η by linarith) le_rfl
    refine ⟨_, _, ha₀, hb₀, ?_⟩
    -- the remainder: `Z_l (∑ a_lq r_q + r_b)`
    let Rs : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun a sign z y =>
      (L.map fun q => (F.coefficient l q : ℂ) * rq q a sign z y).sum + rb' a sign z y
    have hRs : FringeBound A E i Rs N (-(c - η / 3)) :=
      hFB.2.1 (hFB.2.2.2.2.1 L _ rq fun q hq => ⟨hrq q (hmemL q hq), hrqS q (hmemL q hq)⟩) hrb'
        (hFS.2.2.2.2.2.1 L _ rq fun q hq => hrqS q (hmemL q hq)) hrb'S
    have hRsS : FringeSmooth A E i Rs :=
      hFS.1 (hFS.2.2.2.2.2.1 L _ rq fun q hq => hrqS q (hmemL q hq)) hrb'S
    have hZg := bandApprox_growth hZl hc.le
    have hprod := hFB.1 hZg.1 hRs hZg.2 hRsS
    refine hFB.2.2.2.2.2 (hFB.2.2.2.1 (by linarith) hprod) fun a sign z hz => ?_
    have hd := (symbolScale_derivGerms C (E a) sign i slot z hz.1.1).1 l hdep
    filter_upwards [hd] with y hy
    simp only [Rs, rb', rq]
    rw [hL, hL, hL]
    simp only [scaleGerm, backgroundGerm] at hy ⊢
    rw [hy]
    have e1 : ∀ q, (F.coefficient l q : ℂ) *
        (complexIndependentJet [slot] (repValue (bandScale C sign i q) ((E a).lift sign i)
          ((A.test a).input z)) y - aq q a sign z y -
          bq q a sign z y * scaleJetGerm C i slot A E a sign z y) =
        (F.coefficient l q : ℂ) * complexIndependentJet [slot] (repValue (bandScale C sign i q)
          ((E a).lift sign i) ((A.test a).input z)) y -
        (F.coefficient l q : ℂ) * aq q a sign z y -
        (F.coefficient l q : ℂ) * bq q a sign z y * scaleJetGerm C i slot A E a sign z y :=
      fun q => by ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

/-- The triangular system of the flag identities: once the stage depth reaches the last node,
`D Z_{l,i} = a + b X + r` near every fringe point, with `a`, `b` approximated by the stage
series `A_l`, `B_l` and `r` bounded at the cutoff. Any loss is reached from small enough base
losses. Source: 04-calculus.tex:356–390. -/
theorem stageAB_bandApprox (N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
        (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E),
        (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives) →
        (∀ l, BandApprox A E (backgroundGerm C i l A E) (backgroundSeries C D i hi l) (N + 1)
          η₀ c) →
        (∀ l (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode),
          BandApprox A E (scaleGerm C ⟨i.val + 1, hi⟩ l A E) (scaleSeries C D i hi l hl hdep)
            N η₀ c) →
        ∀ l, m ≤ d + l.val → i ≤ l →
          ∃ a₀ b₀ r₀ : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ,
            BandApprox A E a₀ (stageAB C D i hi slot σ hsource d l).1 N η c ∧
            BandApprox A E b₀ (stageAB C D i hi slot σ hsource d l).2 N η c ∧
            FringeBound A E i r₀ N (-(c - η)) ∧
            ∀ a sign z, z ∈ bandFringe A E a sign i →
              ∀ᶠ y in nhds ((A.test a).input z),
                complexIndependentJet [slot] (scaleGerm C i l A E a sign z) y =
                  a₀ a sign z y + b₀ a sign z y * scaleJetGerm C i slot A E a sign z y +
                    r₀ a sign z y := by
  intro d η hη
  obtain ⟨η₀, hη₀, h⟩ := stageAB_bandApprox_strong C D i hi slot σ hsource N c hc d η hη
  refine ⟨η₀, hη₀, fun A E B hNW hbg hlat l hml hil => ?_⟩
  obtain ⟨a₀, b₀, ha, hb, hr⟩ := h A E B hNW hbg hlat l hml hil
  exact ⟨a₀, b₀, _, ha, hb, hr, fun a sign z _ => Filter.Eventually.of_forall fun y => by ring⟩

/-- The band approximation of the owning symbol: for every prescribed loss there is a
request-level side weight beyond which, along every family of a request refining the
symbol demand with the packet's differentiated bounds, the symbol is approximated by
its band series with jets of the request's orders, for every cutoff up to one above
each requested band-`i` budget. The approximation comes from the triangular system
`D Z_l = A_l + B_l X` of the flag identities (background transitions one budget deeper,
differentiated with the words one longer), the scale expansions
`Z_{l,i} = Z_{l,i+1} exp(rate increment)`, and the finite geometric solution of
`X (1 - B_i) = A_i`. Source: 04-calculus.tex:101–109,141–158,315–390. The finite order and retained gaps stay fixed on a longer
backward interval, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,288–313. -/
theorem symbolApprox_exists_items (hdep : i ∉ Set.range F.freeNode) :
    ∀ ε : ℝ, 0 < ε → ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b), PrefixTailRequest i 0 R → TailUsesGuarded R →
        ∀ (W : PacketRequest m n k b), (symbolDemand C i hi R).Refines W →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
          PacketLabelGrowth A E (symbolDemand C i hi R) K → need R K ≤ R.minimumSideWeight →
          ∀ t ∈ bandTransitions i R,
            BandApprox A E (symbolGerm C i slot A E) (symbolSeries C D i hi slot σ hsource)
              (wordBound R) ε (t.budget + 1)) := by
  classical
  intro ε hε
  have hBpos : (stageAB C D i hi slot σ hsource m i).2.Positive := stageB_positive C D i hi slot σ hsource m i
  set sB := (stageAB C D i hi slot σ hsource m i).2 with hsB
  have hδB : 0 < (sB.exists_lower hBpos).choose := (sB.exists_lower hBpos).choose_spec.1
  -- the loss of the stages at a cutoff `c`
  let ηt : ℝ → ℝ := fun c => min (ε / (2 * ((sB.solveTerms hBpos 1 c : ℝ) + 1)))
    (min (c / 2) ((sB.exists_lower hBpos).choose / 2))
  have hηt : ∀ c, 0 < c → 0 < ηt c := fun c hc =>
    lt_min (div_pos hε (by positivity)) (lt_min (half_pos hc) (half_pos hδB))
  have hAB := fun (N : ℕ) (c : ℝ) (hc : 0 < c) =>
    stageAB_bandApprox C D i hi slot σ hsource N c hc m (ηt c) (hηt c hc)
  let η₀ : ℕ → ℝ → ℝ := fun N c => if hc : 0 < c then (hAB N c hc).choose else 1
  have hη₀ : ∀ N c, 0 < η₀ N c := by
    intro N c
    by_cases hc : 0 < c
    · simp only [η₀, dif_pos hc]
      exact (hAB N c hc).choose_spec.1
    · simp only [η₀, dif_neg hc]
      exact one_pos
  have hB1 := fun l η (hη : 0 < η) => backgroundSeries_approx_items C D i hi l η hη
  have hB2 := fun l (hl : i ≤ l) (hd : l ∉ Set.range F.freeNode) η (hη : 0 < η) =>
    symbolLaterScale_approx_items C D i hi l hl hd η hη
  let needAt : ℝ → PacketRequest m n k b → ℝ → ℝ := fun η R K =>
    if hη : 0 < η then
      ((Finset.univ : Finset (Fin m)).toList.map fun l =>
        max ((hB1 l η hη).choose R K)
          (if h : i ≤ l ∧ l ∉ Set.range F.freeNode then (hB2 l h.1 h.2 η hη).choose R K
            else 0)).foldr max 0
    else 0
  have hinv : ∀ η (R : PacketRequest m n k b) (W K : ℝ),
      needAt η (R.raiseSideWeight W) K = needAt η R K := by
    intro η R W K
    simp only [needAt]
    split_ifs with hη
    · congr 1
      refine List.map_congr_left fun l _ => ?_
      congr 1
      · exact (hB1 l η hη).choose_spec.1 R W K
      · split_ifs with h
        · exact (hB2 l h.1 h.2 η hη).choose_spec.1 R W K
        · rfl
    · rfl
  have hback : ∀ η (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
      needAt η (R.withBackstep c hc) K = needAt η R K := by
    intro η R c hc K
    simp only [needAt]
    split_ifs with hη
    · congr 1
      refine List.map_congr_left fun l _ => ?_
      congr 1
      · exact (hB1 l η hη).choose_spec.2.1 R c hc K
      · split_ifs with h
        · exact (hB2 l h.1 h.2 η hη).choose_spec.2.1 R c hc K
        · rfl
    · rfl
  refine ⟨fun R K => ((bandTransitions i R).map fun t =>
      needAt (η₀ (wordBound R) (t.budget + 1)) R K).foldr max 0, ?_, ?_, ?_, ?_⟩
  · intro R W K
    simp only [hinv]
    rfl
  · intro R c hc K
    simp only [hback]
    rfl
  · intro R R' h K
    have hT : bandTransitions i R' = bandTransitions i R := by unfold bandTransitions; rw [h.transitions]
    have hW : wordBound R' = wordBound R := by unfold wordBound; rw [h.derivatives]
    have hN : ∀ η, needAt η R K = needAt η R' K := by
      intro η
      simp only [needAt]
      split_ifs with hη
      · congr 1
        refine List.map_congr_left fun l _ => ?_
        congr 1
        · exact (hB1 l η hη).choose_spec.2.2.1 R R' h K
        · split_ifs with h'
          · exact (hB2 l h'.1 h'.2 η hη).choose_spec.2.2.1 R R' h K
          · rfl
      · rfl
    simp only [hT, hW, hN]
  intro R hR hG W hW ι A E B K hK hside t ht
  have hNW1 : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ wordBound R + 1 →
      w ∈ W.derivatives :=
    fun w hw => hW.2.2.1 (mem_jetWords.mpr hw)
  by_cases hc : t.budget + 1 ≤ 0
  · exact symbolApprox_nonpositive C D i hi slot σ hsource A E B (wordBound R) ε (t.budget + 1) hε hc hNW1
  push_neg at hc
  set N := wordBound R with hN
  set c := t.budget + 1 with hcdef
  have hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives :=
    fun w hw => hW.2.2.1 (mem_jetWords.mpr (hw.trans (Nat.le_succ _)))
  have hneed : needAt (η₀ N c) R K ≤ R.minimumSideWeight :=
    (le_foldr_max_zero _ _ (List.mem_map.mpr ⟨t, ht, rfl⟩)).trans hside
  have hη0eq : η₀ N c = (hAB N c hc).choose := dif_pos hc
  have hη : 0 < η₀ N c := hη₀ N c
  have hcomp : ∀ l, (hB1 l (η₀ N c) hη).choose R K ≤ R.minimumSideWeight ∧
      ∀ h : i ≤ l ∧ l ∉ Set.range F.freeNode,
        (hB2 l h.1 h.2 (η₀ N c) hη).choose R K ≤ R.minimumSideWeight := by
    intro l
    simp only [needAt, dif_pos hη] at hneed
    have hm := (le_foldr_max_zero _ _ (List.mem_map.mpr ⟨l, Finset.mem_toList.mpr
      (Finset.mem_univ l), rfl⟩)).trans hneed
    refine ⟨(le_max_left _ _).trans hm, fun h => ?_⟩
    have := (le_max_right _ _).trans hm
    rwa [dif_pos h] at this
  have hbg : ∀ l, BandApprox A E (backgroundGerm C i l A E) (backgroundSeries C D i hi l)
      (N + 1) (hAB N c hc).choose c := by
    intro l
    have h := (hB1 l (η₀ N c) hη).choose_spec.2.2.2 R W hW ι A E B K hK (hcomp l).1 t ht
    rw [hη0eq] at h
    exact h
  have hlat : ∀ l (hl : i ≤ l) (hd : l ∉ Set.range F.freeNode),
      BandApprox A E (scaleGerm C ⟨i.val + 1, hi⟩ l A E) (scaleSeries C D i hi l hl hd)
        N (hAB N c hc).choose c := by
    intro l hl hd
    have h := (hB2 l hl hd (η₀ N c) hη).choose_spec.2.2.2 R W hW ι A E B K hK
      ((hcomp l).2 ⟨hl, hd⟩) c
    rw [hη0eq] at h
    exact h
  obtain ⟨a₀, b₀, r₀, ha, hb, hr, hid⟩ :=
    (hAB N c hc).choose_spec.2 A E B hNW hbg hlat i (by omega) le_rfl
  have hfr : ∀ a sign z, z ∈ bandFringe A E a sign i →
      z ∈ ((A.test a).geometry.room sign i).domain := fun a sign z hz => hz.1.1
  have hgerm := fun a sign z (hz : z ∈ bandFringe A E a sign i) =>
    symbolScale_germs C (E a) sign i slot z (hfr a sign z hz)
  have heq : ∀ a sign z, z ∈ bandFringe A E a sign i →
      ∀ᶠ y in nhds ((A.test a).input z),
        scaleJetGerm C i slot A E a sign z y -
            b₀ a sign z y * scaleJetGerm C i slot A E a sign z y =
          a₀ a sign z y + r₀ a sign z y := by
    intro a sign z hz
    filter_upwards [hid a sign z hz, (hgerm a sign z hz).2.2.1] with y h1 h2
    have h2' : scaleJetGerm C i slot A E a sign z y =
        complexIndependentJet [slot] (scaleGerm C i i A E a sign z) y := h2
    linear_combination h2'.trans h1
  let ab := affineDescent C D i hi slot σ hsource (laterScaleInput C D i hi) m i
  have srcA : TailSeriesSourceControls (stageAB C D i hi slot σ hsource m i).1 := ab.property.1
  have srcB : TailSeriesSourceControls sB := ab.property.2.1
  have pay := seriesPowerControl srcB
  have full := seriesProductControl srcA (tailSeriesGeom_source_controls sB hBpos srcB)
  have cut : TailSeriesSourceControls (TailSeries.listSum C D i hi
      ((List.range (sB.solveTerms hBpos 1 c)).map fun n => sB.pow n (pay n))) := by
    apply tailSeriesFiniteSum_source_controls
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact tailSeriesPow_source_controls sB srcB n
  have hsol := bandApprox_linear_solve hBpos ha hb B hNW (hηt c hc).le (half_pos hε) zero_le_one
    ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hc)))
    ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδB)))
    (symbolScaleJet_growth C i slot A E B N 1 one_pos hNW1)
    (fun a sign z hz => scaleJetGerm_smooth C i slot A E a sign z (hfr a sign z hz)) hr heq
    pay full (seriesProductControl srcA cut)
  have hneg := hsol.scale (-1)
  have hg : ∀ a sign z, z ∈ bandFringe A E a sign i →
      symbolGerm C i slot A E a sign z =ᶠ[nhds ((A.test a).input z)]
        fun y => (-1 : ℂ) * scaleJetGerm C i slot A E a sign z y := by
    intro a sign z hz
    filter_upwards [(hgerm a sign z hz).2.2.1, (hgerm a sign z hz).2.2.2] with y h3 h4
    have h3' : scaleJetGerm C i slot A E a sign z y =
        complexIndependentJet [slot] (scaleGerm C i i A E a sign z) y := h3
    have h4' : symbolGerm C i slot A E a sign z y =
        -complexIndependentJet [slot] (scaleGerm C i i A E a sign z) y := h4
    rw [h4', h3']
    ring
  have hfinal := hneg.congr hg (TailSeries.CoefAgree.refl _ c)
  refine hfinal.mono le_rfl ?_ le_rfl
  have hP : 0 ≤ (sB.solveTerms hBpos 1 c : ℝ) := Nat.cast_nonneg _
  have h1 : ηt c ≤ ε / (2 * ((sB.solveTerms hBpos 1 c : ℝ) + 1)) := min_le_left _ _
  have h2 : ((sB.solveTerms hBpos 1 c : ℝ) + 1) * ηt c ≤ ε / 2 := by
    calc ((sB.solveTerms hBpos 1 c : ℝ) + 1) * ηt c
        ≤ ((sB.solveTerms hBpos 1 c : ℝ) + 1) * (ε / (2 * ((sB.solveTerms hBpos 1 c : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 := by field_simp
  linarith


include slot σ hsource in
/-- The band approximation of the owning symbol; old form. Source: 04-calculus.tex:101–109,141–158,315–390. -/
theorem symbolApprox_exists (hdep : i ∉ Set.range F.freeNode) :
    ∀ ε : ℝ, 0 < ε → ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      ∀ (R : PacketRequest m n k b), PrefixTailRequest i 0 R → TailUsesGuarded R →
        ∀ (W : PacketRequest m n k b), (symbolDemand C i hi R).Refines W →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
          PacketLabelGrowth A E (symbolDemand C i hi R) K → need R K ≤ R.minimumSideWeight →
          ∀ t ∈ bandTransitions i R,
            BandApprox A E (symbolGerm C i slot A E) (symbolSeries C D i hi slot σ hsource)
              (wordBound R) ε (t.budget + 1) := by
  intro ε hε
  obtain ⟨need, a, b', -, c⟩ := symbolApprox_exists_items C D i hi slot σ hsource hdep ε hε
  exact ⟨need, a, b', c⟩

end

end Hilbert16.OwningSymbols
