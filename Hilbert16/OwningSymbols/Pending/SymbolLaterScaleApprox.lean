import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationClose
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.IndependentDerivatives.SourceControls.ScaleTailProduction
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BandApproxLater
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-!
# Band approximation of a later-band scale

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `scaleSeries l = later y` with `y.fn sign = bandScale C sign (i+1) l`: apply the reasoning of
`bandApprox_later` directly (single coefficient at `0`, remainder zero near the point for
cutoffs `c₀ > 0`). Representatives: `bandScale_local_coverage` at band `i + 1`
(fringe `i ⊆ belowSide (i+1) ⊆ domain (i+1)`). Growth of all jets of order `wordBound R`
(the background jets of the symbol demand reach words of length `wordBound R + 1`) of
`Z_{l,i+1} = exp(b_{l,i+1} + ∑_{q>l} a_lq Z_{q,i+1})` at fringe points of band `i`: the scale
jet bounds at band `i + 1` (ExponentialMonomial/ScaleJets.lean, `displayedGrowth_point` at band
`i+1`) give logarithmic size at most a constant times `Re Z_{i+1,i+1} + 1` (also for `l = i`,
through the flag identity), at most `η₀ Re Z_{i,i} + const` on the fringe of band `i` by
`next_phase_growth_at_margin` once the side weight pays it.
Tools: background transitions `B.background_transition` (Blueprint/PacketData.lean,
`UniformBackgroundTransition`, with `zero_child`), formula evaluations
(`FormulaEvaluation`, `PacketFormula.backgroundTransition`); child growth from
`PacketLabelGrowthAt.background_raw_growth` at band `i + 1` on `belowSide`, with
`fringe_subset_next_belowSide` (PacketCalculus/Pending/PolySourceAlgebra.lean) and
`next_phase_growth_at_margin` (PacketCalculus/Pending/NextPhaseFringeMargin.lean; side weight
`2(|K|+1)/η₀`, the family request refines the symbol demand so its side weight is at least
`R.minimumSideWeight`); weight jets `transitionWeightJet_family_small_loss`; `Re Z ≥ 1` from
`displayedGrowth_point`; the closure sheets `BandApprox*` are NOT inputs here. -/
/-- The scale `Z_{l,i+1}` of a dependent node `l ≥ i`, read at the lift of band `i + 1`, is
approximated by its later series, once the side weight pays its growth on the fringe. The finite order and retained gaps stay fixed on a longer
backward interval, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,288–313. -/
private theorem scaleJetConst_mono_local (F : FlagSignature m k) {N N' : ℕ}
    (h : N ≤ N') : scaleJetConst F N ≤ scaleJetConst F N' := by
  unfold scaleJetConst
  have hf : (N.factorial : ℝ) ≤ N'.factorial := by exact_mod_cast Nat.factorial_le h
  have hp : (2 : ℝ) ^ N ≤ 2 ^ N' := pow_le_pow_right₀ (by norm_num) h
  have hc : 0 ≤ 1 + ∑ i, ∑ l, |F.coefficient i l| := by positivity
  exact add_le_add hf (mul_le_mul_of_nonneg_right hp hc)

private theorem word_scale_order_le (N L : ℕ) (hL : L ≤ N) (q : Fin m) :
    (2 * (L + 1)) ^ (m - q.val) ≤ (2 * (N + 1)) ^ m := by
  have hbaseNat : 2 * (L + 1) ≤ 2 * (N + 1) := by omega
  have hbase : ((2 * (L + 1) : ℕ) : ℝ) ≤ ((2 * (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast hbaseNat
  have hbase0 : 0 ≤ ((2 * (L + 1) : ℕ) : ℝ) := by positivity
  have hbase1 : 1 ≤ ((2 * (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * (N + 1) by omega)
  have hp1 := pow_le_pow_left₀ hbase0 hbase (m - q.val)
  have hp2 := pow_le_pow_right₀ hbase1 (Nat.sub_le m q.val)
  have hp :
      ((2 * (L + 1) : ℕ) : ℝ) ^ (m - q.val) ≤
        ((2 * (N + 1) : ℕ) : ℝ) ^ m := hp1.trans hp2
  exact_mod_cast hp

set_option maxHeartbeats 0 in
theorem symbolLaterScale_approx_items (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    ∀ η₀ : ℝ, 0 < η₀ → ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b) (W : PacketRequest m n k b),
        (symbolDemand C i hi R).Refines W →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
          PacketLabelGrowth A E (symbolDemand C i hi R) K → need R K ≤ R.minimumSideWeight →
          ∀ c : ℝ,
            BandApprox A E (fun a sign z => repValue (bandScale C sign ⟨i.val + 1, hi⟩ l)
                ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z))
              (scaleSeries C D i hi l hl hdep) (wordBound R) η₀ c) := by
  classical
  intro η₀ hη₀
  let need : PacketRequest m n k b → ℝ → ℝ := fun R _ =>
    let N := wordBound R
    let E := (2 * (N + 1)) ^ m
    let ηs := η₀ / (4 * (E : ℝ))
    let M := 1 + ∑ p, ∑ q, |F.coefficient p q|
    let L := (m : ℝ) * M
    4 * (L + 2) / ηs
  refine ⟨need, ?_, fun _ _ _ _ => rfl, fun R R' h _ => ?_, ?_⟩
  swap
  · have e : wordBound R' = wordBound R := by unfold wordBound; rw [h.derivatives]
    simp only [need, e]
  · intro R W K
    rfl
  · intro R W hW ι A E B K hGrowth hSide c
    let j : Fin m := ⟨i.val + 1, hi⟩
    let N : ℕ := wordBound R
    let e : ℕ := (2 * (N + 1)) ^ m
    let ηs : ℝ := η₀ / (4 * (e : ℝ))
    let M : ℝ := 1 + ∑ p, ∑ q, |F.coefficient p q|
    let L : ℝ := (m : ℝ) * M
    have hN : wordBound R = N := rfl
    have he_pos : 0 < e := by
      unfold e
      have hm : 0 < m := by omega
      exact Nat.pow_pos (by omega)
    have he_one : 1 ≤ (e : ℝ) := by
      have hm : 0 < m := by omega
      have hbase : 1 ≤ 2 * (N + 1) := by omega
      have hpow : 1 ≤ (2 * (N + 1)) ^ m := Nat.one_le_pow _ _ hbase
      exact_mod_cast hpow
    have hηs : 0 < ηs := by
      dsimp [ηs]
      exact div_pos hη₀ (by positivity)
    have hM1 : 1 ≤ M := by
      dsimp [M]
      have : 0 ≤ ∑ p, ∑ q, |F.coefficient p q| := by positivity
      linarith
    have hL0 : 0 ≤ L := by
      dsimp [L]
      positivity
    have hL1 : 1 ≤ L := by
      have hm : (1 : ℝ) ≤ (m : ℝ) := by
        have hm' : 0 < m := by omega
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega : m ≠ 0))
      exact one_le_mul_of_one_le_of_one_le hm hM1
    have hneedval : need R K = 4 * (L + 2) / ηs := rfl
    have hNeedMargin : 4 / ηs ≤ need R K := by
      rw [hneedval, div_le_div_iff₀ hηs hηs]
      nlinarith
    have hNeedMass : L / ηs ≤ need R K := by
      rw [hneedval, div_le_div_iff₀ hηs hηs]
      nlinarith
    have hsideW : 4 / ηs ≤ W.minimumSideWeight := by
      calc
        4 / ηs ≤ need R K := hNeedMargin
        _ ≤ R.minimumSideWeight := hSide
        _ ≤ (symbolDemand C i hi R).minimumSideWeight := le_rfl
        _ ≤ W.minimumSideWeight := hW.2.2.2.2.1
    obtain ⟨Hclose, hcloseFamily, hclose⟩ :=
      fringe_determination_scales_close B.toUniformPacketBounds
    have hsideMargin : 2 * (1 + 1) / ηs ≤ W.minimumSideWeight := by
      calc
        2 * (1 + 1) / ηs = 4 / ηs := by norm_num
        _ ≤ W.minimumSideWeight := hsideW
    obtain ⟨Hmargin, hmarginFamily, hmargin⟩ :=
      PacketCalculus.SourceAlgebra.next_phase_growth_at_margin B.toUniformPacketBounds 1
        (by norm_num) ηs hηs hsideMargin
    let H : RateThreshold m :=
      ⟨B.threshold.comparisons ++ (displayedGrowthThreshold A).comparisons ++
        Hclose.comparisons ++ Hmargin.comparisons⟩
    have hFamily : FamilyThreshold A H := by
      intro e he
      simp only [H, List.mem_append] at he
      rcases he with hBCD | hMargin
      · rcases hBCD with hBD | hClose
        · rcases hBD with hB | hDisplay
          · exact B.threshold_expressions e hB
          · exact displayedGrowthThreshold_expressions A e hDisplay
        · exact hcloseFamily e hClose
      · exact hmarginFamily e hMargin
    have hMemB (e : RateExpression m × ℝ) (he : e ∈ B.threshold.comparisons) : e ∈ H.comparisons := by
      simp only [H, List.mem_append]
      exact Or.inl (Or.inl (Or.inl he))
    have hMemDisplay (e : RateExpression m × ℝ)
        (he : e ∈ (displayedGrowthThreshold A).comparisons) : e ∈ H.comparisons := by
      simp only [H, List.mem_append]
      exact Or.inl (Or.inl (Or.inr he))
    have hMemClose (e : RateExpression m × ℝ) (he : e ∈ Hclose.comparisons) : e ∈ H.comparisons := by
      simp only [H, List.mem_append]
      exact Or.inl (Or.inr he)
    have hMemMargin (e : RateExpression m × ℝ) (he : e ∈ Hmargin.comparisons) : e ∈ H.comparisons := by
      simp only [H, List.mem_append]
      exact Or.inr he
    have hKgrowth : PacketLabelGrowth A E (symbolDemand C i hi R) K := hGrowth
    let y : CoefTail C D j 0 :=
      IndependentDerivatives.scaleCoefOf C D (nextBand i hi) l (Nat.succ_pos _)
        (by have := Fin.le_iff_val_le_val.mp hl; simp only [nextBand]; omega) hdep
    have hSeries : scaleSeries C D i hi l hl hdep = TailSeries.later y := by
      rfl
    have hηle : 0 ≤ η₀ := le_of_lt hη₀
    have hηsle : 0 ≤ ηs := hηs.le
    have hNWords : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        w ∈ W.derivatives := by
      intro w hw
      apply hW.2.2.1
      apply mem_jetWords.mpr
      exact hw.trans (Nat.le_succ _)
    have hreps : ∀ a sign z, z ∈ bandFringe A E a sign i →
        Nonempty (RepresentativeAt (y.fn sign) ((E a).lift sign j) ((A.test a).input z)) := by
      intro a sign z hz
      have hzNext := (PacketCalculus.SourceAlgebra.fringe_subset_next_belowSide
        (A.test a).geometry hi hz.1).1
      have hzDom := BandRoom.belowSide_subset_domain _ hzNext
      obtain ⟨U, room, hU, hzU, htag, hcover⟩ :=
        bandScale_local_coverage (E a) sign j l z hzDom
      exact ⟨⟨room, hcover z ⟨hzU, hzDom⟩, htag⟩⟩
    have hgrowth : ∃ (G : ℝ) (H' : RateThreshold m), FamilyThreshold A H' ∧
        ∀ a sign z, z ∈ bandFringe A E a sign i →
          H'.Ready (A.test a).path z.re →
          ∀ r : RepresentativeAt (y.fn sign) ((E a).lift sign j) ((A.test a).input z),
            JetBound ((y.fn sign).value r.representative) ((A.test a).input z) N
              (G * Real.exp (η₀ * (((A.test a).geometry.determination sign i).scale i z).re)) := by
      obtain ⟨Braw, hBraw⟩ := B.background_jets
      let B0 : ℝ := max 1 Braw
      have hB01 : 1 ≤ B0 := by dsimp [B0]; exact le_max_left _ _
      have hB0raw : Braw ≤ B0 := by dsimp [B0]; exact le_max_right _ _
      let C0 : ℝ := L + 2
      have hC00 : 2 ≤ C0 := by dsimp [C0]; linarith [hL0]
      have hC0nonneg : 0 ≤ C0 := by linarith
      let κ : ℝ := scaleJetConst F N
      have hκ1 : 1 ≤ κ := by dsimp [κ]; exact one_le_scaleJetConst F N
      let G0 : ℝ := (κ * B0 * Real.exp C0) ^ e
      refine ⟨G0, H, hFamily, ?_⟩
      intro a sign z hz hr r
      change RepresentativeAt (bandScale C sign j l) ((E a).lift sign j)
        ((A.test a).input z) at r
      let room : CurrentRoom C sign j := r.representative
      have hlift : room.lift = (E a).lift sign j := r.same_lift
      have hxRoom : (A.test a).input z ∈ room.domain := r.contains
      have hReadyB : B.threshold.Ready (A.test a).path z.re := fun e he => hr e (hMemB e he)
      have hReadyD : (displayedGrowthThreshold A).Ready (A.test a).path z.re :=
        fun e he => hr e (hMemDisplay e he)
      have hReadyClose : Hclose.Ready (A.test a).path z.re :=
        fun e he => hr e (hMemClose e he)
      have hReadyMargin : Hmargin.Ready (A.test a).path z.re :=
        fun e he => hr e (hMemMargin e he)
      have hzParentBelow := BandRoom.fringe_subset_belowSide _ hz.1
      have hnext := PacketCalculus.SourceAlgebra.fringe_subset_next_belowSide
        (A.test a).geometry hi hz.1
      have hzNextBelow := hnext.1
      have hzNextDom := BandRoom.belowSide_subset_domain _ hzNextBelow
      let Y : ℝ := (((A.test a).geometry.determination sign i).scale i z).re
      let Ynext : ℝ := (((A.test a).geometry.determination sign j).scale j z).re
      have hDisplayParent := displayedGrowth_point A a hzParentBelow hReadyD
      have hDisplayNext := displayedGrowth_point A a hzNextBelow hReadyD
      have hY1 : 1 ≤ Y := by simpa [Y] using hDisplayParent.1
      have hYnext1 : 1 ≤ Ynext := by simpa [Ynext] using hDisplayNext.1
      have hY0 : 0 ≤ Y := le_trans zero_le_one hY1
      have hYnext0 : 0 ≤ Ynext := le_trans zero_le_one hYnext1
      have hReadyBmargin : B.threshold.Ready (A.test a).path z.re := hReadyB
      have hYnextLog : logPlusNorm (Complex.exp (Ynext : ℂ)) = Ynext := by
        unfold logPlusNorm
        have hnorm : ‖Complex.exp (Ynext : ℂ)‖ = Real.exp Ynext := by
          rw [Complex.norm_exp]
          simp
        rw [hnorm, max_eq_right (Real.one_le_exp hYnext0), Real.log_exp]
      have hYnextBound := hmargin a sign i hi z hz.1 hReadyBmargin hReadyMargin
        (Complex.exp (Ynext : ℂ)) (by
          rw [hYnextLog]
          have henter := (A.test a).path.enteringExceptional_nonnegative j
          dsimp [Ynext]
          nlinarith)
      have hYnextParent : Ynext ≤ ηs * Y + 1 := by
        rw [← hYnextLog]
        simpa [Y] using hYnextBound
      have hScaleAt (q : Fin m) : room.scaleValue q ((A.test a).input z) =
          ((A.test a).geometry.determination sign j).scale q z := by
        change room.scaleValue q ((A.test a).input z) = _
        exact (currentTaylorRoom room 0).scaleValue_at (E a) hlift hzNextDom hxRoom q
      have hBackgroundValueAt (q : Fin m) :
          (C.background sign j q).value (room.background q) ((A.test a).input z) =
            ((A.test a).geometry.determination sign j).background z q := by
        change (C.background sign j q).value (room.background q) ((A.test a).input z) = _
        exact (currentTaylorRoom room 0).background_at (E a) hlift hzNextDom hxRoom q
      have hBackgroundJetAt (q : Fin m) (v : List (ComplexDerivativeSlot (n + k))) :
          complexIndependentJet v ((C.background sign j q).value (room.background q))
              ((A.test a).input z) = ((E a).background sign j q).jet v z := by
        change complexIndependentJet v ((C.background sign j q).value (room.background q))
          ((A.test a).input z) = _
        exact (currentTaylorRoom room 0).background_jet_at (E a) hlift hzNextDom hxRoom q v
      have hsideWeight : 4 / ηs ≤ (A.test a).geometry.sideWeight :=
        hsideW.trans (A.test a).side_weight_guard
      have hsideCoeff : L / ηs ≤ (A.test a).geometry.sideWeight :=
        (hNeedMass.trans hSide)
          |>.trans (le_rfl : R.minimumSideWeight ≤ (symbolDemand C i hi R).minimumSideWeight)
          |>.trans hW.2.2.2.2.1
          |>.trans (A.test a).side_weight_guard
      have hLside : L ≤ ηs * (A.test a).geometry.sideWeight := by
        calc
          L ≤ (A.test a).geometry.sideWeight * ηs := (div_le_iff₀ hηs).mp hsideCoeff
          _ = ηs * (A.test a).geometry.sideWeight := by ring
      -- The scale jets are estimated on an arbitrary representative room below.
      have hJetBound : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖complexIndependentJet w (room.scaleValue l) ((A.test a).input z)‖ ≤
            G0 * Real.exp (η₀ * Y) := by
        intro w hw
        have hBgWord : ∀ q : Fin m, i ≤ q →
            SubJetBound (fun x => (C.background sign j q).value
                (room.background q) x) ((A.test a).input z) w B0 := by
          intro q hqi v hv
          have hvW : v ∈ W.derivatives := by
            exact W.derivatives_sublist w (hNWords w hw) v hv
          change ‖complexIndependentJet v ((C.background sign j q).value (room.background q))
            ((A.test a).input z)‖ ≤ B0
          rw [hBackgroundJetAt q v]
          exact (hBraw a sign j q v hvW z hzNextBelow hReadyB).trans hB0raw
        have hvalLater : ∀ q : Fin m, j ≤ q →
            ‖room.scaleValue q ((A.test a).input z)‖ ≤
              Real.exp (2 * ηs * Y + C0) := by
          intro q hq
          have hdisp := hDisplayNext.2.2 q hq
          have hroomScale := hScaleAt q
          have hbound : ‖((A.test a).geometry.determination sign j).scale q z‖ ≤
              Real.exp (2 * ηs * Y + C0) := by
            refine hdisp.trans (Real.exp_le_exp.mpr ?_)
            nlinarith [hYnextParent, hηsle, hY0, hC00]
          calc
            ‖room.scaleValue q ((A.test a).input z)‖ =
                ‖((A.test a).geometry.determination sign j).scale q z‖ := by rw [hroomScale]
            _ ≤ _ := hbound
        have hvalAll : l = i → ∀ q : Fin m, i ≤ q →
            ‖room.scaleValue q ((A.test a).input z)‖ ≤
              Real.exp (2 * ηs * Y + C0) := by
          intro hli
          subst l
          intro q hqi
          by_cases hq : q = i
          · subst q
            have hlogRaw := (room.flag_equations _ hxRoom).2 i hdep
            have hlog :
                (C.logarithm sign j i).value (room.logarithm i) ((A.test a).input z) =
                  (∑ q, (F.coefficient i q : ℂ) * room.scaleValue q ((A.test a).input z)) +
                    (C.background sign j i).value (room.background i) ((A.test a).input z) := by
              simpa [CurrentRoom.scaleValue] using hlogRaw
            have hlog : (C.logarithm sign j i).value (room.logarithm i) ((A.test a).input z) =
                (∑ q, (F.coefficient i q : ℂ) * room.scaleValue q ((A.test a).input z)) +
                  (C.background sign j i).value (room.background i) ((A.test a).input z) := by
              simpa [CurrentRoom.scaleValue] using hlogRaw
            have hscaleRoom (q : Fin m) :
                room.scaleValue q ((A.test a).input z) =
                  ((A.test a).geometry.determination sign j).scale q z := hScaleAt q
            let S : ℝ := ∑ q ∈ Finset.univ.filter (i < ·),
              (((A.test a).geometry.determination sign i).scale q z).re
            have hS0 : 0 ≤ S := by
              dsimp [S]
              refine Finset.sum_nonneg fun q hq => ?_
              exact ((A.test a).geometry.scale_re_positive
                (le_of_lt (Finset.mem_filter.mp hq).2) hzParentBelow.1).le
            have hsideBuf := (A.test a).geometry.side_buffer sign i z hz.1
            have hstart := hz.1.1.1
            have hsideExtra : 0 ≤ (A.test a).path.scale i z.re /
                ((A.test a).geometry.constant * Real.rpow
                  ((A.test a).path.referenceLog i z.re)
                  ((A.test a).geometry.sidePower + 1)) := by
              rw [FreePath.scale]
              refine div_nonneg (Real.exp_pos _).le ?_
              refine mul_nonneg (A.test a).geometry.constant_positive.le ?_
              exact (Real.rpow_pos_of_pos
                (lt_trans zero_lt_one ((A.test a).geometry.reference_positive sign i i z.re hstart)) _).le
            have hsideBuf' : (A.test a).geometry.sideWeight * S +
                (A.test a).path.scale i z.re /
                  ((A.test a).geometry.constant * Real.rpow
                    ((A.test a).path.referenceLog i z.re)
                    ((A.test a).geometry.sidePower + 1)) ≤ Y := by
              simpa [S, Y] using hsideBuf
            have hsideSum : (A.test a).geometry.sideWeight * S ≤ Y := by
              exact (le_add_of_nonneg_right hsideExtra).trans hsideBuf'
            have hcoeffS : L * S ≤ ηs * Y := by
              calc
                L * S ≤ (ηs * (A.test a).geometry.sideWeight) * S :=
                  mul_le_mul_of_nonneg_right hLside hS0
                _ = ηs * ((A.test a).geometry.sideWeight * S) := by ring
                _ ≤ ηs * Y := mul_le_mul_of_nonneg_left hsideSum hηsle
            have hcoeffPoint : ∀ q, q ∈ Finset.univ.filter (i < ·) →
                |F.coefficient i q| ≤ M := by
              intro q _
              have hrow := Finset.single_le_sum
                (f := fun q => |F.coefficient i q|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
              have htotal := Finset.single_le_sum
                (f := fun p => ∑ q, |F.coefficient p q|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.mem_univ i)
              dsimp [M]
              have htotal0 : 0 ≤ ∑ p, ∑ q, |F.coefficient p q| := by positivity
              exact hrow.trans (htotal.trans (by linarith))
            have hparentSum : ∀ q, q ∈ Finset.univ.filter (i < ·) →
                (((A.test a).geometry.determination sign i).scale q z).re ≤ S := by
              intro q hq
              dsimp [S]
              exact Finset.single_le_sum
                (f := fun q => (((A.test a).geometry.determination sign i).scale q z).re)
                (fun q hq => ((A.test a).geometry.scale_re_positive
                  (le_of_lt (Finset.mem_filter.mp hq).2) hzParentBelow.1).le) hq
            have hnextRe : ∀ q, q ∈ Finset.univ.filter (i < ·) →
                (((A.test a).geometry.determination sign j).scale q z).re ≤ S + 1 := by
              intro q hq
              have hqi : i < q := (Finset.mem_filter.mp hq).2
              have hclose' := hclose a sign i hi z hz.1 hReadyB hReadyClose q hqi
              have habs := (Complex.abs_re_le_norm _).trans hclose'
              have hlow := (abs_le.mp habs).1
              rw [Complex.sub_re] at hlow
              have hpr := hparentSum q hq
              dsimp [S]
              linarith
            have hsumZero : (∑ q, (F.coefficient i q : ℂ) *
                room.scaleValue q ((A.test a).input z)) =
                ∑ q ∈ Finset.univ.filter (i < ·), (F.coefficient i q : ℂ) *
                  room.scaleValue q ((A.test a).input z) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin m => i < q)]
              have hzsum : ∑ q ∈ Finset.univ.filter (fun q : Fin m => ¬ i < q),
                  (F.coefficient i q : ℂ) * room.scaleValue q ((A.test a).input z) = 0 := by
                refine Finset.sum_eq_zero ?_
                intro q hq
                have hle : q ≤ i := Fin.le_iff_val_le_val.mpr (by
                  have := (Finset.mem_filter.mp hq).2
                  omega)
                rw [F.triangular i q hle]
                simp
              rw [hzsum, add_zero]
            have hsumRealEq :
                (∑ q ∈ Finset.univ.filter (i < ·),
                  (F.coefficient i q : ℂ) *
                    room.scaleValue q ((A.test a).input z)).re =
                  ∑ q ∈ Finset.univ.filter (i < ·), F.coefficient i q *
                    (((A.test a).geometry.determination sign j).scale q z).re := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl ?_
              intro q hq
              rw [Complex.re_ofReal_mul, hscaleRoom q]
            have hnextNonneg : ∀ q, q ∈ Finset.univ.filter (i < ·) →
                0 ≤ (((A.test a).geometry.determination sign j).scale q z).re := by
              intro q hq
              have hlt : i < q := (Finset.mem_filter.mp hq).2
              have hjq : j ≤ q := by
                change i.val + 1 ≤ q.val
                exact Nat.succ_le_iff.mpr (Fin.lt_iff_val_lt_val.mp hlt)
              exact (A.test a).geometry.scale_re_positive hjq hzNextDom |>.le
            have hrealLeAbs :
                (∑ q ∈ Finset.univ.filter (i < ·), F.coefficient i q *
                  (((A.test a).geometry.determination sign j).scale q z).re) ≤
                ∑ q ∈ Finset.univ.filter (i < ·), |F.coefficient i q| *
                  (((A.test a).geometry.determination sign j).scale q z).re := by
              refine Finset.sum_le_sum ?_
              intro q hq
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (hnextNonneg q hq)
            have hbgAt := hBackgroundValueAt i
            have hbgNorm := hDisplayNext.2.1 i
            have hbgRe : ((C.background sign j i).value (room.background i)
                ((A.test a).input z)).re ≤ Ynext := by
              rw [hbgAt]
              exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hbgNorm)
            have hlogRe : ((C.logarithm sign j i).value (room.logarithm i)
                ((A.test a).input z)).re ≤ 2 * ηs * Y + (L + 1) := by
              rw [hlog, Complex.add_re, hsumZero, hsumRealEq]
              have hcoeffSum :
                  (∑ q ∈ Finset.univ.filter (i < ·),
                    |F.coefficient i q| *
                      (((A.test a).geometry.determination sign j).scale q z).re) ≤
                    L * (S + 1) := by
                calc
                  _ ≤ ∑ q ∈ Finset.univ.filter (i < ·), M * (S + 1) := by
                    refine Finset.sum_le_sum ?_
                    intro q hq
                    have hterm := hnextRe q hq
                    calc
                      |F.coefficient i q| * (((A.test a).geometry.determination sign j).scale q z).re
                          ≤ |F.coefficient i q| * (S + 1) :=
                            mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
                      _ ≤ M * (S + 1) :=
                        mul_le_mul_of_nonneg_right (hcoeffPoint q hq) (by linarith [hS0])
                  _ ≤ ∑ q ∈ Finset.univ, M * (S + 1) := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    intro q _ _
                    positivity
                  _ = (m : ℝ) * (M * (S + 1)) := by simp
                  _ = L * (S + 1) := by dsimp [L]; ring

              calc
                (∑ q ∈ Finset.univ.filter (i < ·),
                    F.coefficient i q *
                      (((A.test a).geometry.determination sign j).scale q z).re) +
                    ((C.background sign j i).value (room.background i)
                      ((A.test a).input z)).re
                  ≤ (∑ q ∈ Finset.univ.filter (i < ·),
                      |F.coefficient i q| *
                        (((A.test a).geometry.determination sign j).scale q z).re) + Ynext :=
                      add_le_add hrealLeAbs hbgRe
                _ ≤ L * (S + 1) + Ynext := add_le_add hcoeffSum le_rfl
                _ = L * S + L + Ynext := by ring
                _ ≤ ηs * Y + L + (ηs * Y + 1) := by
                    nlinarith [hcoeffS, hYnextParent]
                _ = 2 * ηs * Y + (L + 1) := by ring
            have hscaleNormI :
                ‖room.scaleValue i ((A.test a).input z)‖ ≤
                  Real.exp (2 * ηs * Y + (L + 1)) := by
              change ‖Complex.exp ((C.logarithm sign j i).value
                (room.logarithm i) ((A.test a).input z))‖ ≤ _
              rw [Complex.norm_exp]
              exact Real.exp_le_exp.mpr hlogRe
            have hCbound : 2 * ηs * Y + (L + 1) ≤ 2 * ηs * Y + C0 := by
              dsimp [C0]
              linarith
            exact hscaleNormI.trans (Real.exp_le_exp.mpr hCbound)
          · have hlt : i < q := lt_of_le_of_ne hqi (Ne.symm hq)
            have hjq : j ≤ q := by
              change i.val + 1 ≤ q.val
              exact Nat.succ_le_iff.mpr (Fin.lt_iff_val_lt_val.mp hlt)
            have hdisp := hDisplayNext.2.2 q hjq
            have hroomScale := hScaleAt q
            have hbound : ‖((A.test a).geometry.determination sign j).scale q z‖ ≤
                Real.exp (2 * ηs * Y + C0) := by
              refine hdisp.trans (Real.exp_le_exp.mpr ?_)
              nlinarith [hYnextParent, hY0, hηsle, hC00]
            calc
              ‖room.scaleValue q ((A.test a).input z)‖ =
                  ‖((A.test a).geometry.determination sign j).scale q z‖ := by rw [hroomScale]
              _ ≤ _ := hbound
        have hMval : 1 ≤ Real.exp (2 * ηs * Y + C0) :=
          Real.one_le_exp (by nlinarith [hY0, hηsle, hC0nonneg])
        let i₀ : Fin m := if l = i then i else j
        have hi₀l : i₀ ≤ l := by
          dsimp [i₀]
          split_ifs with hli
          · simpa [hli]
          · have hlt : i < l := lt_of_le_of_ne hl (Ne.symm hli)
            change i.val + 1 ≤ l.val
            exact Nat.succ_le_iff.mpr (Fin.lt_iff_val_lt_val.mp hlt)
        have hbgFor : ∀ q : Fin m, i₀ ≤ q →
            SubJetBound (fun x => (C.background sign j q).value
              (room.background q) x) ((A.test a).input z) w B0 := by
          intro q hq v hv
          have hvW : v ∈ W.derivatives := W.derivatives_sublist w (hNWords w hw) v hv
          change ‖complexIndependentJet v ((C.background sign j q).value (room.background q))
            ((A.test a).input z)‖ ≤ B0
          rw [hBackgroundJetAt q v]
          exact (hBraw a sign j q v hvW z hzNextBelow hReadyB).trans hB0raw
        have hvalFor : ∀ q : Fin m, i₀ ≤ q →
            ‖room.scaleValue q ((A.test a).input z)‖ ≤
              Real.exp (2 * ηs * Y + C0) := by
          intro q hq
          dsimp [i₀] at hq
          split_ifs at hq with hli
          · exact hvalAll hli q hq
          · exact hvalLater q hq
        have hSub := currentRoom_scale_subJetBound room hxRoom w hB01 hMval
          i₀ hbgFor hvalFor l hi₀l
        have hBoundThis := hSub w (List.Sublist.refl _)
        have hκmono := scaleJetConst_mono_local F hw
        have hLambda1 : 1 ≤ κ * B0 * Real.exp (2 * ηs * Y + C0) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hκ1 hB01) hMval
        have hB0nonneg : 0 ≤ B0 := le_trans zero_le_one hB01
        have hMnonneg : 0 ≤ Real.exp (2 * ηs * Y + C0) := Real.exp_nonneg _
        have hscaleWordOne : 0 ≤ scaleJetConst F w.length :=
          le_trans zero_le_one (one_le_scaleJetConst F w.length)
        have hbase : scaleJetConst F w.length * B0 * Real.exp (2 * ηs * Y + C0) ≤
            κ * B0 * Real.exp (2 * ηs * Y + C0) := by
          calc
            (scaleJetConst F w.length * B0) * Real.exp (2 * ηs * Y + C0) ≤
                (κ * B0) * Real.exp (2 * ηs * Y + C0) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hκmono hB0nonneg) hMnonneg
            _ = κ * B0 * Real.exp (2 * ηs * Y + C0) := rfl
        have hEexp := word_scale_order_le (m := m) N w.length hw l
        have hbase0 : 0 ≤ scaleJetConst F w.length * B0 * Real.exp (2 * ηs * Y + C0) :=
          mul_nonneg (mul_nonneg hscaleWordOne hB0nonneg) hMnonneg
        have hpow :
            (scaleJetConst F w.length * B0 * Real.exp (2 * ηs * Y + C0)) ^
                ((2 * (w.length + 1)) ^ (m - l.val)) ≤
              (κ * B0 * Real.exp (2 * ηs * Y + C0)) ^ e := by
          calc
            _ ≤ (κ * B0 * Real.exp (2 * ηs * Y + C0)) ^
                ((2 * (w.length + 1)) ^ (m - l.val)) :=
                  pow_le_pow_left₀ hbase0 hbase _
            _ ≤ _ := pow_le_pow_right₀ hLambda1 hEexp
        have hExpSplit :
            (κ * B0 * Real.exp (2 * ηs * Y + C0)) ^ e =
              G0 * Real.exp ((η₀ / 2) * Y) := by
          have hEta : (e : ℝ) * (2 * ηs) = η₀ / 2 := by
            dsimp [ηs]
            have heR : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he_pos)
            field_simp [heR] <;> ring
          have hEtaY : (e : ℝ) * (2 * ηs * Y) = (η₀ / 2) * Y := by
            calc
              (e : ℝ) * (2 * ηs * Y) = ((e : ℝ) * (2 * ηs)) * Y := by ring
              _ = (η₀ / 2) * Y := by rw [hEta]
          have hpowExp : (Real.exp (2 * ηs * Y)) ^ e =
              Real.exp ((e : ℝ) * (2 * ηs * Y)) := (Real.exp_nat_mul _ _).symm
          calc
            _ = (κ * B0 * Real.exp C0 * Real.exp (2 * ηs * Y)) ^ e := by
                  congr 1
                  rw [Real.exp_add]
                  ring
            _ = (κ * B0 * Real.exp C0) ^ e * (Real.exp (2 * ηs * Y)) ^ e := by rw [mul_pow]
            _ = G0 * Real.exp ((e : ℝ) * (2 * ηs * Y)) := by rw [hpowExp]
            _ = G0 * Real.exp ((η₀ / 2) * Y) := by rw [hEtaY]
        have hgrowthBound :
            ‖complexIndependentJet w (room.scaleValue l)
                ((A.test a).input z)‖ ≤ G0 * Real.exp (η₀ * Y) := by
          calc
            _ ≤ (κ * B0 * Real.exp (2 * ηs * Y + C0)) ^ e := hBoundThis.trans hpow
            _ = G0 * Real.exp ((η₀ / 2) * Y) := hExpSplit
            _ ≤ G0 * Real.exp (η₀ * Y) := by
              have hG0nonneg : 0 ≤ G0 := by
                dsimp [G0]
                apply pow_nonneg
                exact mul_nonneg (mul_nonneg (le_trans zero_le_one hκ1) hB0nonneg)
                  (Real.exp_nonneg _)
              apply mul_le_mul_of_nonneg_left _ hG0nonneg
              exact Real.exp_le_exp.mpr (by nlinarith [hY0, hη₀])
        exact hgrowthBound
      intro w hw
      change ‖complexIndependentJet w (room.scaleValue l) ((A.test a).input z)‖ ≤ _
      exact hJetBound w hw
    have hBand := bandApprox_later (c := c) y hηle hreps hgrowth
    rw [hSeries]
    change BandApprox A E
      (fun a sign z => repValue (y.fn sign) ((E a).lift sign j) ((A.test a).input z))
      (TailSeries.later y) N η₀ c
    exact hBand


set_option maxHeartbeats 0 in
/-- The later scale series approximates the later scale; old form. Source: 04-calculus.tex:141–158,314–350. -/
theorem symbolLaterScale_approx (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    ∀ η₀ : ℝ, 0 < η₀ → ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (W : PacketRequest m n k b),
        (symbolDemand C i hi R).Refines W →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
          PacketLabelGrowth A E (symbolDemand C i hi R) K → need R K ≤ R.minimumSideWeight →
          ∀ c : ℝ,
            BandApprox A E (fun a sign z => repValue (bandScale C sign ⟨i.val + 1, hi⟩ l)
                ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z))
              (scaleSeries C D i hi l hl hdep) (wordBound R) η₀ c := by
  intro η₀ hη₀
  obtain ⟨need, a, b', -, c⟩ := symbolLaterScale_approx_items C D i hi l hl hdep η₀ hη₀
  exact ⟨need, a, b', c⟩

end Hilbert16.OwningSymbols
