import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationClose
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildGrowthSpec
import Hilbert16.PacketCalculus.Pending.PolySourceChildrenOwnGrowth
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.Pending.SourcePairAllowance
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourcePairMargins
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Growth of two actual source children on their common owning fringe -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem polySourcePairAllowance_spec_local (G δ : ℝ)
    (hG : 0 ≤ G) (hδ : 0 < δ) :
    0 < polySourcePairAllowance G δ ∧ polySourcePairAllowance G δ < δ ∧
      2 * (2 * G + 1) / polySourcePairAllowance G δ = 4 * (G + 1) / δ := by
  have hG1 : 0 < G + 1 := by linarith
  have h2G1 : 0 < 2 * G + 1 := by linarith
  have hden : 0 < 2 * (G + 1) := by positivity
  constructor
  · unfold polySourcePairAllowance
    exact div_pos (mul_pos hδ h2G1) hden
  constructor
  · unfold polySourcePairAllowance
    rw [div_lt_iff₀ hden]
    nlinarith
  · unfold polySourcePairAllowance
    have hnum : 2 * G + 1 ≠ 0 := ne_of_gt h2G1
    have hdelta : δ ≠ 0 := ne_of_gt hδ
    have hGden : G + 1 ≠ 0 := ne_of_gt hG1
    field_simp [hnum, hdelta, hGden]
    <;> ring

private theorem enteringExceptional_on_fringe_small_local
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (eta : ℝ) (heta : 0 < eta) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) (h : j.val + 1 < m) z,
        z ∈ ((A.test i).geometry.room sign j).fringe →
        H.Ready (A.test i).path z.re →
        (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩ ≤
          eta * (((A.test i).geometry.determination sign j).scale j z).re := by
  classical
  let c : ℝ := max 1 A.commonBound
  let L : ℝ := c + Real.log (c ^ 2) + (A.polylogBound : ℝ) + 1 + |A.startFloor|
  let T : ℝ := max 1 (5040 * c * L / eta)
  let H : RateThreshold m :=
    ⟨List.ofFn fun j : Fin m => (RateExpression.logarithm j, T)⟩
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hc2 : 1 ≤ c ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have hlogc : 0 ≤ Real.log (c ^ 2) := Real.log_nonneg hc2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (by simpa [H] using he)
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
    exact ⟨t, ht, hte.symm⟩
  · intro i sign j hj z hz hReady
    let l : Fin m := ⟨j.val + 1, hj⟩
    let P := (A.test i).path
    let G := (A.test i).geometry
    let f := P.referenceLog j z.re
    let b0 := 1 + Real.log f
    have hjpos : 0 < l.val := by dsimp [l]; omega
    have hznext := fringe_subset_next_belowSide G hj hz
    have hstart : (G.room sign l).start < z.re := hznext.1.1.1
    have hfloor := A.start_floor i sign l hjpos
    have hanchor : P.anchor - z.re ≤ A.startFloor := by
      change (A.test i).path.anchor - z.re ≤ A.startFloor
      linarith
    have hcG : G.constant ≤ c := by
      dsimp [G, c]
      exact (A.geometry_bound i).trans (le_max_right _ _)
    have henter := enteringExceptional_le_log_speed_anchor G sign l hjpos z.re hstart hcG
    have hprev : (⟨l.val - 1, by omega⟩ : Fin m) = j := by
      apply Fin.ext
      simp [l]
    rw [hprev] at henter
    have hf1 : 1 < f := by
      dsimp [f, P]
      exact G.reference_positive sign l j z.re hstart
    have hf : 0 < f := lt_trans zero_lt_one hf1
    have hb0 : 1 ≤ b0 := by
      dsimp [b0]
      exact le_add_of_nonneg_right (Real.log_nonneg hf1.le)
    have hb0pos : 0 < b0 := lt_of_lt_of_le zero_lt_one hb0
    have hrate := G.real_rate_bounds sign l j z.re hstart
    have hratepos : 0 < P.rate j z.re :=
      lt_of_lt_of_le (div_pos hf G.constant_positive) hrate.1
    have hpow : b0 ^ G.polylogPower ≤ b0 ^ A.polylogBound :=
      pow_le_pow_right₀ hb0 (A.polylog_bound i)
    have hratele : c * P.rate j z.re ≤ c ^ 2 * f * b0 ^ A.polylogBound := by
      calc
        c * P.rate j z.re ≤ c * (G.constant * f * b0 ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_left hrate.2 hc.le
        _ ≤ c * (c * f * b0 ^ G.polylogPower) := by gcongr
        _ ≤ c * (c * f * b0 ^ A.polylogBound) := by gcongr
        _ = c ^ 2 * f * b0 ^ A.polylogBound := by ring
    have hlogf : Real.log f ≤ f := (Real.log_le_sub_one_of_pos hf).trans (by linarith)
    have hlogb : Real.log b0 ≤ f := by
      dsimp [b0]
      calc
        Real.log (1 + Real.log f) ≤ (1 + Real.log f) - 1 :=
          Real.log_le_sub_one_of_pos hb0pos
        _ = Real.log f := by ring
        _ ≤ f := hlogf
    have hloglarge :
        Real.log (c * P.rate j z.re) ≤
          Real.log (c ^ 2) + ((A.polylogBound : ℝ) + 1) * f := by
      have hlograte := Real.log_le_log (mul_pos hc hratepos) hratele
      have hlogeq :
          Real.log (c ^ 2 * f * b0 ^ A.polylogBound) =
            Real.log (c ^ 2) + Real.log f + (A.polylogBound : ℝ) * Real.log b0 := by
        rw [Real.log_mul (ne_of_gt (mul_pos (sq_pos_of_pos hc) hf))
          (ne_of_gt (pow_pos hb0pos _)), Real.log_mul (ne_of_gt (sq_pos_of_pos hc))
          (ne_of_gt hf)]
        simp only [Real.log_pow]
      have hpowlog := mul_le_mul_of_nonneg_left hlogb (by positivity :
        (0 : ℝ) ≤ (A.polylogBound : ℝ))
      rw [hlogeq] at hlograte
      linarith
    have hsecond :
        Real.log (c * P.rate j z.re) + P.anchor - z.re ≤ L * f := by
      have hlin := add_le_add hloglarge hanchor
      dsimp [L]
      have hmulLog : Real.log (c ^ 2) ≤ Real.log (c ^ 2) * f := by
        simpa using mul_le_mul_of_nonneg_left hf1.le hlogc
      have hmulFloor : A.startFloor ≤ |A.startFloor| * f := by
        calc A.startFloor ≤ |A.startFloor| := le_abs_self _
          _ ≤ |A.startFloor| * f :=
            le_mul_of_one_le_right (abs_nonneg _) hf1.le
      nlinarith
    have hfirst : c ≤ L * f := by
      dsimp [L]
      nlinarith [hf1.le, hlogc, abs_nonneg A.startFloor]
    have henterBound : P.enteringExceptional l ≤ L * f := by
      calc
        P.enteringExceptional l ≤ max c
            (Real.log (c * P.rate j z.re) + P.anchor - z.re) := by simpa [P] using henter
        _ ≤ L * f := max_le hfirst hsecond
    have hreadyLog : T ≤ f := by
      have hmem : (RateExpression.logarithm j, T) ∈ H.comparisons := by
        dsimp [H]
        exact List.mem_ofFn.mpr ⟨j, rfl⟩
      simpa [f, P, RateExpression.eval] using hReady (RateExpression.logarithm j, T) hmem
    have hfrac : 5040 * c * L / eta ≤ f :=
      le_trans (le_max_right _ _) hreadyLog
    have hpay : 5040 * c * L ≤ eta * f := by
      have h := (div_le_iff₀ heta).mp hfrac
      nlinarith
    have hbelow : z ∈ (G.room sign j).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hscale := belowSide_reference_loss_le G hbelow hcG (le_of_lt heta) hpay
    exact henterBound.trans hscale

private theorem next_phase_growth_at_margin_local
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (K : ℝ) (hK : 0 ≤ K)
    (eta : ℝ) (heta : 0 < eta)
    (hside : 2 * (K + 1) / eta ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).fringe →
        B.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        ∀ v : ℂ,
          logPlusNorm v ≤
            K * (((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale
              ⟨j.val + 1, hj⟩ z).re +
            K * (A.test i).path.enteringExceptional ⟨j.val + 1, hj⟩ →
          logPlusNorm v ≤
            eta * (((A.test i).geometry.determination sign j).scale j z).re + K := by
  classical
  obtain ⟨Hclose, hcloseProv, hclose⟩ := fringe_determination_scales_close B
  let etaEnter := eta / (2 * (K + 1))
  have hetaEnter : 0 < etaEnter := by dsimp [etaEnter]; positivity
  obtain ⟨Henter, henterProv, henter⟩ :=
    enteringExceptional_on_fringe_small_local A etaEnter hetaEnter
  let H : RateThreshold m := ⟨Hclose.comparisons ++ Henter.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    change e ∈ Hclose.comparisons ++ Henter.comparisons at he
    rcases List.mem_append.mp he with he | he
    · exact hcloseProv e he
    · exact henterProv e he
  · intro i sign j hj z hz hbaseReady hReady v hv
    have hReadyClose : Hclose.Ready (A.test i).path z.re := by
      intro e he
      exact hReady e (List.mem_append_left _ he)
    have hReadyEnter : Henter.Ready (A.test i).path z.re := by
      intro e he
      exact hReady e (List.mem_append_right _ he)
    let l : Fin m := ⟨j.val + 1, hj⟩
    let G := (A.test i).geometry
    let P := (A.test i).path
    let S := ((G.determination sign j).scale j z).re
    let Q := ((G.determination sign j).scale l z).re
    let Snext := ((G.determination sign l).scale l z).re
    have hjl : j < l := by
      change j.val < j.val + 1
      omega
    have hdom : z ∈ (G.room sign j).domain := hz.1
    have hS : 0 ≤ S := by
      dsimp [S]
      exact (G.scale_re_positive le_rfl hdom).le
    have hQ : 0 ≤ Q := by
      dsimp [Q]
      exact (G.scale_re_positive (le_of_lt hjl) hdom).le
    have hclosePoint := hclose i sign j hj z hz hbaseReady hReadyClose l hjl
    have hdiff :
        ((G.determination sign l).scale l z).re -
            ((G.determination sign j).scale l z).re ≤ 1 := by
      have habs := Complex.abs_re_le_norm
        ((G.determination sign j).scale l z - (G.determination sign l).scale l z)
      have habs' := (abs_le.mp (habs.trans hclosePoint)).1
      rw [Complex.sub_re] at habs'
      linarith
    have hSnext : Snext ≤ Q + 1 := by dsimp [Snext, Q]; linarith [hdiff]
    let tailSum := ∑ q ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale q z).re
    have hlmem : l ∈ Finset.univ.filter (j < ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩
    have hQleSum : Q ≤ tailSum := by
      dsimp [Q, tailSum]
      exact Finset.single_le_sum
        (f := fun q => ((G.determination sign j).scale q z).re)
        (fun q hq => (G.scale_re_positive
          (le_of_lt (Finset.mem_filter.mp hq).2) hdom).le) hlmem
    have hregular : 0 ≤ P.scale j z.re ∧
        0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) := by
      have href : 0 < P.referenceLog j z.re :=
        lt_trans zero_lt_one (G.reference_positive sign j j z.re hdom.1)
      constructor
      · exact (Real.exp_pos _).le
      · exact mul_pos G.constant_positive (Real.rpow_pos_of_pos href _)
    have hbuffer := G.side_buffer sign j z hz
    have hSbuffer : G.sideWeight * tailSum ≤ S := by
      dsimp [S, tailSum]
      have hquot : 0 ≤ P.scale j z.re ∧
          0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) := hregular
      have hratio : 0 ≤ P.scale j z.re ∧
          0 ≤ P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
        ⟨hquot.1, div_nonneg hquot.1 hquot.2.le⟩
      linarith [hbuffer, hratio.2]
    have hQbuffer : G.sideWeight * Q ≤ S := by
      calc
        G.sideWeight * Q ≤ G.sideWeight * tailSum :=
          mul_le_mul_of_nonneg_left hQleSum G.sideWeight_positive.le
        _ ≤ S := hSbuffer
    have hQle : Q ≤ S / G.sideWeight := by
      apply (le_div_iff₀ G.sideWeight_positive).2
      nlinarith [hQbuffer]
    have hweight : 2 * (K + 1) / eta ≤ G.sideWeight :=
      hside.trans (A.test i).side_weight_guard
    have hcross : 2 * (K + 1) ≤ eta * G.sideWeight :=
      by simpa [mul_comm] using (div_le_iff₀ heta).mp hweight
    have hKweight : K ≤ eta / 2 * G.sideWeight := by nlinarith [hcross, hK]
    have hKQ : K * Q ≤ eta / 2 * S := by
      calc
        K * Q ≤ (eta / 2 * G.sideWeight) * Q :=
          mul_le_mul_of_nonneg_right hKweight hQ
        _ = eta / 2 * (G.sideWeight * Q) := by ring
        _ ≤ eta / 2 * S :=
          mul_le_mul_of_nonneg_left hQbuffer (by positivity)
    have henter := henter i sign j hj z hz hReadyEnter
    have hratio : K / (2 * (K + 1)) ≤ (1 : ℝ) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hK]
    have hcoeff : K * etaEnter ≤ eta / 2 := by
      dsimp [etaEnter]
      calc
        K * (eta / (2 * (K + 1))) = eta * (K / (2 * (K + 1))) := by ring
        _ ≤ eta * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hratio heta.le
        _ = eta / 2 := by ring
    have hKD : K * P.enteringExceptional l ≤ eta / 2 * S := by
      calc
        K * P.enteringExceptional l ≤ K * (etaEnter * S) :=
          mul_le_mul_of_nonneg_left henter hK
        _ = (K * etaEnter) * S := by ring
        _ ≤ eta / 2 * S := mul_le_mul_of_nonneg_right hcoeff hS
    calc
      logPlusNorm v ≤ K * Snext + K * P.enteringExceptional l := hv
      _ ≤ K * (Q + 1) + K * P.enteringExceptional l :=
        add_le_add (mul_le_mul_of_nonneg_left hSnext hK) le_rfl
      _ = K * Q + K + K * P.enteringExceptional l := by ring
      _ ≤ eta / 2 * S + K + eta / 2 * S :=
        add_le_add (add_le_add hKQ le_rfl) hKD
      _ = eta * S + K := by ring

/- Source: 04-calculus.tex:299–309; 03-separation.tex:142–155.
Use polySourceChildren_own_growth twice at the same next-band point and
logPlusNorm_mul_le. The product has coefficient 2G, G=polySourceChildGrowth,
including repeated equal factors. The fixed-margin estimate combines
adjacent-determination closeness with a logarithmic bound for the entering
exceptional term. The allowance's exact side cost is 4*(G+1)/delta;
refinement transports that weight to Q. Concatenate thresholds and retain
their exponent provenance. Fringe inclusion supplies both next-band
below-side memberships.
-/
/-- A pair of actual source children spends strictly less than the common
source margin, while counting both growth coefficients.
Source: 04-calculus.tex:299–309; 03-separation.tex:142–155. -/
theorem polySourceChildPair_fringe_growth
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m)
        (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ)
        (hf : (f, α, Mf) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band α Mf).terms)
        (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ)
        (hg : (g, β, Mg) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (c : ℝ) (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
          t.sign t.band β Mg).terms)
        (i : ι) (u v : List (ComplexDerivativeSlot (n + k))),
        u ∈ R.derivatives → v ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        logPlusNorm
          ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet u z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet v z) ≤
          polySourcePairAllowance (polySourceChildGrowth A p R K)
              (polySourceMargin A.toPacketTuple p R) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re +
            2 * polySourceChildGrowth A p R K := by
  classical
  let G := polySourceChildGrowth A p R K
  let δ := polySourceMargin A.toPacketTuple p R
  let η := polySourcePairAllowance G δ
  have hGnonneg : 0 ≤ G := (polySourceChildGrowth_spec A p R K).1
  have hδ : 0 < δ := (polySourceMargin_spec A.toPacketTuple p R).1
  have hallow := polySourcePairAllowance_spec_local G δ hGnonneg hδ
  have hfringeSide : polyFringeSideNeed A p R K ≤ R.minimumSideWeight := by
    calc
      polyFringeSideNeed A p R K = 4 * (G + 1) / δ := by
        simp [polyFringeSideNeed, G, δ]
      _ ≤ polySideNeed A p R K := (polySourceChildGrowth_spec A p R K).2.2
      _ ≤ R.minimumSideWeight := hside
  have hRprep : R.Refines (polyPrepReq A.toPacketTuple A.evaluationMap p R) := by
    change R.Refines
      ((polyOrdinaryEvaluationMap { A.toPacketTuple with evaluationMap := A.evaluationMap } p).prepare R)
    exact (polyOrdinaryEvaluationMap
      { A.toPacketTuple with evaluationMap := A.evaluationMap } p).refines R
  have hsideMargin : 2 * (2 * G + 1) / η ≤ Q.minimumSideWeight := by
    calc
      2 * (2 * G + 1) / η = 4 * (G + 1) / δ := hallow.2.2
      _ = polyFringeSideNeed A p R K := by
        simp [polyFringeSideNeed, G, δ]
      _ ≤ R.minimumSideWeight := hfringeSide
      _ ≤ (polyPrepReq A.toPacketTuple A.evaluationMap p R).minimumSideWeight :=
        hRprep.2.2.2.2.1
      _ ≤ Q.minimumSideWeight := hsrc.2.2.2.2.1
  obtain ⟨Hf, hHf, hfGrowth⟩ :=
    polySourceChildren_own_growth A p hsrc A_base E_base K hG
  obtain ⟨Hg, hHg, hgGrowth⟩ :=
    polySourceChildren_own_growth A p hsrc A_base E_base K hG
  have hdoubleG : 0 ≤ 2 * G := by positivity
  obtain ⟨Hm, hHm, hmarginGrowth⟩ :=
    next_phase_growth_at_margin_local B_base.toUniformPacketBounds (2 * G) hdoubleG
      η hallow.1 hsideMargin
  let H : RateThreshold m := ⟨Hf.comparisons ++ (Hg.comparisons ++ Hm.comparisons)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    change e ∈ Hf.comparisons ++ (Hg.comparisons ++ Hm.comparisons) at he
    rcases List.mem_append.mp he with he | he
    · exact hHf e he
    · rcases List.mem_append.mp he with he | he
      · exact hHg e he
      · exact hHm e he
  · intro t ht hj f α Mf hf a ha g β Mg hg c hc i u v hu hv z hz hbaseReady hReady
    have hReadyF : Hf.Ready (A_base.test i).path z.re := by
      intro e he
      exact hReady e (by simp [H, he])
    have hReadyG : Hg.Ready (A_base.test i).path z.re := by
      intro e he
      exact hReady e (List.mem_append_right _ (List.mem_append_left _ he))
    have hReadyM : Hm.Ready (A_base.test i).path z.re := by
      intro e he
      exact hReady e (List.mem_append_right _ (List.mem_append_right _ he))
    have hfBound := hfGrowth t ht hj f α Mf hf a ha i u hu z hz ⟨hbaseReady.1.1, hReadyF⟩ hbaseReady.2
    have hgBound := hgGrowth t ht hj g β Mg hg c hc i v hv z hz ⟨hbaseReady.1.1, hReadyG⟩ hbaseReady.2
    have hproduct :
        logPlusNorm
          ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet u z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet v z) ≤
          (2 * G) *
              (((A_base.test i).geometry.determination t.sign
                ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
            (2 * G) * (A_base.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩ := by
      calc
        _ ≤
            logPlusNorm ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet u z) +
              logPlusNorm ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet v z) :=
          logPlusNorm_mul_le _ _
        _ ≤
            (G *
                (((A_base.test i).geometry.determination t.sign
                  ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
              G * (A_base.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩) +
            (G *
                (((A_base.test i).geometry.determination t.sign
                  ⟨t.band.val + 1, hj⟩).scale ⟨t.band.val + 1, hj⟩ z).re +
              G * (A_base.test i).path.enteringExceptional ⟨t.band.val + 1, hj⟩) :=
          add_le_add hfBound hgBound
        _ = _ := by ring
    have hafter := hmarginGrowth i t.sign t.band hj z hz hbaseReady.1.2 hReadyM
      _ hproduct
    simpa [η, G] using hafter

end Hilbert16.PacketCalculus.SourceAlgebra
