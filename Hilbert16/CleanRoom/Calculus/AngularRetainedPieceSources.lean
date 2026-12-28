import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPieceSourceOrigin
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalPieceSourcesClock
import Hilbert16.PackageProofs.TerminalIsolation.LogDefectWeights
import Hilbert16.PackageProofs.TerminalIsolation.PieceSourceExpansion
import Hilbert16.PackageProofs.TerminalIsolation.PieceValues
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.UniformFamilies
/-! # Original indices of coupled piece terms

The actual source multipliers preserve original indices and halve their individual precisions.
Source: 03-separation.tex:174–205,379–411,1065–1116.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.TerminalIsolation
  (sourceLossSlope sourceLossOffset sourceLossSlope_positive sourceLossOffset_nonneg ellAbsSum
    coupledFactor coupledBackgroundMultiplier coupledFactor_logBound coupled_factor_growth_compare
    coupledBackgroundMultiplier_logBound pieceRawSources
    pieceBackgroundSources coupled_piece_defect_source_expansion thresholdAbove_trans)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}


set_option maxHeartbeats 6000000 in
/-- A coupled piece source comes from the requested raw label or from
one of that band's background sources. -/
def PieceSourceOrigin (B : DifferentiatedPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    (label : PacketLabel m) {H : RateThreshold m} (s : PacketSource (E i) sign j H) : Prop :=
  ∃ a : PacketSourceIndex B.toUniformPacketBounds,
    a.member = i ∧ a.sign = sign ∧ a.band = j ∧
    (a.atom = .raw sign label ∨ ∃ l, a.atom = .background sign j l) ∧
    a.word = [] ∧ a.direction = .path ∧ HEq s.mechanism a.term.mechanism ∧
    s.cost = a.term.cost ∧ s.precision = (1 / 2 : ℝ) * a.term.precision ∧ s.costLower = a.term.costLower ∧
    ∀ z, s.value z ≠ 0 → z ∈ a.active

/-- A measured floor on the original raw and background sources pays
half that floor on any active term of the coupled piece. -/
theorem PieceSourceOrigin.measured_floor {B : DifferentiatedPacketBounds A E} {i : ι}
    {sign : Bool} {j : Fin m} {label : PacketLabel m} {H : RateThreshold m}
    {s : PacketSource (E i) sign j H} (origin : PieceSourceOrigin B i sign j label s)
    {r : ℝ} {z : ℂ} (active : s.value z ≠ 0)
    (floor : ∀ a : PacketSourceIndex B.toUniformPacketBounds,
      a.member = i → a.sign = sign → a.band = j →
      (a.atom = .raw sign label ∨ ∃ l, a.atom = .background sign j l) →
      a.word = [] → a.direction = .path → z ∈ a.active →
      r ≤ a.term.precision * a.term.costLower) :
    r / 2 ≤ s.precision * s.costLower := by
  obtain ⟨a, hi, hs, hj, atom, word, dir, _, _, prec, lower, aActive⟩ := origin
  rw [prec, lower, mul_assoc]
  exact div_le_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr
    (calc r ≤ a.term.precision * a.term.costLower := floor a hi hs hj atom word dir (aActive z active)
      _ = (1 / 2 * (a.term.precision * a.term.costLower)) * 2 := by ring)

/-- The selected piece terms keep their original indices and rates. -/
theorem exists_uniform_piece_source_data_with_origins_clockWithin (B : DifferentiatedPacketBounds A E)
    (p : Fin m) (ell : Space m)
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hzeroth : [] ∈ R.derivatives)
    (paid : NumericalSourceLossesOn E B) {v : ℝ} (clock : ClockValuesAtMost B.threshold v) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧ ClockValuesAtMost H₀ v ∧ ThresholdAbove A H₀ B.threshold ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ H : RateThreshold m, ThresholdAbove A H H₀ →
          ∀ i sign (j : Fin m) (hj : j ≤ p)
            (V : FormulaEvaluation (E i) (coupledFormula sign j p ell)
              (((A.test i).geometry.room sign j).domain ∩
                (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)),
            ∃ (count : ℕ) (source : Fin count → PacketSource (E i) sign j H),
              count ≤ B.sourceCount + m * m * B.sourceCount ∧
              (∀ q, Function.support (source q).value ⊆
                ((A.test i).geometry.room sign j).domain) ∧
              (∀ z ∈ (A.test i).admittedRegion H sign j .band,
                z ∈ (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ →
                pathDefect (V.jet []) z = ∑ q, (source q).value z) ∧
              (∀ q, B.sourcePrecision / 2 ≤ (source q).precision ∧
                (source q).prefactor ≤ K ∧ B.sourcePrecision / 2 ≤ (source q).costLower) ∧
              ∀ q, PieceSourceOrigin B i sign j ⟨j.castSucc, prefixCoefficients ell j⟩ (source q) := by
  classical
  obtain ⟨H₀, hgate, clock₀, hAbove, C₂, hC₂, hfactor, hbackground⟩ :=
    exists_uniform_source_multiplier_bounds_clockWithin B p ell hzeroth paid clock
  refine ⟨H₀, hgate, clock₀, hAbove, B.constant * Real.exp C₂,
    mul_pos B.constant_positive (Real.exp_pos _), ?_⟩
  intro H hH i sign j hj V
  have hHB : ThresholdAbove A H B.threshold := thresholdAbove_trans hH hAbove
  let rawSources := pieceRawSources B hzeroth i sign j ell (hraw sign j hj)
  let backgroundSources := fun r => pieceBackgroundSources B hzeroth i sign j r
  let rawIndex : Fin rawSources.count → PacketSourceIndex B.toUniformPacketBounds := fun q => {
    member := i
    sign := sign
    band := j
    atom := .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩
    requested := Or.inl ⟨prefixCoefficients ell j, rfl, Or.inl (hraw sign j hj)⟩
    word := []
    word_requested := hzeroth
    direction := .path
    index := q
  }
  let backgroundIndex : (r : Fin m) → Fin (backgroundSources r).count →
      PacketSourceIndex B.toUniformPacketBounds := fun r q => {
    member := i
    sign := sign
    band := j
    atom := .background sign j r
    requested := Or.inr (Or.inl ⟨r, rfl⟩)
    word := []
    word_requested := hzeroth
    direction := .path
    index := q
  }
  let rawRegion := (A.test i).sourceRegion B.threshold sign j
    (PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ : PacketAtom C)
  let backgroundRegion := fun r : Fin m =>
    (A.test i).sourceRegion B.threshold sign j (PacketAtom.background sign j r : PacketAtom C)
  have rawExists (q : Fin rawSources.count) :=
    exists_supported_half_source_product_on_with_origin (rawSources.source q) (hHB i) rawRegion
      (coupledFactor (A.test i) sign j p ell) B.sourcePrecision B.constant C₂
      B.sourcePrecision_positive
      (B.source_precision i sign j _ _ [] hzeroth .path q)
      (B.source_prefactor i sign j _ _ [] hzeroth .path q)
      (B.source_cost_lower i sign j _ _ [] hzeroth .path q)
      (fun z hD _ hr hn => hfactor H hH (rawIndex q) hj z ⟨hD, hn⟩ hr)
  have backgroundExists (l r : Fin m) (q : Fin (backgroundSources r).count) := by
    apply exists_supported_half_source_product_on_with_origin ((backgroundSources r).source q) (hHB i)
      (backgroundRegion r)
      (coupledBackgroundMultiplier (A.test i) sign j p ell l r
        (((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []))
      B.sourcePrecision B.constant C₂ B.sourcePrecision_positive
      (B.source_precision i sign j _ _ [] hzeroth .path q)
      (B.source_prefactor i sign j _ _ [] hzeroth .path q)
      (B.source_cost_lower i sign j _ _ [] hzeroth .path q)
    intro z hD hz hr hn
    by_cases hwindow : j ≤ l ∧ l < p
    · exact hbackground H hH (backgroundIndex r q) hj (prefixCoefficients ell j)
        (hraw sign j hj) l r hwindow.1 hwindow.2 z ⟨hD, hn⟩ hr
    · have hcost := (((backgroundSources r).source q).cost_positive z hz (hHB i z.re hr) hn).le
      have hnonneg : 0 ≤ (B.sourcePrecision / 2) *
          ((backgroundSources r).source q).cost z + C₂ :=
        add_nonneg (mul_nonneg (div_nonneg B.sourcePrecision_positive.le (by norm_num)) hcost) hC₂
      simpa [coupledBackgroundMultiplier, hwindow, logPlusNorm] using hnonneg
  let rawProduct (q : Fin rawSources.count) : PacketSource (E i) sign j H :=
    Classical.choose (rawExists q)
  let backgroundProduct (l r : Fin m) (q : Fin (backgroundSources r).count) :
      PacketSource (E i) sign j H := Classical.choose (backgroundExists l r q)
  have rawSpec (q : Fin rawSources.count) := Classical.choose_spec (rawExists q)
  have backgroundSpec (l r : Fin m) (q : Fin (backgroundSources r).count) :=
    Classical.choose_spec (backgroundExists l r q)
  let SourceIndex := Fin rawSources.count ⊕
    (Σ l : Fin m, Σ r : Fin m, Fin (backgroundSources r).count)
  let sourceOnIndex : SourceIndex → PacketSource (E i) sign j H := fun idx =>
    match idx with
    | .inl q => rawProduct q
    | .inr x => backgroundProduct x.1 x.2.1 x.2.2
  let indexEquiv : SourceIndex ≃ Fin (Fintype.card SourceIndex) := Fintype.equivFin SourceIndex
  have hrawCount : rawSources.count ≤ B.sourceCount :=
    B.source_count i sign j _ _ [] hzeroth .path
  have hbackgroundCount (r : Fin m) : (backgroundSources r).count ≤ B.sourceCount :=
    B.source_count i sign j _ _ [] hzeroth .path
  have htotal : Fintype.card SourceIndex ≤ B.sourceCount + m * m * B.sourceCount := by
    have hsum : (∑ l : Fin m, ∑ r : Fin m, (backgroundSources r).count) ≤
        m * m * B.sourceCount := by
      calc
        _ ≤ ∑ l : Fin m, ∑ r : Fin m, B.sourceCount :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun r _ => hbackgroundCount r
        _ = _ := by simp [mul_assoc]
    simpa [SourceIndex, Fintype.card_sum, Fintype.card_sigma] using Nat.add_le_add hrawCount hsum
  have hsupport (idx : SourceIndex) : Function.support (sourceOnIndex idx).value ⊆
      ((A.test i).geometry.room sign j).domain := by
    cases idx with
    | inl q => exact (rawSpec q).2.2.1
    | inr x => exact (backgroundSpec x.1 x.2.1 x.2.2).2.2.1
  have hwithin (idx : SourceIndex) :
      B.sourcePrecision / 2 ≤ (sourceOnIndex idx).precision ∧
        (sourceOnIndex idx).prefactor ≤ B.constant * Real.exp C₂ ∧
        B.sourcePrecision / 2 ≤ (sourceOnIndex idx).costLower := by
    cases idx with
    | inl q => exact (rawSpec q).2.2.2.1
    | inr x => exact (backgroundSpec x.1 x.2.1 x.2.2).2.2.2.1
  have horigin (idx : SourceIndex) :
      PieceSourceOrigin B i sign j ⟨j.castSucc, prefixCoefficients ell j⟩ (sourceOnIndex idx) := by
    rcases idx with q | ⟨l, r, q⟩
    · obtain ⟨mechanism, _, _, _, cost, precision, lower, active⟩ := rawSpec q
      exact ⟨rawIndex q, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, heq_of_eq mechanism,
        cost, precision, lower, active⟩
    · obtain ⟨mechanism, _, _, _, cost, precision, lower, active⟩ := backgroundSpec l r q
      exact ⟨backgroundIndex r q, rfl, rfl, rfl, Or.inr ⟨r, rfl⟩, rfl, rfl, heq_of_eq mechanism,
        cost, precision, lower, active⟩
  refine ⟨Fintype.card SourceIndex, fun q => sourceOnIndex (indexEquiv.symm q), htotal,
    fun q => hsupport (indexEquiv.symm q), ?_, fun q => hwithin (indexEquiv.symm q),
    fun q => horigin (indexEquiv.symm q)⟩
  intro z hz hzD
  have hzB : z ∈ (A.test i).admittedRegion B.threshold sign j .band :=
    ⟨hz.1, hz.2.1, hHB i z.re hz.2.2⟩
  have hroom : z ∈ ((A.test i).geometry.room sign j).domain := hz.1.1
  have hrawRegion : z ∈ rawRegion :=
    ⟨hzB, Or.inl ⟨j, prefixCoefficients ell j, rfl, hraw sign j hj, hz.1⟩⟩
  have hrawValue (q : Fin rawSources.count) : (rawProduct q).value z =
      coupledFactor (A.test i) sign j p ell z * (rawSources.source q).value z :=
    (rawSpec q).2.1 z hrawRegion hroom
  have hbackgroundValue (l r : Fin m) (q : Fin (backgroundSources r).count) :
      (backgroundProduct l r q).value z =
        coupledBackgroundMultiplier (A.test i) sign j p ell l r
          (((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []) z *
            ((backgroundSources r).source q).value z :=
    (backgroundSpec l r q).2.1 z ⟨hzB, trivial⟩ hroom
  have hindexSum : (∑ idx : SourceIndex, (sourceOnIndex idx).value z) =
      (∑ q, coupledFactor (A.test i) sign j p ell z * (rawSources.source q).value z) +
        ∑ l : Fin m, ∑ r : Fin m, ∑ q,
          coupledBackgroundMultiplier (A.test i) sign j p ell l r
            (((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []) z *
              ((backgroundSources r).source q).value z := by
    simp only [SourceIndex, sourceOnIndex, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp_rw [hrawValue, hbackgroundValue]
  calc
    _ = (∑ q, coupledFactor (A.test i) sign j p ell z * (rawSources.source q).value z) +
        ∑ l : Fin m, ∑ r : Fin m, ∑ q,
          coupledBackgroundMultiplier (A.test i) sign j p ell l r
            (((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []) z *
              ((backgroundSources r).source q).value z :=
      coupled_piece_defect_source_expansion B hzeroth i sign j p ell V (hraw sign j hj)
        hzB hzD
    _ = ∑ idx : SourceIndex, (sourceOnIndex idx).value z := hindexSum.symm
    _ = ∑ q : Fin (Fintype.card SourceIndex), (sourceOnIndex (indexEquiv.symm q)).value z :=
      (Equiv.sum_comp indexEquiv.symm (fun idx => (sourceOnIndex idx).value z)).symm

/-- At the selected readiness gate the piece carries its assembly rates and exact origins. -/
theorem exists_uniform_piece_sources_with_origins_clockWithin {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (p : Fin m) (ell : Space m)
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hzeroth : [] ∈ R.derivatives)
    (paid : NumericalSourceLossesOn E B) {v : ℝ} (clock : ClockValuesAtMost B.threshold v)
    (hnorm : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧ ClockValuesAtMost H₀ v ∧ ∃ (N : ℕ) (c K : ℝ), 0 < c ∧ 0 < K ∧ c = B.sourcePrecision / 2 ∧
      ∀ H : RateThreshold m, ThresholdAbove A H H₀ → ThresholdAbove A H B.threshold →
        ∀ i sign (j : Fin m) (_hj : j ≤ p)
          (V : FormulaEvaluation (E i) (coupledFormula sign j p ell)
            (((A.test i).geometry.room sign j).domain ∩
              (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)),
          ∃ P : PieceSourcesAt (E i) H sign j (V.jet []), P.count ≤ N ∧
            (∀ q, sourceWithin (P.source q) c K) ∧
            ∀ q, PieceSourceOrigin B i sign j ⟨j.castSucc, prefixCoefficients ell j⟩ (P.source q) := by
  obtain ⟨H₀, hgate, clock₀, _, K, hK, data⟩ :=
    exists_uniform_piece_source_data_with_origins_clockWithin B p ell hraw hzeroth paid clock
  refine ⟨H₀, hgate, clock₀, B.sourceCount + m * m * B.sourceCount, B.sourcePrecision / 2, K,
    half_pos B.sourcePrecision_positive, hK, rfl, ?_⟩
  intro H hH hB i sign j hj V
  obtain ⟨count, source, hcount, support, hexact, hbounds, origins⟩ := data H hH i sign j hj V
  refine ⟨⟨count, source, support, ?_⟩, hcount, hbounds, origins⟩
  intro z hz
  have hw : (A.test i).InWindow B.threshold z.re := ⟨hz.2.1, hB i z.re hz.2.2⟩
  exact hexact z hz ((B.coverage i z hw).1 sign _
    (Or.inl ⟨j, _, rfl, hraw sign j hj, hz.1⟩))

#print axioms exists_uniform_piece_sources_with_origins_clockWithin
#print axioms PieceSourceOrigin.measured_floor
#print axioms exists_uniform_piece_source_data_with_origins_clockWithin

end Hilbert16.CleanRoom
