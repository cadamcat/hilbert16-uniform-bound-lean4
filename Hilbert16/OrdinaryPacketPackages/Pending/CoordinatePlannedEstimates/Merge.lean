import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Merged threshold and constant

The coordinate bounds and the base response are controlled at different
thresholds and constants. Concatenating the thresholds and taking the maximum
constant keeps both regimes.
Source: 04-calculus.tex:46–77,90–158. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.CoordinatePlannedEstimates

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### One threshold and one constant for both bound regimes -/

def mergedThreshold (H1 H2 : RateThreshold m) : RateThreshold m where
  comparisons := H1.comparisons ++ H2.comparisons

lemma ready_left {H1 H2 : RateThreshold m} {path : FreePath F} {u : ℝ}
    (h : (mergedThreshold H1 H2).Ready path u) : H1.Ready path u :=
  fun e he => h e (List.mem_append_left _ he)

lemma ready_right {H1 H2 : RateThreshold m} {path : FreePath F} {u : ℝ}
    (h : (mergedThreshold H1 H2).Ready path u) : H2.Ready path u :=
  fun e he => h e (List.mem_append_right _ he)

lemma admitted_of_ready {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {H H' : RateThreshold m} {sign : Bool} {band : Fin m} {r : PacketRegion}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    T.admittedRegion H' sign band r ⊆ T.admittedRegion H sign band r :=
  PacketTest.admittedRegion_mono subset_rfl le_rfl hready

lemma source_of_ready {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C : PacketCore Tag F n b} {H H' : RateThreshold m} {sign : Bool} {band : Fin m}
    {a : PacketAtom C} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    T.sourceRegion H' sign band a ⊆ T.sourceRegion H sign band a :=
  fun _ hz => ⟨admitted_of_ready hready hz.1, hz.2⟩

lemma logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z :=
  Real.log_nonneg (le_max_left (1 : ℝ) ‖z‖)

lemma logPlus_mono {c c' s L : ℝ} (hc : 0 < c) (hc' : c ≤ c') (hL : L ≤ c * s)
    (hnn : 0 ≤ L) : L ≤ c' * s := by
  have hL' : L ≤ s * c := by simpa [mul_comm] using hL
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_left (hnn.trans hL') hc
  exact hL.trans (mul_le_mul_of_nonneg_right hc' hs)

lemma logPlus_add_mono {c c' s e L : ℝ} (hc : 0 < c) (hc' : c ≤ c')
    (hL : L ≤ c * s + c * e) (hnn : 0 ≤ L) : L ≤ c' * s + c' * e := by
  have hsum : L ≤ c * (s + e) := by
    rw [mul_add]
    exact hL
  have hsum' : L ≤ (s + e) * c := by simpa [mul_comm] using hsum
  have hse : 0 ≤ s + e := nonneg_of_mul_nonneg_left (hnn.trans hsum') hc
  calc
    L ≤ c * (s + e) := hsum
    _ ≤ c' * (s + e) := mul_le_mul_of_nonneg_right hc' hse
    _ = c' * s + c' * e := mul_add c' s e

def strengthenPacketSource {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C : PacketCore Tag F n b} {E : PacketEvaluation C T} {sign : Bool} {band : Fin m}
    {H H' : RateThreshold m} (s : PacketSource E sign band H)
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u) : PacketSource E sign band H' where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hready z.re hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z hz (hready z.re hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (hready z.re hr)

def strengthenDecomposition {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C : PacketCore Tag F n b} {E : PacketEvaluation C T} {sign : Bool} {band : Fin m}
    {a : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H H' : RateThreshold m}
    (S : SourceDecomposition E sign band a word direction H)
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    SourceDecomposition E sign band a word direction H' where
  count := S.count
  source := fun q => strengthenPacketSource (S.source q) hready
  atom_domain := (source_of_ready hready).trans S.atom_domain
  exact_sum := fun z hz => S.exact_sum z (source_of_ready hready hz)
  root_count := S.root_count

def strengthenSafeColumn {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C : PacketCore Tag F n b} {E : PacketEvaluation C T} {H H' : RateThreshold m} {K K' u : ℝ}
    (hready : ∀ v, H'.Ready T.path v → H.Ready T.path v) (hc : 0 < K) (hc' : K ≤ K')
    (sc : SafeColumn E H K u) : SafeColumn E H' K' u where
  growth := fun sign band α word hw z hz hzu hr hd =>
    logPlus_mono hc hc'
      (sc.growth sign band α word hw z hz hzu ⟨hr.1, hready _ hr.2⟩ hd)
      (logPlusNorm_nonneg _)
  entering := fun sign band hj α hent word hw z hz1 hz2 hr hd hlog =>
    logPlus_mono hc hc'
      (sc.entering sign band hj α hent word hw z hz1 hz2 ⟨hr.1, hready _ hr.2⟩ hd hlog)
      (logPlusNorm_nonneg _)
  background_growth := fun sign band α l hl word hw z hz hzu hr hd =>
    logPlus_mono hc hc'
      (sc.background_growth sign band α l hl word hw z hz hzu ⟨hr.1, hready _ hr.2⟩ hd)
      (logPlusNorm_nonneg _)
  background_entering := fun sign band hj α l hl hent word hw z hz1 hz2 hr hd hlog =>
    logPlus_mono hc hc'
      (sc.background_entering sign band hj α l hl hent word hw z hz1 hz2
        ⟨hr.1, hready _ hr.2⟩ hd hlog)
      (logPlusNorm_nonneg _)

def strengthenBackground {R : PacketRequest m n k b} {ι : Type}
    {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {band : Fin m} {M : ℝ}
    {H H' : RateThreshold m} {K K' : ℝ}
    (U : UniformBackgroundTransition A E l sign band M H K)
    (hready : ∀ i (z : ℂ),
      H'.Ready (A.test i).path (Complex.re z) → H.Ready (A.test i).path (Complex.re z))
    (hK : K ≤ K') : UniformBackgroundTransition A E l sign band M H' K' where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation := fun i => (U.evaluation i).restrict
    (admitted_of_ready (T := A.test i) fun u h => hready i (u : ℂ) h)
  estimate := fun i word hw z hz =>
    (U.estimate i word hw z (admitted_of_ready (fun u h => hready i (u : ℂ) h) hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
  zero_child := fun i h word hw z hz =>
    U.zero_child i h word hw z (admitted_of_ready (fun u h => hready i (u : ℂ) h) hz)

def strengthenLabel {R : PacketRequest m n k b} {ι : Type}
    {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {band : Fin m}
    {α : Space band.val} {M : ℝ} {H H' : RateThreshold m} {K K' : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign band α M H K)
    (hready : ∀ i (z : ℂ),
      H'.Ready (A.test i).path (Complex.re z) → H.Ready (A.test i).path (Complex.re z))
    (hK : K ≤ K') : UniformBackgroundLabelTransition A E l sign band α M H' K' where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (U.evaluation i).restrict
    (admitted_of_ready (T := A.test i) fun u h => hready i (u : ℂ) h)
  estimate := fun i word hw z hz =>
    (U.estimate i word hw z (admitted_of_ready (fun u h => hready i (u : ℂ) h) hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)

def mergedUniform {R : PacketRequest m n k b} {ι : Type} {C : PacketCore Tag F n b}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B' : DifferentiatedPacketBounds A E) (H0 : RateThreshold m) (K0 : ℝ)
    (hdiv0 : ∀ i e, e ∈ H0.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop)
    (hexpr0 : ∀ e ∈ H0.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (transition : ∀ t ∈ R.transitions,
      UniformTransition A E t (mergedThreshold B'.threshold H0) (max B'.constant K0)) :
    UniformPacketBounds A E where
  constant := max B'.constant K0
  constant_positive := lt_max_of_lt_left B'.constant_positive
  threshold := mergedThreshold B'.threshold H0
  threshold_expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact B'.threshold_expressions e he
    · exact hexpr0 e he
  coverage := fun i z hz => B'.coverage i z ⟨hz.1, ready_left hz.2⟩
  comparisons_diverge := by
    intro i e he
    rcases List.mem_append.mp he with he | he
    · exact B'.comparisons_diverge i e he
    · exact hdiv0 i e he
  raw_growth := fun i sign band α word hw z hz =>
    logPlus_add_mono B'.constant_positive (le_max_left _ _)
      (B'.raw_growth i sign band α word hw z
        ⟨admitted_of_ready (T := A.test i) (fun _ hr => ready_left hr) hz.1, hz.2⟩)
      (logPlusNorm_nonneg _)
  side_growth := fun i sign band α word hw z hz hd =>
    logPlus_mono B'.constant_positive (le_max_left _ _)
      (B'.side_growth i sign band α word hw z
        (admitted_of_ready (T := A.test i) (fun _ hr => ready_left hr) hz) hd)
      (logPlusNorm_nonneg _)
  background_raw_growth := fun i sign band α l hl word hw z hz hwin hd =>
    logPlus_add_mono B'.constant_positive (le_max_left _ _)
      (B'.background_raw_growth i sign band α l hl word hw z hz
        ⟨hwin.1, ready_left hwin.2⟩ hd)
      (logPlusNorm_nonneg _)
  background_raw_side := fun i sign band α l hl word hw z hz hwin hd =>
    logPlus_mono B'.constant_positive (le_max_left _ _)
      (B'.background_raw_side i sign band α l hl word hw z hz ⟨hwin.1, ready_left hwin.2⟩ hd)
      (logPlusNorm_nonneg _)
  background_jets := by
    obtain ⟨K, hK⟩ := B'.background_jets
    exact ⟨K, fun i sign band l word hw z hz hr => hK i sign band l word hw z hz (ready_left hr)⟩
  safe_columns := by
    intro i a ha hready
    have hready' : ∀ u ∈ Set.Icc a (a + R.safeIntervalLength),
        B'.threshold.Ready (A.test i).path u := fun u hu => ready_left (hready u hu)
    obtain ⟨u, hu, hsc⟩ := B'.safe_columns i a ha hready'
    exact ⟨u, hu, strengthenSafeColumn (fun _ hr => ready_left hr) B'.constant_positive
      (le_max_left _ _) hsc⟩
  transition := transition
  joinPrecision := B'.joinPrecision
  joinPrecision_positive := B'.joinPrecision_positive
  fringePrecision := B'.fringePrecision
  fringePrecision_positive := B'.fringePrecision_positive
  background_join := fun i sign band h l z hz hr =>
    (B'.background_join i sign band h l z hz (ready_left hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  background_fringe := fun i sign band h l z hz hr =>
    (B'.background_fringe i sign band h l z hz (ready_left hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  sourceCount := B'.sourceCount
  sourcePrecision := B'.sourcePrecision
  sourcePrecision_positive := B'.sourcePrecision_positive
  sources := fun i sign band a ha word hw direction =>
    strengthenDecomposition (B'.sources i sign band a ha word hw direction)
      (fun _ hr => ready_left (H1 := B'.threshold) (H2 := H0) hr)
  source_count := fun i sign band a ha word hw direction =>
    B'.source_count i sign band a ha word hw direction
  source_precision := fun i sign band a ha word hw direction q =>
    B'.source_precision i sign band a ha word hw direction q
  source_prefactor := fun i sign band a ha word hw direction q =>
    (B'.source_prefactor i sign band a ha word hw direction q).trans (le_max_left _ _)
  source_cost_lower := fun i sign band a ha word hw direction q =>
    B'.source_cost_lower i sign band a ha word hw direction q

def oldSourceIndex {R : PacketRequest m n k b} {ι : Type} {C : PacketCore Tag F n b}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B' : DifferentiatedPacketBounds A E) (H0 : RateThreshold m) (K0 : ℝ)
    (hdiv0 : ∀ i e, e ∈ H0.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop)
    (hexpr0 : ∀ e ∈ H0.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (transition : ∀ t ∈ R.transitions,
      UniformTransition A E t (mergedThreshold B'.threshold H0) (max B'.constant K0))
    (s : PacketSourceIndex (mergedUniform B' H0 K0 hdiv0 hexpr0 transition)) :
    PacketSourceIndex B'.toUniformPacketBounds where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

theorem oldSource_active {R : PacketRequest m n k b} {ι : Type}
    {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B' : DifferentiatedPacketBounds A E}
    {H0 : RateThreshold m} {K0 : ℝ}
    {hdiv0 : ∀ i e, e ∈ H0.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop}
    {hexpr0 : ∀ e ∈ H0.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1}
    {transition : ∀ t ∈ R.transitions,
      UniformTransition A E t (mergedThreshold B'.threshold H0) (max B'.constant K0)}
    {s : PacketSourceIndex (mergedUniform B' H0 K0 hdiv0 hexpr0 transition)} {z : ℂ}
    (hz : z ∈ s.active) :
    z ∈ (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s).active := by
  exact ⟨source_of_ready (T := A.test s.member) (fun _ hr => ready_left hr) hz.1, hz.2⟩

def mergedDifferentiated {R : PacketRequest m n k b} {ι : Type}
    {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B' : DifferentiatedPacketBounds A E)
    (H0 : RateThreshold m) (K0 : ℝ)
    (hdiv0 : ∀ i e, e ∈ H0.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop)
    (hexpr0 : ∀ e ∈ H0.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (transition : ∀ t ∈ R.transitions,
      UniformTransition A E t (mergedThreshold B'.threshold H0) (max B'.constant K0))
    (background : ∀ l sign (band : Fin m) t, t ∈ R.transitions → t.Matches sign band 0 →
      UniformBackgroundTransition A E l sign band t.budget (mergedThreshold B'.threshold H0)
        (max B'.constant K0)) :
    DifferentiatedPacketBounds A E where
  toUniformPacketBounds := mergedUniform B' H0 K0 hdiv0 hexpr0 transition
  fixedSourceLossData :=
    { normalization := B'.normalization
      joinWeight := B'.joinWeight
      joinWeight_nonnegative := B'.joinWeight_nonnegative
      joinReserve := B'.joinReserve
      joinReserve_positive := B'.joinReserve_positive
      joinReserve_lt_one := B'.joinReserve_lt_one
      join_precision_room := fun s band hj =>
        B'.join_precision_room (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) band hj }
  sourceLossEvent := by
    intro epsilon hε
    obtain ⟨K₁, H₁, hallowed, htail⟩ := B'.sourceLossEvent epsilon hε
    refine ⟨K₁, H₁, hallowed, fun K H hK hH => ?_⟩
    obtain ⟨hKnn, hrest⟩ := htail K H hK hH
    refine ⟨hKnn, fun hcmp => ?_⟩
    have Bold := hrest fun e he => hcmp e (List.mem_append_left _ he)
    exact
      { cost_large := fun s z hz hr =>
          Bold.cost_large (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) z (oldSource_active hz) hr
        cutoff_raw_loss := fun s hs sign α word hw z hz hr hdem hd =>
          Bold.cutoff_raw_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) hs sign α word hw z
            (oldSource_active hz) hr hdem hd
        cutoff_background_raw_loss := fun s hs sign band α l hl word hw z hz hr hdem hd =>
          Bold.cutoff_background_raw_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) hs sign band α
            l hl word hw z (oldSource_active hz) hr hdem hd
        cutoff_background_loss := fun s hs l word hw z hz hr =>
          Bold.cutoff_background_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) hs l word hw z
            (oldSource_active hz) hr
        cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hw z hz hready =>
          Bold.cutoff_rule_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) c r hr hd hl cos hc
            hmech word hw z (oldSource_active hz) hready
        cutoff_normalization_loss := fun s hs r hr hb word hw z hz hready =>
          Bold.cutoff_normalization_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) hs r hr hb
            word hw z (oldSource_active hz) hready
        cutoff_scale_loss := fun s hs sign band l hjl z hz hr hd =>
          Bold.cutoff_scale_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) hs sign band l hjl z
            (oldSource_active hz) hr hd
        join_normalization_loss := fun s band hj r hr hb word hw z hz hready hcol =>
          Bold.join_normalization_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) band hj r hr hb
            word hw z (oldSource_active hz) hready hcol
        later_join_normalization_loss := fun s band hj r hr hb word hw z hz hready hd =>
          Bold.later_join_normalization_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) band hj r
            hr hb word hw z (oldSource_active hz) hready hd
        join_factor_loss := fun s band hj z hz hready =>
          Bold.join_factor_loss (oldSourceIndex B' H0 K0 hdiv0 hexpr0 transition s) band hj z
            (oldSource_active hz) hready }
  background_transition := background
  background_label_transition := fun l sign band α t ht hα hreq =>
    strengthenLabel (B'.background_label_transition l sign band α t ht hα hreq)
      (fun _ _ hr => ready_left hr) (le_max_left _ _)
  differentiated_background_join := fun i sign band h l word hw z hz hr =>
    (B'.differentiated_background_join i sign band h l word hw z hz (ready_left hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end Hilbert16.OrdinaryPacketPackages.CoordinatePlannedEstimates
