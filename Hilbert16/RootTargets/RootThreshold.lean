import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-
Stronger numerical thresholds preserve supported sources and safe columns.

Readiness of the new threshold implies readiness of the old one. Every
estimate that mentions a threshold uses that readiness only as a premise, so
the same source terms and the same column remain valid.
Source: 03-separation.tex:149–205.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {E : PacketEvaluation C T}
  {H H' : RateThreshold m}

/-- A point admitted under a stronger threshold is admitted under the weaker one. -/
theorem admittedRegion_of_stronger {sign : Bool} {j : Fin m} {r : PacketRegion}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    T.admittedRegion H' sign j r ⊆ T.admittedRegion H sign j r :=
  PacketTest.admittedRegion_mono subset_rfl le_rfl hready

/-- A source point under a stronger threshold is a source point under the weaker one. -/
theorem sourceRegion_of_stronger {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    T.sourceRegion H' sign j a ⊆ T.sourceRegion H sign j a :=
  fun _ hz => ⟨admittedRegion_of_stronger hready hz.1, hz.2⟩

/-- A supported source remains supported under a stronger threshold. -/
def packetSource_of_stronger {sign : Bool} {j : Fin m}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (S : PacketSource E sign j H) : PacketSource E sign j H' where
  mechanism := S.mechanism
  value := S.value
  support := S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hR hne =>
    S.cost_comparison z hz (hready z.re hR) hne
  cost_positive := fun z hz hR hne =>
    S.cost_positive z hz (hready z.re hR) hne
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := fun z hz hR => S.estimate z hz (hready z.re hR)

/-- A source decomposition remains exact under a stronger threshold. -/
def sourceDecomposition_of_stronger {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (D : SourceDecomposition E sign j a word direction H) :
    SourceDecomposition E sign j a word direction H' where
  count := D.count
  source := fun q => packetSource_of_stronger hready (D.source q)
  atom_domain := (sourceRegion_of_stronger hready).trans D.atom_domain
  exact_sum := fun z hz => D.exact_sum z (sourceRegion_of_stronger hready hz)
  root_count := D.root_count

/-- A safe column for the old threshold is a safe column for the new one. -/
theorem safeColumn_of_stronger {K u : ℝ}
    (hready : ∀ v, H'.Ready T.path v → H.Ready T.path v)
    (h : SafeColumn E H K u) : SafeColumn E H' K u where
  growth := fun sign j α word hword z hz hre hR hd =>
    h.growth sign j α word hword z hz hre ⟨hR.1, hready z.re hR.2⟩ hd
  entering := fun sign j hj α hscale word hword z hcollar hdom hR hd hwindow =>
    h.entering sign j hj α hscale word hword z hcollar hdom
      ⟨hR.1, hready z.re hR.2⟩ hd hwindow
  background_growth := fun sign j α l hlabel word hword z hz hre hR hd =>
    h.background_growth sign j α l hlabel word hword z hz hre ⟨hR.1, hready z.re hR.2⟩ hd
  background_entering :=
    fun sign j hj α l hlabel hscale word hword z hcollar hdom hR hd hwindow =>
      h.background_entering sign j hj α l hlabel hscale word hword z hcollar hdom
        ⟨hR.1, hready z.re hR.2⟩ hd hwindow

variable {ι : Type} {A : ControlledPacketTests F b R ι}
  {Ev : ∀ i, PacketEvaluation C (A.test i)}

/-- A uniform transition estimate survives a stronger threshold. -/
def uniformTransition_of_stronger {t : TransitionRequest m} {K : ℝ}
    (hready : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (U : UniformTransition A Ev t H K) : UniformTransition A Ev t H' K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (U.evaluation i).restrict (admittedRegion_of_stronger (hready i))
  estimate := fun i word hword z hz =>
    U.estimate i word hword z (admittedRegion_of_stronger (hready i) hz)

/-- A positive background transition survives a stronger threshold. -/
def uniformBackgroundTransition_of_stronger {l : Fin m} {sign : Bool} {j : Fin m}
    {M K : ℝ}
    (hready : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (U : UniformBackgroundTransition A Ev l sign j M H K) :
    UniformBackgroundTransition A Ev l sign j M H' K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  cutoff_positive := U.cutoff_positive
  evaluation := fun i => (U.evaluation i).restrict (admittedRegion_of_stronger (hready i))
  estimate := fun i word hword z hz =>
    U.estimate i word hword z (admittedRegion_of_stronger (hready i) hz)
  zero_child := fun i h word hword z hz =>
    U.zero_child i h word hword z (admittedRegion_of_stronger (hready i) hz)

/-- A background-label transition survives a stronger threshold. -/
def uniformBackgroundLabelTransition_of_stronger {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M K : ℝ}
    (hready : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (U : UniformBackgroundLabelTransition A Ev l sign j α M H K) :
    UniformBackgroundLabelTransition A Ev l sign j α M H' K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (U.evaluation i).restrict (admittedRegion_of_stronger (hready i))
  estimate := fun i word hword z hz =>
    U.estimate i word hword z (admittedRegion_of_stronger (hready i) hz)

/-- Uniform packet bounds survive replacement of the threshold by a stronger
one whose comparison expressions already occur in the controlled family. -/
def uniformPacketBounds_of_stronger (B : UniformPacketBounds A Ev)
    (Hnew : RateThreshold m)
    (hready : ∀ i u, Hnew.Ready (A.test i).path u →
      B.threshold.Ready (A.test i).path u)
    (hexpr : ∀ e ∈ Hnew.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    UniformPacketBounds A Ev where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := Hnew
  threshold_expressions := hexpr
  coverage := fun i z hz => B.coverage i z ⟨hz.1, hready i z.re hz.2⟩
  comparisons_diverge := by
    intro i e he
    obtain ⟨t, ht, hte⟩ := hexpr e he
    simpa [hte] using A.comparisons_diverge i t ht
  raw_growth := fun i sign j α word hword z hz =>
    B.raw_growth i sign j α word hword z
      ⟨admittedRegion_of_stronger (T := A.test i) (hready i) hz.1, hz.2⟩
  side_growth := fun i sign j α word hword z hz hd =>
    B.side_growth i sign j α word hword z
      (admittedRegion_of_stronger (T := A.test i) (hready i) hz) hd
  background_raw_growth := fun i sign j α l hlabel word hword z hz hwin hd =>
    B.background_raw_growth i sign j α l hlabel word hword z hz
      ⟨hwin.1, hready i z.re hwin.2⟩ hd
  background_raw_side := fun i sign j α l hlabel word hword z hz hwin hd =>
    B.background_raw_side i sign j α l hlabel word hword z hz
      ⟨hwin.1, hready i z.re hwin.2⟩ hd
  background_jets := by
    obtain ⟨K, hK⟩ := B.background_jets
    exact ⟨K, fun i sign j l word hword z hz hR => hK i sign j l word hword z hz (hready i z.re hR)⟩
  safe_columns := by
    intro i a hstart hinterval
    have hintervalOld : ∀ u ∈ Set.Icc a (a + R.safeIntervalLength),
        B.threshold.Ready (A.test i).path u :=
      fun u hu => hready i u (hinterval u hu)
    obtain ⟨u, hu, hcolumn⟩ := B.safe_columns i a hstart hintervalOld
    exact ⟨u, hu, safeColumn_of_stronger (T := A.test i) (E := Ev i)
      (H := B.threshold) (H' := Hnew) (hready i) hcolumn⟩
  transition := fun t ht =>
    uniformTransition_of_stronger (H := B.threshold) (H' := Hnew) hready
      (B.transition t ht)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := fun i sign j hj l z hz hR =>
    B.background_join i sign j hj l z hz (hready i z.re hR)
  background_fringe := fun i sign j hj l z hz hR =>
    B.background_fringe i sign j hj l z hz (hready i z.re hR)
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    sourceDecomposition_of_stronger (T := A.test i) (E := Ev i)
      (H := B.threshold) (H' := Hnew) (hready i)
      (B.sources i sign j a ha word hw direction)
  source_count := B.source_count
  source_precision := B.source_precision
  source_prefactor := B.source_prefactor
  source_cost_lower := B.source_cost_lower

/-- Differentiated losses survive the same stronger threshold. Source indices
keep their positions because the transported decomposition has the same count.
A point that is active for the new threshold was already active for the old
one, and the source cost is unchanged. -/
def differentiatedPacketBounds_of_stronger (B : DifferentiatedPacketBounds A Ev)
    (Hnew : RateThreshold m)
    (hready : ∀ i u, Hnew.Ready (A.test i).path u →
      B.threshold.Ready (A.test i).path u)
    (hexpr : ∀ e ∈ Hnew.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    DifferentiatedPacketBounds A Ev := by
  let oldBase : UniformPacketBounds A Ev := B.toUniformPacketBounds
  let newBase : UniformPacketBounds A Ev :=
    uniformPacketBounds_of_stronger oldBase Hnew hready hexpr
  let sourceToOld : PacketSourceIndex newBase → PacketSourceIndex oldBase :=
    fun s =>
      { member := s.member
        sign := s.sign
        band := s.band
        atom := s.atom
        requested := s.requested
        word := s.word
        word_requested := s.word_requested
        direction := s.direction
        index := s.index }
  have hterm : ∀ s : PacketSourceIndex newBase,
      s.term = packetSource_of_stronger (T := A.test s.member) (E := Ev s.member)
        (H := oldBase.threshold) (H' := Hnew) (hready s.member)
        (sourceToOld s).term := by
    intro s
    rfl
  have hactive : ∀ (s : PacketSourceIndex newBase) {z : ℂ},
      z ∈ s.active → z ∈ (sourceToOld s).active := by
    intro s z hz
    refine ⟨sourceRegion_of_stronger (T := A.test s.member) (hready s.member) hz.1, ?_⟩
    simpa [hterm s, packetSource_of_stronger] using hz.2
  let Dnew : FixedSourceLossData A Ev newBase := {
    normalization := B.normalization
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := fun s j hj => by
      simpa [hterm s, packetSource_of_stronger] using B.join_precision_room (sourceToOld s) j
        (by simpa [hterm s, packetSource_of_stronger] using hj)
  }
  refine {
    toUniformPacketBounds := newBase
    fixedSourceLossData := Dnew
    sourceLossEvent := ?_
    background_transition := fun l sign j t ht matchAt =>
      uniformBackgroundTransition_of_stronger (H := B.threshold) (H' := Hnew)
        hready (B.background_transition l sign j t ht matchAt)
    background_label_transition := fun l sign j α t ht hα hl =>
      uniformBackgroundLabelTransition_of_stronger (H := B.threshold) (H' := Hnew)
        hready (B.background_label_transition l sign j α t ht hα hl)
    differentiated_background_join := fun i sign j hj l word hword z hz hR =>
      B.differentiated_background_join i sign j hj l word hword z hz
        (hready i z.re hR)
  }
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, hlater⟩ := B.sourceLossEvent epsilon hε
  refine ⟨K₀, ⟨H₀.comparisons ++ B.threshold.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hallowed e he
    · exact B.threshold_expressions e he
  · intro K H hK hH
    have hkeep : ∀ e ∈ H₀.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append.mpr (Or.inl he))
    have hbase : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append.mpr (Or.inr he))
    obtain ⟨hKnn, hbounds⟩ := hlater K H hK hkeep
    refine ⟨hKnn, ?_⟩
    intro _hnew
    have hNum := hbounds hbase
    refine {
      cost_large := fun s z hz hr => by
        simpa [hterm s, packetSource_of_stronger] using
          hNum.cost_large (sourceToOld s) z (hactive s hz) hr
      cutoff_scale_loss := fun s hnone sign j l hjl z hz hr hroom => by
        simpa [hterm s, packetSource_of_stronger] using hNum.cutoff_scale_loss (sourceToOld s)
          (by simpa [hterm s, packetSource_of_stronger] using hnone) sign j l hjl z
          (hactive s hz) hr hroom
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := fun s j hj z hz hr =>
        hNum.join_factor_loss (sourceToOld s) j
          (by simpa [hterm s, packetSource_of_stronger] using hj) z (hactive s hz) hr
    }
    · intro s hnone sign α word hword z hz hr hdem hdomain
      simpa [hterm s, packetSource_of_stronger] using hNum.cutoff_raw_loss (sourceToOld s)
        (by simpa [hterm s, packetSource_of_stronger] using hnone) sign α word hword z
        (hactive s hz) hr hdem hdomain
    · intro s hnone sign j α l hrequested word hword z hz hr hdem hdomain
      simpa [hterm s, packetSource_of_stronger] using hNum.cutoff_background_raw_loss (sourceToOld s)
        (by simpa [hterm s, packetSource_of_stronger] using hnone) sign j α l hrequested word hword z
        (hactive s hz) hr hdem hdomain
    · intro s hnone l word hword z hz hr
      simpa [hterm s, packetSource_of_stronger] using hNum.cutoff_background_loss (sourceToOld s)
        (by simpa [hterm s, packetSource_of_stronger] using hnone) l word hword z (hactive s hz) hr
    · intro s c r hrule hd hl cos hc hmech word hword z hz hr
      simpa [hterm s, packetSource_of_stronger] using hNum.cutoff_rule_loss (sourceToOld s)
        c r hrule hd hl cos hc
        (by simpa [hterm s, packetSource_of_stronger] using hmech) word hword z
        (hactive s hz) hr
    · intro s hnone r hrule hband word hword z hz hr
      simpa [hterm s, packetSource_of_stronger] using hNum.cutoff_normalization_loss (sourceToOld s)
        (by simpa [hterm s, packetSource_of_stronger] using hnone) r hrule hband word hword z
        (hactive s hz) hr
    · intro s j hj r hrule hband word hword z hz hr hcollar
      exact hNum.join_normalization_loss (sourceToOld s) j
        (by simpa [hterm s, packetSource_of_stronger] using hj) r hrule hband word hword z
        (hactive s hz) hr hcollar
    · intro s j hj r hrule hjlt word hword z hz hr hdomain
      exact hNum.later_join_normalization_loss (sourceToOld s) j
        (by simpa [hterm s, packetSource_of_stronger] using hj) r hrule hjlt word hword z
        (hactive s hz) hr hdomain

#print axioms packetSource_of_stronger
#print axioms sourceDecomposition_of_stronger
#print axioms safeColumn_of_stronger
#print axioms uniformTransition_of_stronger
#print axioms uniformBackgroundTransition_of_stronger
#print axioms uniformBackgroundLabelTransition_of_stronger
#print axioms uniformPacketBounds_of_stronger
#print axioms differentiatedPacketBounds_of_stronger

end Hilbert16.RootTargets
