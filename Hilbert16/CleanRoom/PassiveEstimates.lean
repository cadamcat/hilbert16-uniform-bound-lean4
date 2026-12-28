import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveChart
import Hilbert16.CleanRoom.PassiveCut
import Hilbert16.CleanRoom.PassiveServed
import Hilbert16.CleanRoom.PassiveShadow
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Bounds
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveJetFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveLabelGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveLossFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveSourceFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
/-! # Joint estimates and replies under a passive extension

A list request of the extended germ over an old list request has, in a room over the old larger set, the working
list request whose members keep every old control and room demand, request the pulled old words and their own, and
use the room. A family of it projects to a family of the old working request. The joint estimates of the old members
along the projected family lift to joint estimates of the extended members along the family itself: every requested
jet is the old jet along the unlifted word, or zero along a passive slot, where the right side is at least the old
bound at the empty word; the differentiated bounds, the sources and their losses are those of the passive library.
The reply of an answered request lifts with the seeds projected, the truncations lifted, the good inputs read through
the projection and the growth constants of the pushed requests.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429,1077–1105,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### Words of a working request -/

section Words

variable {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}

/-- The old word of a word of a working request is an old word: an unlifted word is a requested old word, or the push
of a requested new word, and a word with a passive slot has the empty word as old word, a pushed subword. -/
theorem oldWord_mem (hW : WordsOver R W) {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives) : passiveOldWord n q k word ∈ W.derivatives := by
  have hw' : word ∈ passivePullWords W.derivatives ∪ R.derivatives := hw
  rcases Finset.mem_union.mp hw' with h | h
  · obtain ⟨v, hv, rfl⟩ := ((passiveWordFacts n q k).2.2.1 W.derivatives word).mp h
    simpa [passiveOldWord, (passiveJetFacts n q k).1 v] using hv
  · cases hu : passiveUnliftWord n q k word with
    | none =>
      have hnil : ([] : List (ComplexDerivativeSlot ((n + q) + k))) ∈ R.derivatives :=
        R.derivatives_sublist word h [] (List.nil_sublist word)
      have hpush : ([] : List (ComplexDerivativeSlot (n + k))) ∈ passivePushWords R.derivatives :=
        ((passiveWordFacts n q k).2.1 R.derivatives []).mpr (by simpa [passiveLiftWord] using hnil)
      simpa [passiveOldWord, hu] using hW hpush
    | some v =>
      have hlift : passiveLiftWord n q k v = word := (passiveJetFacts n q k).2.1 word v hu
      have hpush : v ∈ passivePushWords R.derivatives :=
        ((passiveWordFacts n q k).2.1 R.derivatives v).mpr (by rw [hlift]; exact h)
      simpa [passiveOldWord, hu] using hW hpush

/-- A lifted jet along a word of a working request is bounded by every bound of the old jets along the old words. -/
theorem lifted_logPlusNorm_le (hW : WordsOver R W)
    {word : List (ComplexDerivativeSlot ((n + q) + k))} (hw : word ∈ (passiveWorkingRequest r R W).derivatives)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ) {rhs : ℝ}
    (hold : ∀ v ∈ W.derivatives, logPlusNorm (J v z) ≤ rhs) :
    logPlusNorm (passiveLiftedJet n q k J word z) ≤ rhs := by
  have hword := oldWord_mem hW hw
  cases hu : passiveUnliftWord n q k word with
  | none =>
    have hnil : ([] : List (ComplexDerivativeSlot (n + k))) ∈ W.derivatives := by
      simpa [passiveOldWord, hu] using hword
    have h0 : passiveLiftedJet n q k J word z = 0 := by simp [passiveLiftedJet, hu]
    rw [h0, show logPlusNorm (0 : ℂ) = 0 by simp [logPlusNorm]]
    exact (logPlusNorm_nonneg _).trans (hold [] hnil)
  | some v =>
    have hv : v ∈ W.derivatives := by simpa [passiveOldWord, hu] using hword
    have h1 : passiveLiftedJet n q k J word z = J v z := by simp [passiveLiftedJet, hu]
    rw [h1]
    exact hold v hv

end Words

/-! ### Single evaluations -/

section Single

variable {P : RealPacketField Tag F n b} {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)} {T : PacketTest F (n + q) (Fin.append b r) (roomRequest r R W O)}

/-- A safe column of the projected test is safe for the lifted evaluation. -/
theorem passiveSafeColumn (hO : RoomOver O W) (hW : WordsOver R W)
    {E : PacketEvaluation P.core (cutPushTest hO T)} {H : RateThreshold m} {K u : ℝ}
    (safe : SafeColumn E H K u) : SafeColumn (liftEvaluation hO E) H K u :=
  ⟨fun sign j α word hw z hz hre hready hdem =>
      lifted_logPlusNorm_le hW hw (E.raw sign ⟨j.castSucc, α⟩).jet z fun v hv =>
        safe.growth sign j α v hv z hz hre hready hdem,
    fun sign j hj α hexc word hw z hz hz' hready hdem hwin =>
      lifted_logPlusNorm_le hW hw (E.raw sign ⟨j.castSucc, α⟩).jet z fun v hv =>
        safe.entering sign j hj α hexc v hv z hz hz' hready hdem hwin,
    fun sign j α l hl word hw z hz hre hready hdem =>
      lifted_logPlusNorm_le hW hw (E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet z fun v hv =>
        safe.background_growth sign j α l hl v hv z hz hre hready hdem,
    fun sign j hj α l hl hexc word hw z hz hz' hready hdem hwin =>
      lifted_logPlusNorm_le hW hw (E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet z fun v hv =>
        safe.background_entering sign j hj α l hl hexc v hv z hz hz' hready hdem hwin⟩

/-- Column growth of the projected test lifts. -/
theorem passiveColumnGrowth (hO : RoomOver O W) (hW : WordsOver R W)
    {E : PacketEvaluation P.core (cutPushTest hO T)} {K : ℝ} {z : ℂ}
    (h : ColumnGrowth W E K z) : ColumnGrowth (roomRequest r R W O) (liftEvaluation hO E) K z where
  raw sign j α word hw here demand inside :=
    lifted_logPlusNorm_le hW hw (E.raw sign ⟨j.castSucc, α⟩).jet z fun v hv =>
      h.raw sign j α v hv here demand inside
  background sign j α l asked word hw here demand inside :=
    lifted_logPlusNorm_le hW hw (E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet z fun v hv =>
      h.background sign j α l asked v hv here demand inside

/-- The real source path of the projected test is the projection of the real source path of the test. -/
theorem source_cutPush (hO : RoomOver O W) (u : ℝ) :
    passiveInputProjection (𝕜 := ℝ) n q k (packetRealSourcePath T u) = packetRealSourcePath (cutPushTest hO T) u := by
  change passiveInputProjection (𝕜 := ℝ) n q k
      (Fin.append (T.ordinary.real_reference u) fun j => (Complex.exp (T.path.freeLog u j)).re) =
    Fin.append (passiveOrdinaryProjection (𝕜 := ℝ) n q (T.ordinary.real_reference u))
      fun j => (Complex.exp (T.path.freeLog u j)).re
  exact passiveInputProjection_append _ _

end Single

/-! ### Cutoffs, truncations and requests of the growth -/

/-- An evaluation of a pulled function vanishes along a word with a passive slot. -/
theorem pulled_jet_eq_zero {g : LiftedFunction Tag (n + k)} {D : Set ℂ} {input : ℂ → ComplexSpace ((n + q) + k)}
    (V : LiftedEvaluation (passivePull n q k g) D input) {z : ℂ} (hz : z ∈ D)
    {word : List (ComplexDerivativeSlot ((n + q) + k))} (hword : passiveUnliftWord n q k word = none) :
    V.jet word z = 0 := by
  obtain ⟨U, rep, _, hzU, _, hrep⟩ := V.locally_represented z hz
  have hdom : input z ∈ (passivePull n q k g).domain rep := (hrep z ⟨hzU, hz⟩).1
  have hprojected : passiveInputProjection (𝕜 := ℂ) n q k (input z) ∈ g.domain rep := by
    simpa [passivePull, LiftedFunction.linearPullback] using hdom
  have hzero := ((passiveJetFacts n q k).2.2 (g.value rep) (g.domain rep)
    (g.domain_open rep) (g.smooth rep) (input z) hprojected).2 word hword
  calc
    V.jet word z = complexIndependentJet word ((passivePull n q k g).value rep) (input z) := (hrep z ⟨hzU, hz⟩).2 word
    _ = 0 := hzero

/-- An old evaluation which agrees with the projection of an evaluation of the pulled function agrees, lifted, with
it. -/
theorem lifted_jet_eq {g : LiftedFunction Tag (n + k)} {D D' : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    {input' : ℂ → ComplexSpace ((n + q) + k)} (hinput : ∀ z, passiveInputProjection (𝕜 := ℂ) n q k (input' z) = input z)
    (V : LiftedEvaluation g D input) (V' : LiftedEvaluation (passivePull n q k g) D' input') {z : ℂ} (hz : z ∈ D')
    (h : ∀ v, V.jet v z = (passivePushLifted hinput V').jet v z) (word : List (ComplexDerivativeSlot ((n + q) + k))) :
    (passiveLiftLifted hinput V).jet word z = V'.jet word z := by
  cases hu : passiveUnliftWord n q k word with
  | none =>
    rw [pulled_jet_eq_zero V' hz hu]
    change passiveLiftedJet n q k V.jet word z = 0
    simp [passiveLiftedJet, hu]
  | some v =>
    have hlift := (passiveJetFacts n q k).2.1 word v hu
    change passiveLiftedJet n q k V.jet word z = _
    simp only [passiveLiftedJet, hu]
    rw [h v]
    change V'.jet (passiveLiftWord n q k v) z = _
    rw [hlift]

/-- Working cuts of the old request, lifted with their truncations, are working cuts of the working request. -/
def passiveCuts {P : RealPacketField Tag F n b} {R : PacketRequest m (n + q) k (Fin.append b r)}
    {W : PacketRequest m n k b} {O : OrdinaryRoom (n + q) (Fin.append b r)} (cuts : WorkingCuts P.core W) :
    WorkingCuts (passiveCore P q r) (roomRequest r R W O) where
  truncation t ht := passiveTruncation r (cuts.truncation t ht)
  truncation_terms t ht := cuts.truncation_terms t ht
  child_use t ht a ha := cuts.child_use t ht a ha
  backgroundTruncation l sign j t ht matchAt := passiveTruncation r (cuts.backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms l sign j t ht matchAt := cuts.backgroundTruncation_terms l sign j t ht matchAt
  background_child_use l sign j t ht matchAt a ha := cuts.background_child_use l sign j t ht matchAt a ha

/-- The old request of the growth of a request below a member of a working request: its push, with the controls and
the room of the old member. -/
def growthRequest (Q : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { passivePushRequest r Q with
    minimumSideWeight := W.minimumSideWeight
    minimumSideWeight_positive := W.minimumSideWeight_positive
    maximumJoinEpsilon := W.maximumJoinEpsilon
    maximumJoinEpsilon_positive := W.maximumJoinEpsilon_positive
    jetOrder := W.jetOrder
    taylorOrder := W.taylorOrder
    backstep := W.backstep
    backstep_positive := W.backstep_positive
    ordinary := W.ordinary
    ordinaryDomainRequirements := [] }

theorem growthRequest_refines {Q R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {O : OrdinaryRoom (n + q) (Fin.append b r)} (hW : WordsOver R W)
    (h : Q.Refines (roomRequest r R W O)) : (growthRequest Q W).Refines W := by
  obtain ⟨hlabels, hjoins, hwords, huses, -, -, htrans, hnorm, -, -, -, -, -, -⟩ := h
  refine ⟨hlabels, hjoins, ?_, huses, le_rfl, fun _ => le_rfl, htrans, hnorm, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, fun U hU => absurd hU (List.not_mem_nil)⟩
  intro v hv
  have hlift : passiveLiftWord n q k v ∈ Q.derivatives := ((passiveWordFacts n q k).2.1 Q.derivatives v).mp hv
  have hold := oldWord_mem hW (hwords hlift)
  simpa [passiveOldWord, (passiveJetFacts n q k).1 v] using hold

theorem growthRequest_shape (Q : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (growthRequest Q W).SameGrowthShape (passivePushRequest r Q) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sameGrowthShape_push {Q Q' : PacketRequest m (n + q) k (Fin.append b r)} (h : Q.SameGrowthShape Q') :
    (passivePushRequest r Q).SameGrowthShape (passivePushRequest r Q') :=
  ⟨h.1, h.2.1, h.2.2.1, congrArg passivePushWords h.2.2.2⟩

/-! ### Families of a working request -/

section Family

variable {P : RealPacketField Tag F n b} {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)} {ι : Type}

/-- Label growth of the old request of the growth lifts to the request. -/
theorem passiveLabelGrowth (hO : RoomOver O W) (hW : WordsOver R W)
    (A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι)
    (E : ∀ i, PacketEvaluation P.core ((cutPushFamily hO A).test i)) {Q : PacketRequest m (n + q) k (Fin.append b r)}
    {K : ℝ} (h : PacketLabelGrowth (cutPushFamily hO A) E (growthRequest Q W) K) :
    PacketLabelGrowth A (fun i => liftEvaluation hO (E i)) Q K := by
  obtain ⟨H, hH, Pg⟩ := h
  have h' : PacketLabelGrowth (cutPushFamily hO A) E (passivePushRequest r Q) K :=
    ⟨H, hH,
      { raw_growth := Pg.raw_growth
        side_growth := Pg.side_growth
        background_raw_growth := Pg.background_raw_growth
        background_raw_side := Pg.background_raw_side }⟩
  obtain ⟨H', hH', Pl⟩ := passiveLiftLabelGrowth (libraryLift hO hW A) E Q h'
  exact ⟨H', hH',
    { raw_growth := Pl.raw_growth
      side_growth := Pl.side_growth
      background_raw_growth := Pl.background_raw_growth
      background_raw_side := Pl.background_raw_side }⟩

/-- Taylor controls of the family give those of its projection, coordinate by coordinate. -/
def taylorControl_cutPush (hO : RoomOver O W) {A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι}
    {M : ℕ} (T : OrdinaryTaylorControl A M) : OrdinaryTaylorControl (cutPushFamily hO A) M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i j a ha u hu hf := T.real_jet_bound i (Fin.castAdd q j) a ha u hu hf
  positive_jet_small L i j a ha hM u hu hf hL := T.positive_jet_small L i (Fin.castAdd q j) a ha hM u hu hf hL
  comparison i sign band j u v huv hf := T.comparison i sign band (Fin.castAdd q j) u v huv hf

/-- A family which the passive served chart carries projects to a family which the old chart carries. -/
theorem carries_cutPush {V : ServedChart P.core} (hO : RoomOver O W)
    {A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι}
    (h : (passiveServedChart (q := q) (r := r) V).carrier.Carries A) : V.carrier.Carries (cutPushFamily hO A) := by
  have h' := (passiveServedChart (q := q) (r := r) V).carrier_carries.mp h
  refine V.carrier_carries.mpr ⟨fun i => h'.tuned i, fun i => h'.side_power i, fun i t ht => ?_,
    h'.taylor.map (taylorControl_cutPush hO)⟩
  obtain ⟨h1, h2⟩ := h'.references i t ht
  have hs := source_cutPush hO (T := A.test i) t
  refine ⟨?_, ?_⟩
  · change packetRealSourcePath (cutPushTest hO (A.test i)) t ∈ V.chart.realDomain
    rw [← hs]
    exact h1
  · change (A.test i).path.referenceBackground t = V.chart.realBackgroundFunction (packetRealSourcePath (cutPushTest hO (A.test i)) t)
    rw [← hs]
    exact h2

end Family

/-! ### Losses of the lifted bounds -/

section Losses

variable {P : RealPacketField Tag F n b} {W : PacketRequest m n k b} {ι : Type} {B : ControlledPacketTests F b W ι}
  {R : PacketRequest m (n + q) k (Fin.append b r)}

theorem lossLift_term_eq (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) :
    s.term = passiveLiftSource (L.lift s.member) (E s.member) (passiveDefectWeight n q k s.word s.direction)
      ((passiveSourceFacts P q r).weight_le s.word s.direction) (passiveOldIndex L E U s).term := by
  rfl

theorem lossLift_term_value (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) (z : ℂ) :
    s.term.value z = passiveDefectWeight n q k s.word s.direction * (passiveOldIndex L E U s).term.value z := by
  simp [lossLift_term_eq L E U s, passiveLiftSource]

theorem lossLift_term_cost (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) (z : ℂ) :
    s.term.cost z = (passiveOldIndex L E U s).term.cost z := by
  simp [lossLift_term_eq L E U s, passiveLiftSource]

theorem lossLift_term_precision (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) :
    s.term.precision = (passiveOldIndex L E U s).term.precision := by
  simp [lossLift_term_eq L E U s, passiveLiftSource]

theorem lossLift_term_costLower (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) :
    s.term.costLower = (passiveOldIndex L E U s).term.costLower := by
  simp [lossLift_term_eq L E U s, passiveLiftSource]

theorem lossLift_term_mechanism (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) :
    s.term.mechanism = passiveMechanism r (passiveOldIndex L E U s).term.mechanism := by
  simp [lossLift_term_eq L E U s, passiveLiftSource]
  rfl

theorem lossLift_joinIndex_eq (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) :
    s.term.mechanism.joinIndex = (passiveOldIndex L E U s).term.mechanism.joinIndex := by
  rw [lossLift_term_mechanism L E U s]
  exact (passiveSourceFacts P q r).joinIndex _

theorem lossLift_cutoff_old (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U))
    {c : P.core.Cutoff} {node : Fin m} {hr : node < s.band}
    {hd : node ∉ Set.range F.freeNode} {hl : ∀ l, l < s.band → F.coefficient node l = 0}
    {cos : Option (Fin m)} {hc : ∀ l, cos = some l → s.band ≤ l}
    (h : s.term.mechanism = SourceMechanism.cutoff (C := passiveCore P q r) c node hr hd hl cos hc) :
    (passiveOldIndex L E U s).term.mechanism = SourceMechanism.cutoff c node hr hd hl cos hc := by
  apply (passiveSourceFacts P q r).cutoff (passiveOldIndex L E U s).term.mechanism c node hr hd hl cos hc
  rw [← lossLift_term_mechanism L E U s]
  exact h

theorem lossLift_mem_old_active (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) (s : PacketSourceIndex (passiveLiftUniformBounds L E U)) {z : ℂ}
    (hz : z ∈ s.active) : z ∈ (passiveOldIndex L E U s).active := by
  simp only [PacketSourceIndex.active] at hz ⊢
  rcases hz with ⟨hdom, hvalue⟩
  refine ⟨passive_sourceRegion_subset (L.lift s.member) s.atom hdom, ?_⟩
  rw [lossLift_term_value L E U s z] at hvalue
  exact (mul_ne_zero_iff.mp hvalue).2

theorem lossLift_word_old (P : RealPacketField Tag F n b) (L : PassiveFamilyLift r B R)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives) {v : List (ComplexDerivativeSlot (n + k))}
    (hv : passiveUnliftWord n q k word = some v) : v ∈ W.derivatives := by
  simpa [passiveOldWord, hv] using (passiveSourceFacts P q r).words L word hw

theorem lossLift_word_nil (P : RealPacketField Tag F n b) (L : PassiveFamilyLift r B R)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives) (hu : passiveUnliftWord n q k word = none) :
    ([] : List (ComplexDerivativeSlot (n + k))) ∈ W.derivatives := by
  simpa [passiveOldWord, hu] using (passiveSourceFacts P q r).words L word hw

theorem lossLift_liftedJet_le (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (word : List (ComplexDerivativeSlot ((n + q) + k))) (z : ℂ) {rhs : ℝ}
    (hSome : ∀ v, passiveUnliftWord n q k word = some v → logPlusNorm (J v z) ≤ rhs)
    (hNone : passiveUnliftWord n q k word = none → 0 ≤ rhs) :
    logPlusNorm (passiveLiftedJet n q k J word z) ≤ rhs := by
  cases hu : passiveUnliftWord n q k word with
  | some v => simpa [passiveLiftedJet, hu] using hSome v hu
  | none =>
      have h0 : passiveLiftedJet n q k J word z = 0 := by simp [passiveLiftedJet, hu]
      rw [h0, show logPlusNorm (0 : ℂ) = 0 by simp [logPlusNorm]]
      exact hNone hu

theorem lossLift_cutoffRhs_nonneg {epsilon cost K : ℝ} (hcost : 1 ≤ epsilon * cost) (hK : 0 ≤ K) :
    0 ≤ epsilon * cost + K :=
  add_nonneg (le_trans zero_le_one hcost) hK

/-- Numerical loss bounds of the old bounds at one loss level lift to the library lift, with the same constant and
threshold (the inner step of `passiveLossFacts`). -/
theorem liftNumericalLossBounds (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E) {epsilon K : ℝ} {H : RateThreshold m} (hKnn : 0 ≤ K)
    (hNum : NumericalSourceLossBounds B E DB.toUniformPacketBounds DB.fixedSourceLossData epsilon K H) :
    NumericalSourceLossBounds L.family (L.evaluation E) (passiveLiftUniformBounds L E DB.toUniformPacketBounds)
      (passiveLiftFixedSourceLossData L E DB (passiveLossFacts L E DB).join_precision_room) epsilon K H := by
  have hLarge (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds))
      (z : ℂ) (hz : z ∈ s.active) (hready : H.Ready (L.family.test s.member).path z.re) :
      1 ≤ epsilon * s.term.cost z := by
    simpa [lossLift_term_cost L E DB.toUniformPacketBounds s z] using
      hNum.cost_large (passiveOldIndex L E DB.toUniformPacketBounds s) z
        (lossLift_mem_old_active L E DB.toUniformPacketBounds s hz) hready
  exact {
    cost_large := hLarge
    cutoff_raw_loss := fun s hnone sign α word hw z hz hready hdemand hdom => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hnone' : sOld.term.mechanism.joinIndex = none := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hnone
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hjet : ((L.evaluation E s.member).raw sign α).jet word z =
          passiveLiftedJet n q k ((E s.member).raw sign α).jet word z := rfl
      rw [hjet]
      refine lossLift_liftedJet_le _ word z ?_ ?_
      · intro v hv
        rw [lossLift_term_cost L E DB.toUniformPacketBounds s z]
        exact hNum.cutoff_raw_loss sOld hnone' sign α v (lossLift_word_old P L hw hv) z hact hready hdemand hdom
      · intro _
        exact lossLift_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
    cutoff_background_raw_loss := fun s hnone sign j α l hlabel word hw z hz hready hdemand hdom => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hnone' : sOld.term.mechanism.joinIndex = none := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hnone
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hjet : ((L.evaluation E s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
          passiveLiftedJet n q k ((E s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := rfl
      rw [hjet]
      refine lossLift_liftedJet_le _ word z ?_ ?_
      · intro v hv
        rw [lossLift_term_cost L E DB.toUniformPacketBounds s z]
        exact hNum.cutoff_background_raw_loss sOld hnone' sign j α l hlabel v (lossLift_word_old P L hw hv) z hact
          hready hdemand hdom
      · intro _
        exact lossLift_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
    cutoff_background_loss := fun s hnone l word hw z hz hready => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hnone' : sOld.term.mechanism.joinIndex = none := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hnone
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hjet : ((L.evaluation E s.member).background s.sign s.band l).jet word z =
          passiveLiftedJet n q k ((E s.member).background s.sign s.band l).jet word z := rfl
      rw [hjet]
      refine lossLift_liftedJet_le _ word z ?_ ?_
      · intro v hv
        rw [lossLift_term_cost L E DB.toUniformPacketBounds s z]
        exact hNum.cutoff_background_loss sOld hnone' l v (lossLift_word_old P L hw hv) z hact hready
      · intro _
        exact lossLift_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
    cutoff_rule_loss := fun s c node hr hd hl cos hc hmech word hw z hz hready => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hmech' := lossLift_cutoff_old L E DB.toUniformPacketBounds s hmech
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hjet : ((L.evaluation E s.member).cutoff c).jet word z =
          passiveLiftedJet n q k ((E s.member).cutoff c).jet word z := rfl
      rw [hjet]
      refine lossLift_liftedJet_le _ word z ?_ ?_
      · intro v hv
        rw [lossLift_term_cost L E DB.toUniformPacketBounds s z]
        exact hNum.cutoff_rule_loss sOld c node hr hd hl cos hc hmech' v (lossLift_word_old P L hw hv) z hact hready
      · intro _
        exact lossLift_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
    cutoff_normalization_loss := fun s hnone r hr hband word hw z hz hready => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hnone' : sOld.term.mechanism.joinIndex = none := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hnone
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hjet : ((passiveLiftFixedSourceLossData L E DB (passiveLossFacts L E DB).join_precision_room).normalization
          s.member s.sign r hr).jet word z = passiveLiftedJet n q k ((DB.normalization s.member s.sign r hr).jet) word z :=
        rfl
      rw [hjet]
      refine lossLift_liftedJet_le _ word z ?_ ?_
      · intro v hv
        rw [lossLift_term_cost L E DB.toUniformPacketBounds s z]
        exact hNum.cutoff_normalization_loss sOld hnone' r hr hband v (lossLift_word_old P L hw hv) z hact hready
      · intro _
        exact lossLift_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
    cutoff_scale_loss := fun s hnone sign j l hjl z hz hready hroom => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hnone' : sOld.term.mechanism.joinIndex = none := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hnone
      rw [lossLift_term_cost L E DB.toUniformPacketBounds s z]
      exact hNum.cutoff_scale_loss sOld hnone' sign j l hjl z (lossLift_mem_old_active L E DB.toUniformPacketBounds s hz)
        hready hroom
    join_normalization_loss := fun s j hsome r hr hband word hw z hz hready hcollar => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hsome' : sOld.term.mechanism.joinIndex = some j := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hsome
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hjet : ((passiveLiftFixedSourceLossData L E DB (passiveLossFacts L E DB).join_precision_room).normalization
          s.member s.sign r hr).jet word z = passiveLiftedJet n q k ((DB.normalization s.member s.sign r hr).jet) word z :=
        rfl
      rw [hjet]
      refine lossLift_liftedJet_le _ word z ?_ ?_
      · intro v hv
        exact hNum.join_normalization_loss sOld j hsome' r hr hband v (lossLift_word_old P L hw hv) z hact hready hcollar
      · intro hu
        have hold := hNum.join_normalization_loss sOld j hsome' r hr hband [] (lossLift_word_nil P L hw hu) z hact
          hready hcollar
        exact le_trans (logPlusNorm_nonneg _) hold
    later_join_normalization_loss := fun s j hsome r hr hlt word hw z hz hready hdom => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hsome' : sOld.term.mechanism.joinIndex = some j := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hsome
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hjet : ((passiveLiftFixedSourceLossData L E DB (passiveLossFacts L E DB).join_precision_room).normalization
          s.member s.sign r hr).jet word z = passiveLiftedJet n q k ((DB.normalization s.member s.sign r hr).jet) word z :=
        rfl
      rw [hjet]
      refine lossLift_liftedJet_le _ word z ?_ ?_
      · intro v hv
        exact hNum.later_join_normalization_loss sOld j hsome' r hr hlt v (lossLift_word_old P L hw hv) z hact hready hdom
      · intro hu
        have hold := hNum.later_join_normalization_loss sOld j hsome' r hr hlt [] (lossLift_word_nil P L hw hu) z hact
          hready hdom
        exact le_trans (logPlusNorm_nonneg _) hold
    join_factor_loss := fun s j hsome z hz hready => by
      let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
      have hsome' : sOld.term.mechanism.joinIndex = some j := by
        simpa [lossLift_joinIndex_eq L E DB.toUniformPacketBounds s] using hsome
      have hact := lossLift_mem_old_active L E DB.toUniformPacketBounds s hz
      have hJF := hNum.join_factor_loss sOld j hsome' z hact hready
      have pay {sign : Bool} {l : Fin m} (hjl : j < l)
          (hzroom : z ∈ ((L.family.test s.member).geometry.room sign l).domain) :
          0 ≤ epsilon * (L.family.test s.member).path.joinCost j z.re + K := by
        have hscale := hJF.2.2.2 sign l l hjl le_rfl hzroom
        exact le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)) hscale
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign l α hjl hα word hw hzroom hdom
        have hjet : ((L.evaluation E s.member).raw sign ⟨l.castSucc, α⟩).jet word z =
            passiveLiftedJet n q k ((E s.member).raw sign ⟨l.castSucc, α⟩).jet word z := rfl
        rw [hjet]
        refine lossLift_liftedJet_le _ word z ?_ ?_
        · intro v hv
          exact hJF.1 sign l α hjl hα v (lossLift_word_old P L hw hv) hzroom hdom
        · intro _
          exact pay hjl hzroom
      · intro sign l α l' hjl hlabel word hw hzroom hdemand hdom
        have hjet : ((L.evaluation E s.member).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet word z =
            passiveLiftedJet n q k ((E s.member).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet word z := rfl
        rw [hjet]
        refine lossLift_liftedJet_le _ word z ?_ ?_
        · intro v hv
          exact hJF.2.1 sign l α l' hjl hlabel v (lossLift_word_old P L hw hv) hzroom hdemand hdom
        · intro _
          exact pay hjl hzroom
      · intro sign l l' hjl word hw hzroom
        have hjet : ((L.evaluation E s.member).background sign l l').jet word z =
            passiveLiftedJet n q k ((E s.member).background sign l l').jet word z := rfl
        rw [hjet]
        refine lossLift_liftedJet_le _ word z ?_ ?_
        · intro v hv
          exact hJF.2.2.1 sign l l' hjl v (lossLift_word_old P L hw hv) hzroom
        · intro _
          exact pay hjl hzroom
      · intro sign l l' hjl hll hzroom
        exact hJF.2.2.2 sign l l' hjl hll hzroom
  }

end Losses

/-! ### Losses on a family of a working request -/

section FamilyLosses

variable {P : RealPacketField Tag F n b} {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)} {ι : Type}

/-- The own losses of the projected family lift. -/
theorem passiveOwnLosses (hO : RoomOver O W) (hW : WordsOver R W)
    (A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι)
    (E : ∀ i, PacketEvaluation P.core ((cutPushFamily hO A).test i))
    (DB : DifferentiatedPacketBounds (cutPushFamily hO A) E) (h : NumericalSourceLossesOn E DB) :
    NumericalSourceLossesOn (fun i => liftEvaluation hO (E i)) (liftDifferentiatedBounds hO hW A E DB) := by
  intro ε hε
  obtain ⟨K, H, hK, hfar, hNum⟩ := h ε hε
  exact ⟨K, H, hK, hfar, liftLossBounds hO hW A E DB (liftNumericalLossBounds (libraryLift hO hW A) E DB hK hNum)⟩

/-- Loss factors of the projected bounds lift. -/
theorem passiveLossFactors (hO : RoomOver O W) (hW : WordsOver R W)
    (A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι)
    (E : ∀ i, PacketEvaluation P.core ((cutPushFamily hO A).test i))
    (DB : DifferentiatedPacketBounds (cutPushFamily hO A) E) {ε c : ℝ} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    {cost : ℝ} (h : NumericalLossFactorsAt DB.toUniformPacketBounds DB.fixedSourceLossData ε c i sign j z cost) :
    NumericalLossFactorsAt (liftDifferentiatedBounds hO hW A E DB).toUniformPacketBounds
      (liftDifferentiatedBounds hO hW A E DB).fixedSourceLossData ε c i sign j z cost :=
  ⟨fun sign' α hdem word hw hdom =>
      lifted_logPlusNorm_le hW hw ((E i).raw sign' α).jet z fun v hv => h.1 sign' α hdem v hv hdom,
    fun sign' j' α l hl word hw hdem hdom =>
      lifted_logPlusNorm_le hW hw ((E i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet z fun v hv =>
        h.2.1 sign' j' α l hl v hv hdem hdom,
    fun l word hw => lifted_logPlusNorm_le hW hw ((E i).background sign j l).jet z fun v hv => h.2.2.1 l v hv,
    fun r' hr hband word hw =>
      lifted_logPlusNorm_le hW hw (DB.normalization i sign r' hr).jet z fun v hv => h.2.2.2 r' hr hband v hv⟩

/-- Join loss factors of the projected bounds lift. -/
theorem passiveJoinLossFactors (hO : RoomOver O W) (hW : WordsOver R W)
    (A : ControlledPacketTests F (Fin.append b r) (roomRequest r R W O) ι)
    (E : ∀ i, PacketEvaluation P.core ((cutPushFamily hO A).test i))
    (DB : DifferentiatedPacketBounds (cutPushFamily hO A) E) {ε c w : ℝ} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : NumericalJoinLossFactorsAt DB.toUniformPacketBounds DB.fixedSourceLossData ε c w i sign j z) :
    NumericalJoinLossFactorsAt (liftDifferentiatedBounds hO hW A E DB).toUniformPacketBounds
      (liftDifferentiatedBounds hO hW A E DB).fixedSourceLossData ε c w i sign j z :=
  ⟨fun r' hr hband word hw hz =>
      lifted_logPlusNorm_le hW hw (DB.normalization i sign r' hr).jet z fun v hv => h.1 r' hr hband v hv hz,
    fun r' hr hband word hw hz =>
      lifted_logPlusNorm_le hW hw (DB.normalization i sign r' hr).jet z fun v hv => h.2.1 r' hr hband v hv hz,
    ⟨fun sign' l α hjl hdem word hw hz hdom =>
        lifted_logPlusNorm_le hW hw ((E i).raw sign' ⟨l.castSucc, α⟩).jet z fun v hv =>
          h.2.2.1 sign' l α hjl hdem v hv hz hdom,
      fun sign' l α l' hjl hlabel word hw hz hdem hdom =>
        lifted_logPlusNorm_le hW hw ((E i).backgroundRaw l' sign' ⟨l.castSucc, α⟩).jet z fun v hv =>
          h.2.2.2.1 sign' l α l' hjl hlabel v hv hz hdem hdom,
      fun sign' l l' hjl word hw hz =>
        lifted_logPlusNorm_le hW hw ((E i).background sign' l l').jet z fun v hv => h.2.2.2.2.1 sign' l l' hjl v hv hz,
      h.2.2.2.2.2⟩⟩

end FamilyLosses

#print axioms oldWord_mem
#print axioms lifted_logPlusNorm_le
#print axioms passiveSafeColumn
#print axioms passiveColumnGrowth
#print axioms lifted_jet_eq
#print axioms passiveCuts
#print axioms growthRequest_refines
#print axioms passiveLabelGrowth
#print axioms carries_cutPush
#print axioms liftNumericalLossBounds
#print axioms passiveOwnLosses
#print axioms passiveLossFactors
#print axioms passiveJoinLossFactors

end Hilbert16.CleanRoom.PassiveLaw
