import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveLeadSequences
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # The inside estimates from sequences of points

The bounds, the limits and the free decay of the zero-prefix raws inside the contours of one response are uniform over
its members once they hold eventually along every sequence of members, bands and points inside the contours whose
paths are ready at the levels `q` and whose leads from the cuts of the members are at least a fixed `L`. The level
thresholds are common to the family, so a violating point at every level with lead at least `L` gives such a sequence;
the estimates then hold at the lead `L`. Source: `03-separation.tex:1335–1427`; `04-calculus.tex:540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Readiness at a level gives readiness at every lower level. -/
theorem rateGapLevelThreshold_ready_mono {P : FreePath F} {u q q' : ℝ} (h : q ≤ q')
    (ready : (rateGapLevelThreshold m q').Ready P u) : (rateGapLevelThreshold m q).Ready P u := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact h.trans (ready _ (List.mem_map.mpr ⟨d, hd, rfl⟩))

/-- Readiness of two joined thresholds is readiness of both. -/
theorem ready_append {P : FreePath F} {u : ℝ} (H H' : RateThreshold m) :
    (⟨H.comparisons ++ H'.comparisons⟩ : RateThreshold m).Ready P u ↔ H.Ready P u ∧ H'.Ready P u := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h, h'⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact h e he
    · exact h' e he

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- A point inside the contours of a band, forward from the backstep, on or above the real ray. -/
def InsidePoint (O : FlagPacketResponse A seed) (far : RateThreshold m)
    (x : ι × Bool × Fin m) (z : ℂ) : Prop :=
  z ∈ usablePacketBand (O.family.test x.1) x.2.1 x.2.2 ∧
    z ∉ ((O.family.test x.1).geometry.room x.2.1 x.2.2).fringe ∧ ForwardTarget A far x.1 z ∧
    0 ≤ signedHeight x.2.1 z

/-- The limits inside the contours along sequences of points ready at the levels `q` with leads at least `L`. -/
def InsideLimitSequences (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (L : ℝ) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word → ∀ η : ℝ, 0 < η →
      ∀ (x : ℕ → ι × Bool × Fin m) (z : ℕ → ℂ), (∀ q, InsidePoint O far (x q) (z q)) →
        (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x q).1).path (z q).re) →
        (∀ q : ℕ, L ≤ familyLead A (x q).1 (z q)) →
        ∀ᶠ q in atTop, ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q) -
          complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test (x q).1).input (z q))‖ ≤ η

/-- The limits inside the contours from the limits along sequences. Source: `03-separation.tex:1409–1427`. -/
theorem zeroPrefixJetLimitsInside_of_sequencesUsing {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L : ℝ} (fixed : Bool) (sequences : InsideLimitSequences asked O L) : ZeroPrefixJetLimitsInside asked O (if fixed then some L else none) := by
  obtain ⟨far, cfar, along⟩ := sequences
  refine ⟨far, cfar, fun word hword ordinary η hη => ?_⟩
  obtain ⟨_, q₀, uniform⟩ := uniform_of_fixed_lead_sequences (fun x : ι × Bool × Fin m => (A.test x.1).path)
    (fun x z => familyLead A x.1 z) (InsidePoint O far)
    (fun _ x z => ‖((O.evaluation x.1).raw x.2.1 ⟨x.2.2.castSucc, 0⟩).jet word z -
      complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
        ((O.family.test x.1).input z)‖ ≤ η)
    (fun _ _ _ _ _ h => h) L
    (fun x z inside ready lead => ⟨0, along word hword ordinary η hη x z inside ready lead⟩)
  refine ⟨rateGapLevelThreshold m q₀, AngularAccuracyLead.choose fixed L, rateGapLevelThreshold_commonFar A q₀, ?_⟩
  intro i sign j z usable outside height target lead ready
  exact uniform (i, sign, j) z ⟨usable, outside, target, height⟩ ready (by simpa only [AngularAccuracyLead.value_choose] using lead)

theorem zeroPrefixJetLimitsInside_of_sequences {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L : ℝ} (sequences : InsideLimitSequences asked O L) : ZeroPrefixJetLimitsInside asked O :=
  zeroPrefixJetLimitsInside_of_sequencesUsing false sequences

/-- The bounds inside the contours along sequences of points ready at the levels `q` with leads at least `L`. -/
def InsideBoundSequences (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (L : ℝ) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
      ∀ (x : ℕ → ι × Bool × Fin m) (z : ℕ → ℂ), (∀ q, InsidePoint O far (x q) (z q)) →
        (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x q).1).path (z q).re) →
        (∀ q : ℕ, L ≤ familyLead A (x q).1 (z q)) →
        ∃ M : ℝ, ∀ᶠ q in atTop, ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ ≤ M

/-- The bounds inside the contours from the bounds along sequences: one constant and one level for each of the finitely
many words. Source: `03-separation.tex:1335–1354`. -/
theorem zeroPrefixJetBoundsInside_of_sequences {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L : ℝ} (sequences : InsideBoundSequences asked O L) : ZeroPrefixJetBoundsInside asked O L := by
  classical
  obtain ⟨far, cfar, along⟩ := sequences
  have perWord : ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
      ∃ (M : ℝ) (q₀ : ℕ), ∀ x z, InsidePoint O far x z → (rateGapLevelThreshold m q₀).Ready (A.test x.1).path z.re →
        L ≤ familyLead A x.1 z → ‖((O.evaluation x.1).raw x.2.1 ⟨x.2.2.castSucc, 0⟩).jet word z‖ ≤ M := by
    intro word hword ordinary
    exact uniform_of_fixed_lead_sequences (fun x : ι × Bool × Fin m => (A.test x.1).path)
      (fun x z => familyLead A x.1 z) (InsidePoint O far)
      (fun M x z => ‖((O.evaluation x.1).raw x.2.1 ⟨x.2.2.castSucc, 0⟩).jet word z‖ ≤ M)
      (fun _ _ _ _ hle h => h.trans hle) L
      (fun x z inside ready lead => along word hword ordinary x z inside ready lead)
  choose! M q₀ bound using perWord
  let words := asked.derivatives.filter OrdinaryDerivativeWord
  let Mtot : ℝ := 1 + ∑ w ∈ words, |M w|
  let qtot : ℕ := ∑ w ∈ words, q₀ w
  have hM : 0 < Mtot := by positivity
  refine ⟨Mtot, ⟨far.comparisons ++ (rateGapLevelThreshold m qtot).comparisons⟩, hM,
    cfar.append (rateGapLevelThreshold_commonFar A qtot), ?_⟩
  intro word hword ordinary i sign j z usable outside height target lead
  have hmem : word ∈ words := Finset.mem_filter.mpr ⟨hword, ordinary⟩
  have ready := (ready_append far (rateGapLevelThreshold m qtot)).mp target.2.2
  have target' : ForwardTarget A far i z := ⟨target.1, target.2.1, ready.1⟩
  have hq : (q₀ word : ℝ) ≤ qtot := by
    exact_mod_cast Finset.single_le_sum (f := q₀) (fun _ _ => Nat.zero_le _) hmem
  have hle : M word ≤ Mtot := by
    have h1 : |M word| ≤ ∑ w ∈ words, |M w| :=
      Finset.single_le_sum (f := fun w => |M w|) (fun _ _ => abs_nonneg _) hmem
    have h2 := le_abs_self (M word)
    dsimp only [Mtot]
    linarith
  exact (bound word hword ordinary (i, sign, j) z ⟨usable, outside, target', height⟩
    (rateGapLevelThreshold_ready_mono hq ready.2) lead).trans hle

/-- The free decay inside the contours along sequences of points ready at the levels `q` with leads at least
`L`. -/
def InsideFreeSequences (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (L : ℝ) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ word ∈ asked.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
      ∀ weight η : ℝ, 0 < η →
      ∀ (x : ℕ → ι × Bool × Fin m) (z : ℕ → ℂ), (∀ q, (x q).2.2 ≤ F.freeNode l ∧ InsidePoint O far (x q) (z q)) →
        (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x q).1).path (z q).re) →
        (∀ q : ℕ, L ≤ familyLead A (x q).1 (z q)) →
        ∀ᶠ q in atTop, Real.exp (weight * (O.family.test (x q).1).path.referenceLog (F.freeNode l) (z q).re) *
          ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ ≤ η

/-- The free decay inside the contours from the decay along sequences. Source: `04-calculus.tex:577–605`. -/
theorem zeroPrefixFreeDecayInside_of_sequencesUsing {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L : ℝ} (fixed : Bool) (sequences : InsideFreeSequences asked O L) : ZeroPrefixFreeDecayInside asked O (if fixed then some L else none) := by
  obtain ⟨far, cfar, along⟩ := sequences
  refine ⟨far, cfar, fun word hword l earliest weight η hη => ?_⟩
  obtain ⟨_, q₀, uniform⟩ := uniform_of_fixed_lead_sequences (fun x : ι × Bool × Fin m => (A.test x.1).path)
    (fun x z => familyLead A x.1 z) (fun x z => x.2.2 ≤ F.freeNode l ∧ InsidePoint O far x z)
    (fun _ x z => Real.exp (weight * (O.family.test x.1).path.referenceLog (F.freeNode l) z.re) *
      ‖((O.evaluation x.1).raw x.2.1 ⟨x.2.2.castSucc, 0⟩).jet word z‖ ≤ η)
    (fun _ _ _ _ _ h => h) L
    (fun x z inside ready lead => ⟨0, along word hword l earliest weight η hη x z inside ready lead⟩)
  refine ⟨rateGapLevelThreshold m q₀, AngularAccuracyLead.choose fixed L, rateGapLevelThreshold_commonFar A q₀, ?_⟩
  intro i sign j hj z usable outside height target lead ready
  exact uniform (i, sign, j) z ⟨hj, usable, outside, target, height⟩ ready (by simpa only [AngularAccuracyLead.value_choose] using lead)

theorem zeroPrefixFreeDecayInside_of_sequences {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L : ℝ} (sequences : InsideFreeSequences asked O L) : ZeroPrefixFreeDecayInside asked O :=
  zeroPrefixFreeDecayInside_of_sequencesUsing false sequences

#print axioms rateGapLevelThreshold_ready_mono
#print axioms ready_append
#print axioms zeroPrefixJetLimitsInside_of_sequences
#print axioms zeroPrefixJetBoundsInside_of_sequences
#print axioms zeroPrefixFreeDecayInside_of_sequences

/-- Finitely many classes: a monotone property which holds eventually along each class of a sequence with one constant
per class holds eventually along the whole sequence with one constant. -/
theorem eventually_of_finite_classes {κ : Type} [Finite κ] (cls : ℕ → κ) (P : ℝ → ℕ → Prop)
    (mono : ∀ K K' q, K ≤ K' → P K q → P K' q)
    (each : ∀ c : κ, ∃ K : ℝ, ∀ᶠ q in atTop, cls q = c → P K q) :
    ∃ K : ℝ, ∀ᶠ q in atTop, P K q := by
  classical
  cases nonempty_fintype κ
  choose K hK using each
  refine ⟨∑ c, |K c|, ?_⟩
  have hall : ∀ᶠ q in atTop, ∀ c : κ, cls q = c → P (K c) q := by
    rw [Filter.eventually_all]
    exact hK
  filter_upwards [hall] with q hq
  apply mono (K (cls q)) _ q _ (hq (cls q) rfl)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |K c|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (cls q)))

#print axioms eventually_of_finite_classes

/-- A property holds eventually along a sequence when every subsequence has a further subsequence along which it holds
eventually. -/
theorem eventually_of_further_subsequence (P : ℕ → Prop)
    (sub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ q in atTop, P (φ (ψ q))) :
    ∀ᶠ q in atTop, P q := by
  by_contra h
  rw [Filter.not_eventually] at h
  obtain ⟨φ, hφ, bad⟩ := Filter.extraction_of_frequently_atTop h
  obtain ⟨ψ, _, good⟩ := sub φ hφ
  obtain ⟨q, hq⟩ := good.exists
  exact bad (ψ q) hq

#print axioms eventually_of_further_subsequence

end Hilbert16.CleanRoom
