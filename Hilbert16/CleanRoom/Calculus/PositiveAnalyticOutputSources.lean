import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCoefBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawDecomposition
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # The sources of the output

The requested raws of the output take their source decompositions from the members' sources, its
other requested atoms take the frame's, weakened. One count, one precision and one prefactor bound
serve all of them: the counts are bounded over the finitely many requested labels and words, the
precisions by the part `λ` of the members' and by the frame's, and the prefactors by the members'
and the frame's constants times one factor. Every output source records the member source or the
frame source it comes from.
Source: `03-separation.tex:174–205`, `04-calculus.tex:101–127,245–285,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Bounds over the requested labels -/

/-- The number of terms of the defect identity of one label at one word. -/
def pairCount (A₀ : PacketTuple C s) (sign : Bool) (d : Fin (m + 1)) (α : Space d.val)
    (w : List (ComplexDerivativeSlot (n + k))) : ℕ :=
  Fintype.card (CompletedPrefixTaylorIndex A₀ sign d α × Fin s × Fin (wordSplits w).length) +
    Fintype.card (Σ p : CompletedPrefixTaylorIndex A₀ sign d α,
      Fin p.1.val.length × Fin (wordSplits w).length)

/-- A bound of the numbers of terms of the defect identities of the requested raws at the requested
words. -/
def rawCountBound (A₀ : PacketTuple C s) (R : PacketRequest m n k b) : ℕ :=
  ∑ x ∈ requestedPairs R, ∑ w ∈ R.derivatives, pairCount A₀ x.1 x.2.1 x.2.2 w

theorem mem_requestedPairs_of_label {R : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (h : R.RequestedMainLabel sign α) : (sign, α) ∈ requestedPairs R := by
  classical
  unfold requestedPairs
  rcases h with h | ⟨v, hv, -, hs, hl, -⟩
  · exact Finset.mem_union_left _ h
  · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, ?_⟩))
    rw [hs, hl]

theorem pairCount_le_sum {R : PacketRequest m n k b} {sign : Bool} {d : Fin (m + 1)}
    {α : Space d.val} {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ R.derivatives) :
    pairCount A sign d α w ≤ ∑ w ∈ R.derivatives, pairCount A sign d α w :=
  Finset.single_le_sum (f := pairCount A sign d α) (fun _ _ => Nat.zero_le _) hw

theorem pairCount_sum_le {R : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ requestedPairs R) :
    ∑ w ∈ R.derivatives, pairCount A x.1 x.2.1 x.2.2 w ≤ rawCountBound A R :=
  Finset.single_le_sum
    (f := fun x : Bool × PacketLabel m => ∑ w ∈ R.derivatives, pairCount A x.1 x.2.1 x.2.2 w)
    (fun _ _ => Nat.zero_le _) hx

theorem pairCount_label_le {R : PacketRequest m n k b} {sign : Bool} {j : Fin m}
    {α : Space j.val} (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) :
    ∑ w ∈ R.derivatives, pairCount A sign j.castSucc α w ≤ rawCountBound A R :=
  pairCount_sum_le (x := (sign, ⟨j.castSucc, α⟩)) (mem_requestedPairs_of_label hα)

theorem rawCount_le {R : PacketRequest m n k b} {sign : Bool} {j : Fin m} {α : Space j.val}
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) {w : List (ComplexDerivativeSlot (n + k))}
    (hw : w ∈ R.derivatives) : pairCount A sign j.castSucc α w ≤ rawCountBound A R :=
  (pairCount_le_sum hw).trans (pairCount_label_le hα)

/-- The constant of the coefficients of the defect identity of one pair. -/
def pairConstant (A₀ : PacketTuple C s) (r : ℕ) (Kc : Bool × PacketLabel m → ℝ) (K' : ℝ)
    (x : Bool × PacketLabel m) : ℝ :=
  Real.log (max 1 ((2 : ℝ) ^ r * Kc x * ((2 : ℝ) ^ r) ^ maxWordLength A₀ x.1 x.2.1 x.2.2)) +
    maxWordLength A₀ x.1 x.2.1 x.2.2 * K'

theorem pairConstant_nonneg (A₀ : PacketTuple C s) (r : ℕ) (Kc : Bool × PacketLabel m → ℝ)
    {K' : ℝ} (hK' : 0 ≤ K') (x : Bool × PacketLabel m) : 0 ≤ pairConstant A₀ r Kc K' x :=
  add_nonneg (Real.log_nonneg (le_max_left _ _)) (mul_nonneg (Nat.cast_nonneg _) hK')

/-- A bound of the constants of the coefficients over the requested pairs. -/
def constantBound (A₀ : PacketTuple C s) (R : PacketRequest m n k b) (r : ℕ)
    (Kc : Bool × PacketLabel m → ℝ) (K' : ℝ) : ℝ :=
  ∑ x ∈ requestedPairs R, pairConstant A₀ r Kc K' x

theorem pairConstant_le (A₀ : PacketTuple C s) {R : PacketRequest m n k b} (r : ℕ)
    (Kc : Bool × PacketLabel m → ℝ) {K' : ℝ} (hK' : 0 ≤ K') {x : Bool × PacketLabel m}
    (hx : x ∈ requestedPairs R) : pairConstant A₀ r Kc K' x ≤ constantBound A₀ R r Kc K' :=
  Finset.single_le_sum (f := pairConstant A₀ r Kc K') (fun y _ => pairConstant_nonneg A₀ r Kc hK' y)
    hx

/-- A bound of the lengths of the completed words over the requested pairs. -/
def wordBound (A₀ : PacketTuple C s) (R : PacketRequest m n k b) : ℕ :=
  ∑ x ∈ requestedPairs R, maxWordLength A₀ x.1 x.2.1 x.2.2

theorem maxWordLength_le_wordBound (A₀ : PacketTuple C s) {R : PacketRequest m n k b}
    {x : Bool × PacketLabel m} (hx : x ∈ requestedPairs R) :
    maxWordLength A₀ x.1 x.2.1 x.2.2 ≤ wordBound A₀ R :=
  Finset.single_le_sum (f := fun x : Bool × PacketLabel m => maxWordLength A₀ x.1 x.2.1 x.2.2)
    (fun _ _ => Nat.zero_le _) hx

/-- A numerical level small against a precision. -/
theorem level_numerics {N lam pm : ℝ} (hN : 0 ≤ N) (hlam1 : lam ≤ 1) (hpm0 : 0 < pm) :
    N * (((1 - lam) * pm * min 1 pm / (N + 1)) / min 1 pm) ≤ (1 - lam) * pm := by
  have hp1 : 0 < min 1 pm := lt_min one_pos hpm0
  have hN1 : 0 < N + 1 := by linarith
  have hA : 0 ≤ (1 - lam) * pm := mul_nonneg (sub_nonneg.mpr hlam1) hpm0.le
  have he : (1 - lam) * pm * min 1 pm / (N + 1) / min 1 pm = (1 - lam) * pm / (N + 1) := by
    rw [div_right_comm, mul_div_assoc, div_self hp1.ne', mul_one]
  rw [he, ← mul_div_assoc, div_le_iff₀ hN1]
  nlinarith

/-! ## The raw sources of the output -/

section Raw

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- Source decompositions of output raws with a bounded count, every source from a member's source
with the part `lam` of its precision and its prefactor times at most `e^cB`. -/
def RawSourcesGood (N : ℕ) (cB lam : ℝ) {i : ι} {sign : Bool} {j : Fin m}
    {a : PacketAtom (core H rm)} {word : List (ComplexDerivativeSlot (n + k))}
    {dir : DefectDirection (n + k)} {Hth : RateThreshold m}
    (D : SourceDecomposition (Out i) sign j a word dir Hth) : Prop :=
  D.count ≤ N ∧ ∀ q, ∃ c, 0 ≤ c ∧ c ≤ cB ∧
    MemberSourceOf H rm h htay fam E Em window ready covers J i sign j (D.source q) lam c

variable {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  {Hs : RateThreshold m}
  (hsW : ∀ i u, Hs.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
  (hsM : ∀ e i u, Hs.Ready (fam.test i).path u → (J.member e).threshold.Ready (fam.test i).path u)
  (hswin : ∀ i u, Hs.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)
  {ε K' : ℝ} (hε : 0 ≤ ε) (hK' : 0 ≤ K')
  (hcross : ∀ e e' (src : PacketSourceIndex (J.member e).toUniformPacketBounds),
    NumericalCrossLossAt (J.member e').toUniformPacketBounds
      (J.member e').fixedSourceLossData src Hs ε K' J.joinWeight)
  {pm : ℝ} (hpm0 : 0 < pm) (hpmM : ∀ e, pm ≤ (J.member e).sourcePrecision)

include hB hsrc W hwords hlift hsW hsM hswin hε hK' hcross hpm0 hpmM in
/-- **The source decompositions of the requested output raws.** -/
theorem output_raw_sources {Kc : Bool × PacketLabel m → ℝ} (hKc0 : ∀ x, 0 ≤ Kc x)
    (hKc : ∀ (x : Bool × PacketLabel m) {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
      (members : ∀ i, PacketEvaluation (A.core i) T) (z : ℂ),
      (fun i => ((members i).raw x.1 ⟨x.2.1, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius →
      (∀ i (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length →
        w.length ≤ R.derivatives.sup List.length →
        ‖((members i).raw x.1 ⟨x.2.1, 0⟩).jet w z‖ ≤ W.jetBound) →
      CoeffJetBound H members x.1 x.2.1 x.2.2 z (R.derivatives.sup List.length) (Kc x))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (habs : (wordBound A R : ℝ) * (ε / min 1 pm) ≤ (1 - lam) * pm)
    (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (hraw : IsRaw a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (dir : DefectDirection (n + k)) :
    ∃ D : SourceDecomposition (Out i) sign j a word dir Hs,
      RawSourcesGood H rm h htay fam E Em window ready covers J
        (rawCountBound A R * ∑ e, (J.member e).sourceCount)
        (constantBound A R (R.derivatives.sup List.length) Kc K') lam D := by
  rcases ha with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, -⟩
  · have hx := mem_requestedPairs_of_label hα
    have hp1 : 0 < min 1 pm := lt_min one_pos hpm0
    have habs' : (maxWordLength A sign j.castSucc α : ℝ) * (ε / min 1 pm) ≤ (1 - lam) * pm :=
      (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (maxWordLength_le_wordBound A hx))
        (div_nonneg hε hp1.le)).trans habs
    obtain ⟨D, hc, hq⟩ := output_raw_decomposition H rm h hB htay hsrc fam E Em window ready covers
      J W hwords hlift hsW hsM hswin hε hK' hcross hpm0 hpmM sign j α hα
      (hKc0 (sign, ⟨j.castSucc, α⟩)) (hKc (sign, ⟨j.castSucc, α⟩)) hlam0 hlam1 habs' i word hw dir
    exact ⟨D, hc.trans (Nat.mul_le_mul_right _ (rawCount_le hα hw)), fun q =>
      ⟨pairConstant A (R.derivatives.sup List.length) Kc K' (sign, ⟨j.castSucc, α⟩),
        pairConstant_nonneg A _ Kc hK' _, pairConstant_le A _ Kc hK' hx, hq q⟩⟩
  · exact False.elim hraw
  · exact False.elim hraw

end Raw

/-! ## Frame sources of the output -/

section Frame

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (BE : DifferentiatedPacketBounds fam E) {Hout : RateThreshold m}
  (hready : ∀ i u, Hout.Ready (fam.test i).path u → BE.threshold.Ready (fam.test i).path u)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- An output source of an atom comes from a frame source: it has the frame source's mechanism,
cost, lower cost, precision and prefactor, and its nonzero points in the output's paid region of
the atom are active points of the frame source. -/
def FrameSourceOf (i : ι) (sign : Bool) (j : Fin m) {Hth : RateThreshold m}
    (a : PacketAtom (core H rm)) (src : PacketSource (Out i) sign j Hth) : Prop :=
  ∃ (atom : PacketAtom C) (hreq : RequestedSourceObject O sign j atom)
    (word' : List (ComplexDerivativeSlot (n + k))) (hw' : word' ∈ O.derivatives)
    (dir' : DefectDirection (n + k)) (r : Fin (BE.sources i sign j atom hreq word' hw' dir').count),
    src.mechanism =
        frameMechanism H rm ((BE.sources i sign j atom hreq word' hw' dir').source r).mechanism ∧
      src.cost = ((BE.sources i sign j atom hreq word' hw' dir').source r).cost ∧
      src.costLower = ((BE.sources i sign j atom hreq word' hw' dir').source r).costLower ∧
      src.precision = ((BE.sources i sign j atom hreq word' hw' dir').source r).precision ∧
      src.prefactor = ((BE.sources i sign j atom hreq word' hw' dir').source r).prefactor ∧
      ∀ z ∈ ((fam.weaken h htay).test i).sourceRegion Hth sign j a, src.value z ≠ 0 →
        z ∈ (⟨i, sign, j, atom, hreq, word', hw', dir', r⟩ :
          PacketSourceIndex BE.toUniformPacketBounds).active

/-- The frame's sources of the output come from frame sources. -/
theorem frameSources_sourceOf (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (hraw : ¬ IsRaw a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (dir : DefectDirection (n + k))
    (q : Fin (frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j a ha hraw
      word hw dir).count) :
    FrameSourceOf H rm h htay fam E Em window ready covers BE i sign j a
      ((frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j a ha hraw word
        hw dir).source q) := by
  cases a with
  | background sign' l l' =>
    exact ⟨_, requested_background ha, word, h.2.2.1 hw, dir, q, rfl, rfl, rfl, rfl, rfl,
      fun z hz hv => ⟨sourceRegion_weaken h (T := fam.test i) (hready i) hz, hv⟩⟩
  | backgroundRaw l sign' α =>
    exact ⟨_, requested_backgroundRaw h ha, word, h.2.2.1 hw, dir, q, rfl, rfl, rfl, rfl, rfl,
      fun z hz hv => ⟨sourceRegion_weaken h (T := fam.test i) (hready i) hz, hv⟩⟩
  | raw _ _ => exact (hraw trivial).elim
  | logarithm _ _ _ => exact (not_requested_logarithm ha).elim
  | cutoff _ => exact (not_requested_cutoff ha).elim

end Frame

/-! ## The sources of the output -/

section Sources

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em)
  (BE : DifferentiatedPacketBounds fam E) {Hout : RateThreshold m}
  (hready : ∀ i u, Hout.Ready (fam.test i).path u → BE.threshold.Ready (fam.test i).path u)
  (N : ℕ) (cB lam : ℝ)
  (hex : ∀ i sign (j : Fin m) (a : PacketAtom (core H rm)), RequestedSourceObject R sign j a →
    IsRaw a → ∀ word ∈ R.derivatives, ∀ dir : DefectDirection (n + k),
      ∃ D : SourceDecomposition (outputEvaluation H rm h htay fam E Em window ready covers i) sign
          j a word dir Hout,
        RawSourcesGood H rm h htay fam E Em window ready covers J N cB lam D)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- **The source decompositions of the requested atoms of the output**: from the members' sources
for the raws, the frame's, weakened, for the other atoms. -/
def outputSources : ∀ (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm)),
    RequestedSourceObject R sign j a → ∀ word ∈ R.derivatives, ∀ dir : DefectDirection (n + k),
      SourceDecomposition (Out i) sign j a word dir Hout
  | i, sign, j, .raw sign' l, ha, word, hw, dir =>
    Classical.choose (hex i sign j (.raw sign' l) ha trivial word hw dir)
  | i, sign, j, .background sign' l l', ha, word, hw, dir =>
    frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j
      (.background sign' l l') ha (fun hr => hr) word hw dir
  | i, sign, j, .backgroundRaw l sign' α, ha, word, hw, dir =>
    frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j
      (.backgroundRaw l sign' α) ha (fun hr => hr) word hw dir
  | i, sign, j, .logarithm sign' l l', ha, word, hw, dir =>
    frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j
      (.logarithm sign' l l') ha (fun hr => hr) word hw dir
  | i, sign, j, .cutoff c, ha, word, hw, dir =>
    frameSources H rm h hB htay fam E Em window ready covers BE hready i sign j
      (.cutoff c) ha (fun hr => hr) word hw dir

/-- An output source of an atom comes from a member's source or from a frame source. -/
def OutputSourceOf (i : ι) (sign : Bool) (j : Fin m) {Hth : RateThreshold m}
    (a : PacketAtom (core H rm)) (src : PacketSource (Out i) sign j Hth) : Prop :=
  (∃ c, 0 ≤ c ∧ c ≤ cB ∧ MemberSourceOf H rm h htay fam E Em window ready covers J i sign j src lam c) ∨
    FrameSourceOf H rm h htay fam E Em window ready covers BE i sign j a src

theorem outputSources_count (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ R.derivatives) (dir : DefectDirection (n + k)) :
    (outputSources H rm h hB htay fam E Em window ready covers J BE hready N cB lam hex i sign j a
      ha word hw dir).count ≤ N + BE.sourceCount := by
  cases a with
  | raw sign' l =>
    exact (Classical.choose_spec (hex i sign j (.raw sign' l) ha trivial word hw dir)).1.trans
      (Nat.le_add_right _ _)
  | background sign' l l' =>
    exact (frameSources_count H rm h hB htay fam E Em window ready covers BE hready i sign j _ ha
      (fun hr => hr) word hw dir).trans (Nat.le_add_left _ _)
  | backgroundRaw l sign' α =>
    exact (frameSources_count H rm h hB htay fam E Em window ready covers BE hready i sign j _ ha
      (fun hr => hr) word hw dir).trans (Nat.le_add_left _ _)
  | logarithm sign' l l' =>
    exact (frameSources_count H rm h hB htay fam E Em window ready covers BE hready i sign j _ ha
      (fun hr => hr) word hw dir).trans (Nat.le_add_left _ _)
  | cutoff c =>
    exact (frameSources_count H rm h hB htay fam E Em window ready covers BE hready i sign j _ ha
      (fun hr => hr) word hw dir).trans (Nat.le_add_left _ _)

/-- Every output source comes from a member's source or from a frame source. -/
theorem outputSources_sourceOf (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (core H rm))
    (ha : RequestedSourceObject R sign j a) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ R.derivatives) (dir : DefectDirection (n + k))
    (q : Fin (outputSources H rm h hB htay fam E Em window ready covers J BE hready N cB lam hex i
      sign j a ha word hw dir).count) :
    OutputSourceOf H rm h htay fam E Em window ready covers J BE cB lam i sign j a
      ((outputSources H rm h hB htay fam E Em window ready covers J BE hready N cB lam hex i sign j
        a ha word hw dir).source q) := by
  cases a with
  | raw sign' l =>
    exact Or.inl ((Classical.choose_spec (hex i sign j (.raw sign' l) ha trivial word hw dir)).2 q)
  | background sign' l l' =>
    exact Or.inr (frameSources_sourceOf H rm h hB htay fam E Em window ready covers BE hready i sign
      j _ ha (fun hr => hr) word hw dir q)
  | backgroundRaw l sign' α =>
    exact Or.inr (frameSources_sourceOf H rm h hB htay fam E Em window ready covers BE hready i sign
      j _ ha (fun hr => hr) word hw dir q)
  | logarithm sign' l l' =>
    exact Or.inr (frameSources_sourceOf H rm h hB htay fam E Em window ready covers BE hready i sign
      j _ ha (fun hr => hr) word hw dir q)
  | cutoff c =>
    exact Or.inr (frameSources_sourceOf H rm h hB htay fam E Em window ready covers BE hready i sign
      j _ ha (fun hr => hr) word hw dir q)

/-! ### Precisions, lower costs and prefactors -/

variable {pm : ℝ} (hpm0 : 0 < pm) (hpmM : ∀ e, pm ≤ (J.member e).sourcePrecision)

include hpmM in
theorem outputSourceOf_precision (hlam0 : 0 < lam) {i : ι} {sign : Bool} {j : Fin m}
    {Hth : RateThreshold m} {a : PacketAtom (core H rm)} {src : PacketSource (Out i) sign j Hth}
    (hs : OutputSourceOf H rm h htay fam E Em window ready covers J BE cB lam i sign j a src) :
    min (lam * pm) BE.sourcePrecision ≤ src.precision := by
  rcases hs with ⟨c, -, -, e, atom, hreq, w', hw', d', r, -, -, -, hp, -, -⟩ |
    ⟨atom, hreq, w', hw', d', r, -, -, -, hp, -, -⟩
  · rw [hp]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      ((hpmM e).trans ((J.member e).source_precision i sign j atom hreq w' hw' d' r)) hlam0.le)
  · rw [hp]
    exact (min_le_right _ _).trans (BE.source_precision i sign j atom hreq w' hw' d' r)

include hpm0 hpmM in
theorem outputSourceOf_costLower (hlam1 : lam ≤ 1) {i : ι} {sign : Bool} {j : Fin m}
    {Hth : RateThreshold m} {a : PacketAtom (core H rm)} {src : PacketSource (Out i) sign j Hth}
    (hs : OutputSourceOf H rm h htay fam E Em window ready covers J BE cB lam i sign j a src) :
    min (lam * pm) BE.sourcePrecision ≤ src.costLower := by
  rcases hs with ⟨c, -, -, e, atom, hreq, w', hw', d', r, -, -, hl, -, -, -⟩ |
    ⟨atom, hreq, w', hw', d', r, -, -, hl, -, -, -⟩
  · rw [hl]
    exact (min_le_left _ _).trans ((mul_le_of_le_one_left hpm0.le hlam1).trans
      ((hpmM e).trans ((J.member e).source_cost_lower i sign j atom hreq w' hw' d' r)))
  · rw [hl]
    exact (min_le_right _ _).trans (BE.source_cost_lower i sign j atom hreq w' hw' d' r)

theorem outputSourceOf_prefactor {i : ι} {sign : Bool} {j : Fin m}
    {Hth : RateThreshold m} {a : PacketAtom (core H rm)} {src : PacketSource (Out i) sign j Hth}
    (hs : OutputSourceOf H rm h htay fam E Em window ready covers J BE cB lam i sign j a src) :
    src.prefactor ≤ BE.constant + (∑ e, (J.member e).constant) * Real.exp cB := by
  have hsum0 : 0 ≤ ∑ e, (J.member e).constant :=
    Finset.sum_nonneg fun e _ => (J.member e).constant_positive.le
  rcases hs with ⟨c, -, hc, e, atom, hreq, w', hw', d', r, -, -, -, -, hpre, -⟩ |
    ⟨atom, hreq, w', hw', d', r, -, -, -, -, hpre, -⟩
  · rw [hpre]
    have h1 := (J.member e).source_prefactor i sign j atom hreq w' hw' d' r
    have h3 : (J.member e).constant ≤ ∑ e, (J.member e).constant :=
      Finset.single_le_sum (f := fun e => (J.member e).constant)
        (fun e _ => (J.member e).constant_positive.le) (Finset.mem_univ e)
    have h4 := Real.exp_le_exp.mpr hc
    have h5 : (((J.member e).sources i sign j atom hreq w' hw' d').source r).prefactor *
        Real.exp c ≤ (∑ e, (J.member e).constant) * Real.exp cB :=
      mul_le_mul (h1.trans h3) h4 (Real.exp_pos _).le hsum0
    linarith [BE.constant_positive]
  · rw [hpre]
    exact (BE.source_prefactor i sign j atom hreq w' hw' d' r).trans
      (le_add_of_nonneg_right (mul_nonneg hsum0 (Real.exp_pos _).le))

end Sources

#print axioms output_raw_sources
#print axioms frameSources_sourceOf
#print axioms outputSources_count
#print axioms outputSources_sourceOf
#print axioms outputSourceOf_precision
#print axioms outputSourceOf_costLower
#print axioms outputSourceOf_prefactor

end Hilbert16.CleanRoom.PositiveAnalytic
