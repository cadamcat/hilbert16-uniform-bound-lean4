import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Smooth packet tails with an ordinary terminal level

A tail starts at a specified prefix depth and has no central holomorphic
function. Its actual raw functions, ordinary terminal germs and finite
requests retain the original independent coordinates and source chart.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Prefixes in this tail have no extracted earlier exponent. -/
def IsLaterTailLabel (start : Fin (m + 1)) (α : PacketLabel m) : Prop :=
  start.val ≤ α.1.val ∧ ∀ j : Fin α.1.val, j.val < start.val → α.2 j = 0

/-- Actual local smooth functions and ordinary terminal germs of a tail.
There is no auxiliary central function or earlier-band realization.
Source: 04-calculus.tex:95–109,1033–1048,1080–1087. -/
structure LaterTailAtlas (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) (start : Fin (m + 1)) where
  tree : PacketTree m n b
  raw : Bool → PacketLabel m → LiftedFunction Tag (n + k)
  raw_independent : ∀ sign α, IsLaterTailLabel start α →
    (raw sign α).IndependentBefore (fun j => (F.freeNode j).val) α.1.val
  earlier_zero : ∀ sign ν, (tree.array sign).coeff ν ≠ 0 →
    ∀ j : Fin m, j.val < start.val → exponentCoordinates m ν j = 0
  coefficient : ∀ sign ν, OrdinaryCoefficient n b
    ((tree.array sign).coeff (exponentOfCoordinates m ν))
  terminal_identity : ∀ sign ν r x, IsLaterTailLabel start (PacketLabel.leaf m ν) →
    x ∈ (raw sign (PacketLabel.leaf m ν)).domain r →
    (fun j => x (Fin.castAdd k j)) ∈ (coefficient sign ν).domain →
      (raw sign (PacketLabel.leaf m ν)).value r x =
        (coefficient sign ν).value (fun j => x (Fin.castAdd k j))
  absent_raw : ∀ sign (j : Fin m) (α : Space j.val) a,
    IsLaterTailLabel start (PacketLabel.child j α a) →
    a ∉ tree.children sign j α → ∀ r x,
      x ∈ (raw sign (PacketLabel.child j α a)).domain r →
      (raw sign (PacketLabel.child j α a)).value r x = 0

/-- Two atlases use the same local lifted function. The comparison
includes local coverage in both directions, rather than only equality
when representatives happen to meet. -/
structure LocalLiftedInclusion {d : ℕ} (f g : LiftedFunction Tag d) where
  represented : ∀ r x, x ∈ f.domain r →
    ∃ (W : Set (ComplexSpace d)) (s : g.Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ f.domain r ∧ W ⊆ g.domain s ∧
      g.tag s = f.tag r ∧ Set.EqOn (f.value r) (g.value s) W

/-- Evaluations of the tail use the old independent input functions.
Only actual tail labels impose a domain obligation; the carrier request
may also contain earlier old labels needed by the finite construction.
Main raw uses retain the owner/label validity of packet evaluations.
See 03-separation.tex:115–147 and 04-calculus.tex:46–77,95–109. -/
structure LaterTailEvaluation {start : Fin (m + 1)}
    (V : LaterTailAtlas Tag F n b start)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) where
  domain : Bool → PacketLabel m → Set ℂ
  /-- The local smooth formula is available in a path neighborhood
  even at the side and at the start of the admitted interval.
  Source: 03-separation.tex:67–76,115–120 and 04-calculus.tex:95–109. -/
  domain_open : ∀ sign α, IsOpen (domain sign α)
  raw : ∀ sign α, LiftedEvaluation (V.raw sign α) (domain sign α) T.input
  lift : ∀ sign (j : Fin m) α, IsLaterTailLabel start ⟨j.castSucc, α⟩ →
    (raw sign ⟨j.castSucc, α⟩).lift = E.lift sign j
  /-- The late comparisons for an individual path.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:34–42,73–77. -/
  coverageThreshold : RateThreshold m
  /-- A later start can be chosen on this very path.
  Source: 03-separation.tex:106–112 and 04-calculus.tex:73–77. -/
  coverage_ready : ∀ᶠ u in atTop, coverageThreshold.Ready T.path u
  /-- The active labels of this tail are covered on the actual test.
  Source: 03-separation.tex:91–119 and 04-calculus.tex:46–77,356–402. -/
  requested : ∀ sign (j : Fin m) α, IsLaterTailLabel start ⟨j.castSucc, α⟩ →
    (sign, ⟨j.castSucc, α⟩) ∈ R.labels →
      T.admittedRegion coverageThreshold sign j .band ⊆ domain sign ⟨j.castSucc, α⟩
  /-- Tail uses keep the band's owner and the parent's owning fringe.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,356–402. -/
  domain_uses : ∀ u ∈ R.domainUses, u.backgroundNode = none →
    IsLaterTailLabel start u.label → u.Owned →
    T.admittedRegion coverageThreshold u.sign u.owner u.region ⊆ domain u.sign u.label

/-- A finite tail transition is independently differentiated before
substitution of the path; its rate uses the original current background.
Each child retains its own selected outer determination, while the extracted
rate retains its inner determination. Source: 04-calculus.tex:101–109,1012–1073. -/
structure LaterTailTransition {start : Fin (m + 1)}
    (V : LaterTailAtlas Tag F n b start)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : ∀ i, LaterTailEvaluation V (E i))
    (t : TransitionRequest m) (H : RateThreshold m) (K : ℝ) where
  truncation : PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget
  remainder : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ
  /-- All retained terms use the same ready owning fringe.
  Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,101–109,141–158. -/
  local_remainder : ∀ i z, z ∈ ((A.test i).admittedRegion H t.sign t.band .fringe) →
    ∃ (W : Set (ComplexSpace (n + k)))
      (parent : (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).Representative)
      (child : ∀ a : truncation.terms,
        (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
      (rate : (C.logarithm t.sign t.band t.band).Representative),
      IsOpen W ∧ (A.test i).input z ∈ W ∧
      W ⊆ (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain parent ∧
      (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent = (E i).lift t.sign t.band ∧
      (∀ a, W ⊆ (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a) ∧
        (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift) ∧
      W ⊆ (C.logarithm t.sign t.band t.band).domain rate ∧
      (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band ∧
      ∀ word, remainder i word z = complexIndependentJet word (fun x =>
        (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
          ∑ a : truncation.terms,
            Complex.exp (-(a.val : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x)
          ((A.test i).input z)
  /-- The differentiated estimate uses that same interval.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:46–77,101–109. -/
  estimate : ∀ i word, word ∈ R.derivatives → ∀ z,
    z ∈ ((A.test i).admittedRegion H t.sign t.band .fringe) →
      ‖remainder i word z‖ ≤ K * Real.exp
        (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- Supported defects of a tail use the original source chart's cutoff
and retained-join mechanisms, with all independent derivatives retained.
See 03-separation.tex:174–205 and 04-calculus.tex:101–109,407–429. -/
structure LaterTailSources {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (L : LaterTailEvaluation V E) (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m) where
  count : ℕ
  source : Fin count → PacketSource E sign j H
  /-- Use the open atom domain on the ready band, including its side.
  Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:46–77,101–127. -/
  domain : T.mainRegion R H sign j α ⊆ L.domain sign ⟨j.castSucc, α⟩
  /-- The supported sum represents the defect on that same interval.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,356–402. -/
  exact_sum : ∀ z ∈ T.mainRegion R H sign j α,
    liftedDefect (L.raw sign ⟨j.castSucc, α⟩) word direction z = ∑ s, (source s).value z

/-- Common growth on the requested bands proper, safe-column bounds,
transitions and supported source bounds for the full requested tails. Earlier carrier transitions are excluded
explicitly; they are not transitions of the new smooth function.
Source: 04-calculus.tex:101–127,1080–1087. -/
structure UniformLaterTailBounds {start : Fin (m + 1)}
    (V : LaterTailAtlas Tag F n b start)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : ∀ i, LaterTailEvaluation V (E i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The family threshold covers the tail demand on the backward
  and forward interval of the original test. Source: 03-separation.tex:91–112
  and 04-calculus.tex:46–77,356–402. -/
  coverage : ∀ i sign α (z : ℂ), IsLaterTailLabel start α → (A.test i).InWindow threshold z.re →
    (A.test i).MainDemandAt R sign α z → z ∈ (L i).domain sign α
  comparisons_diverge : ∀ i e, e ∈ threshold.comparisons →
    Tendsto (e.1.eval (A.test i).path) atTop atTop
  /-- The growth bound follows the actual occurrence of the tail label.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  growth : ∀ i sign (j : Fin m) α, IsLaterTailLabel start ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).mainRegion R threshold sign j α,
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re +
          constant * (A.test i).path.enteringExceptional j
  /-- Near the side the exceptional term drops out for each demanded occurrence.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  side_growth : ∀ i sign (j : Fin m) α, IsLaterTailLabel start ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).admittedRegion threshold sign j .fringe,
    (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re
  /-- A column and its entering collars serve the finitely many requested derivatives
  together.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  safe_columns : ∀ i a, (A.test i).geometry.commonStart < a →
    (∀ u ∈ Icc a (a + R.safeIntervalLength), threshold.Ready (A.test i).path u) →
    ∃ u ∈ Icc a (a + R.safeIntervalLength),
      SafeColumn (E i) threshold constant u ∧
      (∀ sign (j : Fin m) α, IsLaterTailLabel start ⟨j.castSucc, α⟩ →
        ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).mainRegion R threshold sign j α, z.re = u →
          logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            constant * (((A.test i).geometry.determination sign j).scale j z).re) ∧
      (∀ sign (j : Fin m) (hj : 0 < j.val) α,
        IsLaterTailLabel start ⟨j.castSucc, α⟩ →
        (A.test i).path.scale j u /
          Real.rpow ((A.test i).path.referenceLog j u) ((A.test i).geometry.sidePower + 3) <
            (A.test i).path.enteringExceptional j → ∀ word ∈ R.derivatives, ∀ z,
        z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((A.test i).geometry.room sign j).domain →
        (A.test i).InWindow threshold z.re →
        (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
        |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          R.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional j) →
          logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            constant * (((A.test i).geometry.determination sign j).scale j z).re)
  transition : ∀ t ∈ R.transitions, IsLaterTailLabel start ⟨t.band.castSucc, t.prefixValues⟩ →
    LaterTailTransition V A E L t threshold constant
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  /-- Decompose the differentiated defect wherever the tail label is requested, including an
  owned use.
  See 03-separation.tex:174–205 and 04-calculus.tex:101–109,407–429. -/
  sources : ∀ i sign (j : Fin m) α, IsLaterTailLabel start ⟨j.castSucc, α⟩ →
    R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ direction,
      LaterTailSources (L i) sign j α word direction threshold
  source_count : ∀ i sign j α htail ha word hw direction,
    (sources i sign j α htail ha word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j α htail ha word hw direction s,
    sourcePrecision ≤ ((sources i sign j α htail ha word hw direction).source s).precision
  source_prefactor : ∀ i sign j α htail ha word hw direction s,
    ((sources i sign j α htail ha word hw direction).source s).prefactor ≤ constant
  source_cost : ∀ i sign j α htail ha word hw direction s,
    sourcePrecision ≤ ((sources i sign j α htail ha word hw direction).source s).costLower

/-- Finite plans precede the families; selected histories retain actual
source functions, lifts and joins through every later compatible request.
Initial histories cover every real target of the enlarged old plan.
Source: 04-calculus.tex:34–42,101–127,1080–1087. -/
structure LaterTailData {start : Fin (m + 1)} (C : PacketCore Tag F n b)
    (V : LaterTailAtlas Tag F n b start) where
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R
  /-- The earlier prepared tail pays the finite items and entering prefixes of
  a later prepared request at every retained join.
  Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–313. -/
  plan_held : PreparationKeepsHeld C (fun R => (plan R).working)
  root_requested : ∀ R sign, (sign, ⟨start, 0⟩) ∈ (plan R).working.labels
  root_fringe_use : ∀ R sign (j : Fin m), j.val + 1 = start.val →
    ({sign := sign, label := ⟨start, 0⟩, backgroundNode := none,
      owner := j, region := .fringe} : PacketDomainUse m) ∈ (plan R).working.domainUses
  truncation : ∀ R t, t ∈ (plan R).working.transitions →
    IsLaterTailLabel start ⟨t.band.castSucc, t.prefixValues⟩ →
      PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget
  /-- The finite transition uses each child at its parent's fringe.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:280–304,356–402. -/
  child_use : ∀ R t ht htail a, a ∈ (truncation R t ht htail).terms →
    ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
      backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
        (plan R).working.domainUses
  availability : PacketAvailability C plan
  history_tail : ∀ h u, LaterTailEvaluation V ((availability.state h).evaluation u)
  history_bounds : ∀ h, Nonempty (UniformLaterTailBounds V (availability.state h).family
    (availability.state h).evaluation (history_tail h))

/-- The last tail has no remaining nonzero exponent coordinate. -/
theorem LaterTailAtlas.terminal_support {start : Fin (m + 1)}
    (V : LaterTailAtlas Tag F n b start) (terminal : start.val = m)
    (sign : Bool) (ν : Retest.FlagExponent m) (hν : (V.tree.array sign).coeff ν ≠ 0) :
    ν = 0 := by
  have he : exponentCoordinates m ν = 0 := by
    funext j
    exact V.earlier_zero sign ν hν j (by have hj := j.isLt; omega)
  have h := congrArg (exponentOfCoordinates m) he
  simpa only [exponentOfCoordinates_coordinates, exponentOfCoordinates_zero] using h

/-- At the terminal level the root is its actual ordinary analytic
coefficient, with no additional angular band. -/
theorem LaterTailAtlas.terminal_root_value
    (V : LaterTailAtlas Tag F n b (Fin.last m)) (sign : Bool)
    (r : (V.raw sign ⟨Fin.last m, 0⟩).Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ (V.raw sign ⟨Fin.last m, 0⟩).domain r)
    (hordinary : (fun j => x (Fin.castAdd k j)) ∈ (V.coefficient sign 0).domain) :
    (V.raw sign ⟨Fin.last m, 0⟩).value r x =
      (V.coefficient sign 0).value (fun j => x (Fin.castAdd k j)) := by
  exact V.terminal_identity sign 0 r x ⟨le_rfl, fun _ _ => rfl⟩ hx hordinary

/-- Every finite tail plan has an actual selected source history. This
uses the old packet's genuine real regime and the tail's anchor coverage. -/
theorem LaterTailData.history_nonempty {start : Fin (m + 1)}
    {C : PacketCore Tag F n b} {V : LaterTailAtlas Tag F n b start}
    (D : LaterTailData C V) (old : PacketData C) (R : PacketRequest m n k b) :
    Nonempty D.availability.History := by
  obtain ⟨targets⟩ := old.regime.targets_nonempty (D.plan R).working
  obtain ⟨_, history, _⟩ := D.availability.through_anchors R targets
  exact ⟨history 0⟩

#print axioms LaterTailAtlas.terminal_support
#print axioms LaterTailAtlas.terminal_root_value
#print axioms LaterTailData.history_nonempty

end Hilbert16.Blueprint
