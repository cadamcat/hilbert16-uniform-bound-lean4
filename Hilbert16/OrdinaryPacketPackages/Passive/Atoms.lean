import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Differentiated
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-!
# Atoms, formulas, mechanisms and defect words of the passive extension

Atoms, pure formulas and source mechanisms of the passively extended core are
those of the old core: the same raws, background raws, backgrounds,
logarithms and cutoffs, pulled back along the projection forgetting the
passive inputs. A derivative word or defect direction of the extended inputs
without a passive slot is the image of a unique old one; along a passive slot
every jet of a pulled function vanishes, so such defects are zero.
`passiveOldWord` and `passiveOldDirection` pick the old word and direction
(the empty word and the path direction when there is none) and
`passiveDefectWeight` is `1` for a lifted defect and `0` otherwise, so a
lifted source decomposition keeps the old count and the old source data.

The fact bundles below are the proof obligations of the lifted bounds
(`Passive/Bounds.lean`, `Passive/Differentiated.lean`); each is one Pending
sheet. Bounds of a pulled jet along a passive word hold because the jet is
`0` and every right side is nonnegative (bounded below by the old bound at
the empty word, which a sublist-closed request contains).
Source: 04-calculus.tex:90–158 (finite-request bounds), 101–127 (defects and
source decompositions), 1089–1144 (passive inputs held fixed);
03-separation.tex:91–205.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-! ### Atoms, formulas and mechanisms -/

/-- Atoms of the extended core as atoms of the old core. -/
def passiveOldAtom {b : Space n} {P : RealPacketField Tag F n b} {r : Space q} :
    PacketAtom (passiveCore P q r) → PacketAtom P.core
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- Formulas of the extended core as formulas of the old core. Coordinate
functions and inner derivatives, which pure formulas do not contain, become
the constant `0`. -/
def passiveOldFormula {b : Space n} {P : RealPacketField Tag F n b} {r : Space q} :
    PacketFormula (passiveCore P q r) → PacketFormula P.core
  | .constant z => .constant z
  | .coordinate _ => .constant 0
  | .atom a => .atom (passiveOldAtom a)
  | .add f g => .add (passiveOldFormula f) (passiveOldFormula g)
  | .mul f g => .mul (passiveOldFormula f) (passiveOldFormula g)
  | .inv f => .inv (passiveOldFormula f)
  | .exp f => .exp (passiveOldFormula f)
  | .differentiate _ _ => .constant 0

/-- Source mechanisms of the old core as mechanisms of the extended core. -/
def passiveMechanism {b : Space n} {P : RealPacketField Tag F n b} (r : Space q) {j : Fin m} :
    SourceMechanism P.core j → SourceMechanism (passiveCore P q r) j
  | .cutoff c node hr hd hl cos hc => .cutoff c node hr hd hl cos hc
  | .join i hi => .join i hi

/-! ### Defect words and directions -/

/-- The old word of an extended word: its unlifted word, or the empty word if
it has a passive slot. -/
def passiveOldWord (n q k : ℕ) (w : List (ComplexDerivativeSlot ((n + q) + k))) :
    List (ComplexDerivativeSlot (n + k)) :=
  (passiveUnliftWord n q k w).getD []

/-- Whether a defect direction of the extended inputs is not a passive
coordinate. -/
def passiveDirectionLifts (n q k : ℕ) : DefectDirection ((n + q) + k) → Bool
  | .independent j => (passiveUnliftIndex n q k j).isSome
  | .path => true

/-- The old direction of an extended defect direction (the path direction for
a passive coordinate). -/
def passiveOldDirection (n q k : ℕ) : DefectDirection ((n + q) + k) → DefectDirection (n + k)
  | .independent j =>
    match passiveUnliftIndex n q k j with
    | some i => .independent i
    | none => .path
  | .path => .path

/-- `1` for a lifted defect (no passive slot in the word or the direction),
`0` otherwise. -/
def passiveDefectWeight (n q k : ℕ) (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (d : DefectDirection ((n + q) + k)) : ℂ :=
  if ((passiveUnliftWord n q k w).isSome && passiveDirectionLifts n q k d) = true then 1 else 0

/-! ### Fact bundles -/

/-- Formula facts: the old formulas of the transition, normalization and
background-transition formulas are the same formulas of the old core; an old
evaluation of the old formula of a pure formula gives an evaluation of the
formula along an extended test, with the jets `passiveLiftedJet` of the old
jets (local representative: the preimage of the old one under the input
projection, atom values composed with the projection).
Source: 04-calculus.tex:101–109; 1089–1144. -/
structure PassiveFormulaFacts {b : Space n} (P : RealPacketField Tag F n b) (q : ℕ)
    (r : Space q) : Prop where
  transition : ∀ (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ),
    passiveOldFormula (PacketFormula.transition (C := passiveCore P q r) sign j α terms) =
      PacketFormula.transition sign j α terms
  normalization : ∀ (sign : Bool) (j : Fin m) (ν : Space m),
    passiveOldFormula (PacketFormula.normalization (C := passiveCore P q r) sign j ν) =
      PacketFormula.normalization sign j ν
  backgroundTransition : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ),
    passiveOldFormula
        (PacketFormula.backgroundTransition (C := passiveCore P q r) l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms
  backgroundLabelTransition : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
      (terms : List ℝ),
    passiveOldFormula
        (PacketFormula.backgroundLabelTransition (C := passiveCore P q r) l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms
  atom_domains : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
      (E : PacketEvaluation P.core U) (f : PacketFormula (passiveCore P q r)), PureFormula f →
    ∀ {D : Set ℂ}, FormulaEvaluation E (passiveOldFormula f) D →
      ∀ a ∈ f.atoms, D ⊆ a.domain (L.evaluation E)
  local_formula : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
      (E : PacketEvaluation P.core U) (f : PacketFormula (passiveCore P q r)), PureFormula f →
    ∀ {D : Set ℂ} (V : FormulaEvaluation E (passiveOldFormula f) D), ∀ z ∈ D,
      ∃ (O : Set (ComplexSpace ((n + q) + k)))
        (v : PacketAtom (passiveCore P q r) → ComplexSpace ((n + q) + k) → ℂ),
        IsOpen O ∧ L.test.input z ∈ O ∧
        (∀ a ∈ f.atoms, ∃ ρ : a.function.Representative,
          a.function.tag ρ = (a.evaluation (L.evaluation E)).lift ∧ O ⊆ a.function.domain ρ ∧
            Set.EqOn (v a) (a.function.value ρ) O) ∧
        (∀ x ∈ O, f.RegularAt v x) ∧
        ∀ word, passiveLiftedJet n q k V.jet word z =
          complexIndependentJet word (f.eval v) (L.test.input z)

/-- Passing to the later passive anchor keeps every source occurrence inside
the old window. Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:46–77. -/
theorem passive_sourceRegion_subset {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {W : PacketRequest m n k b} {U : PacketTest F n b W}
    {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
    {sign : Bool} {j : Fin m} {H : RateThreshold m} (a : PacketAtom (passiveCore P q r)) :
    L.test.sourceRegion H sign j a ⊆ U.sourceRegion H sign j (passiveOldAtom a) := by
  intro z hz
  refine ⟨⟨hz.1.1, (sub_le_sub_right L.anchor_eq.le W.backstep).trans hz.1.2.1, hz.1.2.2⟩, ?_⟩
  cases a <;> exact hz.2

/-- Source facts: requested objects and words of a working request are old
ones; join indices and cutoff mechanisms are kept; a weighted old source
(weight of norm at most one) is a source of the lifted evaluation with the
same cost, precision and prefactor (its support lies in the old region, which
lies in the new one; baselines are the old ones since the geometry and path
are the old ones); a lifted defect is the weight times the old defect of the
old word and direction, so the weighted old terms sum to it.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,1089–1144. -/
structure PassiveSourceFacts {b : Space n} (P : RealPacketField Tag F n b) (q : ℕ)
    (r : Space q) : Prop where
  requested : ∀ {W : PacketRequest m n k b} (R : PacketRequest m (n + q) k (Fin.append b r))
      {sign : Bool} {j : Fin m} {a : PacketAtom (passiveCore P q r)},
    RequestedSourceObject (passiveWorkingRequest r R W) sign j a →
      RequestedSourceObject W sign j (passiveOldAtom a)
  words : ∀ {W : PacketRequest m n k b} {ι : Type} {B : ControlledPacketTests F b W ι}
      {R : PacketRequest m (n + q) k (Fin.append b r)} (_L : PassiveFamilyLift r B R)
      (w : List (ComplexDerivativeSlot ((n + q) + k))),
    w ∈ (passiveWorkingRequest r R W).derivatives → passiveOldWord n q k w ∈ W.derivatives
  weight_le : ∀ (w : List (ComplexDerivativeSlot ((n + q) + k)))
      (d : DefectDirection ((n + q) + k)), ‖passiveDefectWeight n q k w d‖ ≤ 1
  joinIndex : ∀ {j : Fin m} (μ : SourceMechanism P.core j),
    (passiveMechanism r μ).joinIndex = μ.joinIndex
  cutoff : ∀ {j : Fin m} (μ : SourceMechanism P.core j) (c : P.core.Cutoff) (node : Fin m)
      (hr : node < j) (hd : node ∉ Set.range F.freeNode)
      (hl : ∀ l, l < j → F.coefficient node l = 0) (cos : Option (Fin m))
      (hc : ∀ l, cos = some l → j ≤ l),
    passiveMechanism r μ =
        SourceMechanism.cutoff (C := passiveCore P q r) c node hr hd hl cos hc →
      μ = SourceMechanism.cutoff c node hr hd hl cos hc
  support : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
      (E : PacketEvaluation P.core U) {sign : Bool} {j : Fin m} {H : RateThreshold m}
      (S : PacketSource E sign j H) (c : ℂ),
    Function.support (fun z => c * S.value z) ⊆
      (passiveMechanism r S.mechanism).region (L.evaluation E) sign
  cost_comparison : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
      (E : PacketEvaluation P.core U) {sign : Bool} {j : Fin m} {H : RateThreshold m}
      (S : PacketSource E sign j H) (c : ℂ),
    ∀ z ∈ (U.geometry.room sign j).domain, H.Ready U.path z.re → c * S.value z ≠ 0 →
      S.costLower * (passiveMechanism r S.mechanism).baseline sign L.test z ≤ S.cost z
  cost_positive : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {E : PacketEvaluation P.core U} {sign : Bool} {j : Fin m} {H : RateThreshold m}
      (S : PacketSource E sign j H) (c : ℂ),
    ∀ z ∈ (U.geometry.room sign j).domain, H.Ready U.path z.re → c * S.value z ≠ 0 →
      0 < S.cost z
  estimate : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {E : PacketEvaluation P.core U} {sign : Bool} {j : Fin m} {H : RateThreshold m}
      (S : PacketSource E sign j H) (c : ℂ), ‖c‖ ≤ 1 →
    ∀ z ∈ (U.geometry.room sign j).domain, H.Ready U.path z.re →
      ‖c * S.value z‖ ≤ S.prefactor * Real.exp (-S.precision * S.cost z)
  atom_domain : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
      (E : PacketEvaluation P.core U) {sign : Bool} {j : Fin m}
      {H : RateThreshold m} (a : PacketAtom (passiveCore P q r)),
    U.sourceRegion H sign j (passiveOldAtom a) ⊆ (passiveOldAtom a).domain E →
      L.test.sourceRegion H sign j a ⊆ a.domain (L.evaluation E)
  exact_sum : ∀ {W : PacketRequest m n k b} {U : PacketTest F n b W}
      {R : PacketRequest m (n + q) k (Fin.append b r)} (L : PassiveLift r U R)
      (E : PacketEvaluation P.core U) {sign : Bool} {j : Fin m}
      {a : PacketAtom (passiveCore P q r)} {w : List (ComplexDerivativeSlot ((n + q) + k))}
      {d : DefectDirection ((n + q) + k)} {H : RateThreshold m}
      (S : SourceDecomposition E sign j (passiveOldAtom a) (passiveOldWord n q k w)
        (passiveOldDirection n q k d) H),
    ∀ z ∈ L.test.sourceRegion H sign j a,
      liftedDefect (a.evaluation (L.evaluation E)) w d z =
        ∑ i, passiveDefectWeight n q k w d * (S.source i).value z

section Family

variable {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
  {W : PacketRequest m n k b} {ι : Type} {B : ControlledPacketTests F b W ι}
  {R : PacketRequest m (n + q) k (Fin.append b r)}

/-- Growth, background-jet, safe-column and join facts of the lifted family:
the fields of `UniformPacketBounds` for the lifted tests and evaluations, with the
old constant, threshold and precisions. Along a lifted word the jets are the
old jets of an old requested word; along a word with a passive slot they are
`0`, and the right sides are nonnegative (old bound at the empty word).
Source: 03-separation.tex:91–172; 04-calculus.tex:90–158,1089–1144. -/
structure PassiveGrowthFacts (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) (U : UniformPacketBounds B E) : Prop where
  raw_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    ∀ word ∈ (passiveWorkingRequest r R W).derivatives, ∀ z,
      z ∈ (L.lift i).test.mainRegion (passiveWorkingRequest r R W) U.threshold sign j α →
      logPlusNorm (((L.evaluation E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        U.constant * (((L.lift i).test.geometry.determination sign j).scale j z).re +
          U.constant * (L.lift i).test.path.enteringExceptional j
  side_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    ∀ word ∈ (passiveWorkingRequest r R W).derivatives, ∀ z,
      z ∈ (L.lift i).test.admittedRegion U.threshold sign j .fringe →
      (L.lift i).test.MainDemandAt (passiveWorkingRequest r R W) sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((L.evaluation E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        U.constant * (((L.lift i).test.geometry.determination sign j).scale j z).re
  background_raw_growth : ∀ i sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel (passiveWorkingRequest r R W) sign j α l →
    ∀ word ∈ (passiveWorkingRequest r R W).derivatives, ∀ z,
      z ∈ ((L.lift i).test.geometry.room sign j).belowSide →
      (L.lift i).test.InWindow U.threshold z.re →
      (L.lift i).test.BackgroundDemandAt (passiveWorkingRequest r R W) l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((L.evaluation E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        U.constant * (((L.lift i).test.geometry.determination sign j).scale j z).re +
          U.constant * (L.lift i).test.path.enteringExceptional j
  background_raw_side : ∀ i sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel (passiveWorkingRequest r R W) sign j α l →
    ∀ word ∈ (passiveWorkingRequest r R W).derivatives, ∀ z,
      z ∈ ((L.lift i).test.geometry.room sign j).fringe →
      (L.lift i).test.InWindow U.threshold z.re →
      (L.lift i).test.BackgroundDemandAt (passiveWorkingRequest r R W) l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((L.evaluation E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        U.constant * (((L.lift i).test.geometry.determination sign j).scale j z).re
  background_jets : ∃ K : ℝ, ∀ i sign (j : Fin m) l,
    ∀ word ∈ (passiveWorkingRequest r R W).derivatives, ∀ z,
      z ∈ ((L.lift i).test.geometry.room sign j).belowSide →
      U.threshold.Ready (L.lift i).test.path z.re →
      ‖((L.evaluation E i).background sign j l).jet word z‖ ≤ K
  safe_columns : ∀ i a, (L.lift i).test.geometry.commonStart < a →
    (∀ u ∈ Set.Icc a (a + (passiveWorkingRequest r R W).safeIntervalLength),
      U.threshold.Ready (L.lift i).test.path u) →
    ∃ u ∈ Set.Icc a (a + (passiveWorkingRequest r R W).safeIntervalLength),
      SafeColumn (L.evaluation E i) U.threshold U.constant u
  background_join : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l z,
    z ∈ ((L.lift i).test.geometry.room sign j).collar →
    U.threshold.Ready (L.lift i).test.path z.re →
      ‖((L.evaluation E i).background sign j l).jet [] z -
        ((L.evaluation E i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      U.constant * Real.exp (-U.joinPrecision * (L.lift i).test.path.joinCost j z.re)
  background_fringe : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l z,
    z ∈ ((L.lift i).test.geometry.room sign j).fringe →
    U.threshold.Ready (L.lift i).test.path z.re →
      ‖((L.evaluation E i).background sign j l).jet [] z -
        ((L.evaluation E i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      U.constant * Real.exp (-U.fringePrecision *
        (((L.lift i).test.geometry.determination sign j).scale j z).re)

/-- Transition facts of the lifted family: the lifted jets of the old
transition and background-transition evaluations satisfy the old estimates for
every requested word of the working request (zero along passive words), and
the zero child of a background tree is the next band's background.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,141–158,1089–1144. -/
structure PassiveTransitionFacts (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) : Prop where
  transition : ∀ {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
      (T : UniformTransition B E t H K), 0 < K →
    ∀ i word, word ∈ (passiveWorkingRequest r R W).derivatives → ∀ z,
      z ∈ (L.lift i).test.admittedRegion H t.sign t.band .fringe →
        ‖passiveLiftedJet n q k (T.evaluation i).jet word z‖ ≤ K * Real.exp
          (-t.budget * (((L.lift i).test.geometry.determination t.sign t.band).scale
            t.band z).re)
  background : ∀ {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
      (T : UniformBackgroundTransition B E l sign j M H K), 0 < K →
    ∀ i word, word ∈ (passiveWorkingRequest r R W).derivatives → ∀ z,
      z ∈ (L.lift i).test.admittedRegion H sign j .fringe →
        ‖passiveLiftedJet n q k (T.evaluation i).jet word z‖ ≤ K * Real.exp
          (-M * (((L.lift i).test.geometry.determination sign j).scale j z).re)
  background_zero_child : ∀ {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ}
      {H : RateThreshold m} {K : ℝ} (_T : UniformBackgroundTransition B E l sign j M H K),
    ∀ i (h : j.val + 1 < m) word, word ∈ (passiveWorkingRequest r R W).derivatives → ∀ z,
      z ∈ (L.lift i).test.admittedRegion H sign j .fringe →
        ((L.evaluation E i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word z =
          ((L.evaluation E i).background sign ⟨j.val + 1, h⟩ l).jet word z
  label : ∀ {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
      {H : RateThreshold m} {K : ℝ}
      (T : UniformBackgroundLabelTransition B E l sign j α M H K), 0 < K →
    ∀ i word, word ∈ (passiveWorkingRequest r R W).derivatives → ∀ z,
      z ∈ (L.lift i).test.admittedRegion H sign j .fringe →
        ‖passiveLiftedJet n q k (T.evaluation i).jet word z‖ ≤ K * Real.exp
          (-M * (((L.lift i).test.geometry.determination sign j).scale j z).re)

end Family

end Hilbert16.OrdinaryPacketPackages
