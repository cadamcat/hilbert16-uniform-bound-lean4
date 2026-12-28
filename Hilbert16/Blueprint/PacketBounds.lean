import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Quantitative packet bounds and supported sources

Bounds apply on the full named bands once finite numerical comparisons hold.
Supported defects, their costs and their loss budgets are separate from real
Taylor matching. Source counts and precision constants are uniform for one
controlled finite request.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def logPlusNorm (z : ℂ) : ℝ := Real.log (max 1 ‖z‖)

/-- Defects can be measured in an independent coordinate or after a
holomorphic input path has been substituted. -/
inductive DefectDirection (n : ℕ) where
  | independent (j : Fin n)
  | path

def liftedDefect {Tag : Type} {n : ℕ} {g : LiftedFunction Tag n} {D : Set ℂ}
    {input : ℂ → ComplexSpace n} (V : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot n)) : DefectDirection n → ℂ → ℂ
  | .independent j => fun z => V.jet ((j, true) :: word) z -
      Complex.I * V.jet ((j, false) :: word) z
  | .path => fun z => fderiv ℝ (V.jet word) z Complex.I -
      Complex.I * fderiv ℝ (V.jet word) z 1

/-- Exactly the cutoff and selected-join costs permitted in a band.
Source: 03-separation.tex:174–204. -/
inductive SourceMechanism {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (j : Fin m) where
  | cutoff (rule : C.Cutoff) (node : Fin m) (earlier : node < j)
      (dependent : node ∉ Set.range F.freeNode)
      (child_later : ∀ l, l < j → F.coefficient node l = 0)
      (cosineNode : Option (Fin m)) (later : ∀ l, cosineNode = some l → j ≤ l)
  | join (node : Fin m) (earlier : node < j)

namespace SourceMechanism

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {j : Fin m}

def baseline (sign : Bool) (T : PacketTest F n b R) : SourceMechanism C j → ℂ → ℝ
  | .cutoff _ r _ _ _ none _ => fun z =>
      Real.exp (((T.geometry.determination sign j).logarithm r z).re)
  | .cutoff _ r _ _ _ (some l) _ => fun z =>
      Real.exp (((T.geometry.determination sign j).logarithm r z).re) *
        Real.cos (((T.geometry.determination sign j).logarithm l z).im)
  | .join i _ => fun z => T.path.joinCost i z.re

def region (E : PacketEvaluation C T) (sign : Bool) : SourceMechanism C j → Set ℂ
  | .cutoff c _ _ _ _ _ _ => {z ∈ E.cutoffDomain c |
      ∃ slot : ComplexDerivativeSlot (n + k), (E.cutoff c).jet [slot] z ≠ 0}
  | .join i _ => (T.geometry.room sign i).collar

end SourceMechanism

/-- An actual defect term, with its supported cost and positive precision.
A larger permitted cost must retain an explicit positive lower comparison. -/
structure PacketSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (H : RateThreshold m) where
  mechanism : SourceMechanism C j
  value : ℂ → ℂ
  support : Function.support value ⊆ mechanism.region E sign
  cost : ℂ → ℝ
  costLower : ℝ
  costLower_positive : 0 < costLower
  cost_comparison : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → value z ≠ 0 →
    costLower * mechanism.baseline sign T z ≤ cost z
  cost_positive : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → value z ≠ 0 → 0 < cost z
  prefactor : ℝ
  prefactor_positive : 0 < prefactor
  precision : ℝ
  precision_positive : 0 < precision
  estimate : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re →
    ‖value z‖ ≤ prefactor * Real.exp (-precision * cost z)

/-- A background raw contributes at a point only through an actual
occurrence at that point. A child used on a preceding fringe keeps that
region even though its lift is the child's own lift.
Source: 03-separation.tex:91–147,1335–1343 and 04-calculus.tex:95–109,128–158. -/
def PacketTest.BackgroundDemandAt {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (S : PacketRequest m n k b)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  ∃ v ∈ S.domainUses, v.sign = sign ∧ v.backgroundNode = some l ∧ v.label = α ∧
    v.Owned ∧ z ∈ T.ownerRegion v.sign v.owner v.region

/-- Main and background raws keep their requested occurrences.
The current flag background is used on its own band.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,141–158. -/
def PacketTest.SourceDemandAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {C : PacketCore Tag F n b}
    (T : PacketTest F n b R) (a : PacketAtom C) (z : ℂ) : Prop :=
  match a with
  | .raw sign α => T.MainDemandAt R sign α z
  | .backgroundRaw l sign α => T.BackgroundDemandAt R l sign α z
  | _ => True

/-- The paid region of a source decomposition of an actual atom.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,456–489. -/
def PacketTest.sourceRegion {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {C : PacketCore Tag F n b}
    (T : PacketTest F n b R) (H : RateThreshold m) (sign : Bool) (j : Fin m)
    (a : PacketAtom C) : Set ℂ :=
  {z ∈ T.admittedRegion H sign j .band | T.SourceDemandAt a z}

/-- Background demands pass to a test whose owner regions contain the given ones.
See 03-separation.tex:115–147 and 04-calculus.tex:95–109,141–158. -/
theorem PacketTest.backgroundDemandAt_mono {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' S : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (h : U.BackgroundDemandAt S l sign α z) : T.BackgroundDemandAt S l sign α z := by
  unfold PacketTest.BackgroundDemandAt at h ⊢
  obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := h
  exact ⟨v, hv, hs, hb, hl, ho, hown _ _ _ hz⟩

/-- Source demands pass to a test of the same request with larger owner regions.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:95–109. -/
theorem PacketTest.sourceDemandAt_mono {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {C : PacketCore Tag F n b}
    {T U : PacketTest F n b R}
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {a : PacketAtom C} {z : ℂ} (h : U.SourceDemandAt a z) : T.SourceDemandAt a z := by
  cases a with
  | raw sign α => exact PacketTest.mainDemandAt_mono hown h
  | backgroundRaw l sign α => exact PacketTest.backgroundDemandAt_mono hown h
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

/-- Source regions pass to a test of the same request with larger owner regions, an earlier
anchor and a weaker threshold.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:95–109. -/
theorem PacketTest.sourceRegion_mono {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {C : PacketCore Tag F n b}
    {T U : PacketTest F n b R} {H H' : RateThreshold m} {sign : Bool} {j : Fin m}
    {a : PacketAtom C}
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    (hstart : T.workingAnchor ≤ U.workingAnchor)
    (hready : ∀ u, H'.Ready U.path u → H.Ready T.path u) :
    U.sourceRegion H' sign j a ⊆ T.sourceRegion H sign j a :=
  fun _ hz => ⟨PacketTest.admittedRegion_mono (hown _ _ _) (sub_le_sub_right hstart _) hready hz.1,
    PacketTest.sourceDemandAt_mono hown hz.2⟩

/-- The sign and the complete prefix, including its length, identify
the transition to which a finite budget belongs.
Source: 03-separation.tex:132–147 and 04-calculus.tex:280–304. -/
def TransitionRequest.Matches {m : ℕ} (t : TransitionRequest m) (sign : Bool)
    (j : Fin m) (α : Space j.val) : Prop :=
  t.sign = sign ∧ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) = ⟨j.castSucc, α⟩

/-- The nonzero background prefix is requested through its own fringe
and the budget is for that exact transition.
Source: 03-separation.tex:132–147 and 04-calculus.tex:101–109,141–158,280–304. -/
def RequestedBackgroundTransition {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : TransitionRequest m) : Prop :=
  t.Matches sign j α ∧ ∃ v ∈ R.domainUses, v.sign = sign ∧ v.backgroundNode = some l ∧
    v.label = ⟨j.castSucc, α⟩ ∧ v.owner = j ∧ (v.region = .band ∨ v.region = .fringe)

/-- A defect is the finite sum of these supported terms; for the first band
it is zero. Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
structure SourceDecomposition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m) where
  count : ℕ
  source : Fin count → PacketSource E sign j H
  /-- Use the open atom domain on the ready band, including its side.
  Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:46–77,101–127. -/
  atom_domain : T.sourceRegion H sign j a ⊆ a.domain E
  /-- The supported sum represents the defect on that same interval.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,356–402. -/
  exact_sum : ∀ z ∈ T.sourceRegion H sign j a,
    liftedDefect (a.evaluation E) word direction z = ∑ q, (source q).value z
  root_count : j.val = 0 → count = 0

/-- One finite truncation and all differentiated remainder estimates, with a
common cutoff and prefactor over the controlled family. The cutoff is deeper
than the requested remainder budget, and its exact finite terms determine the
local formula, including the differentiated exponential factors.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,291–304,1018–1030. -/
structure UniformTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m)
    (H : RateThreshold m) (K : ℝ) where
  truncation : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget
  /-- Every retained child exponent is below `max 0 budget + 1`. A deeper cut of the source is brought
  to this one by enlarging the side weight for this budget once its finitely many outer labels are
  known, which bounds their losses by a fixed fraction of the rate; deeper inputs are requested
  at larger budgets. Source: 03-separation.tex:46–54,132–147 and 04-calculus.tex:291–306. -/
  truncation_terms : ∀ a ∈ truncation.terms, a < max 0 t.budget + 1
  /-- All retained terms use the same ready owning fringe.
  Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,101–109,141–158. -/
  evaluation : ∀ i, FormulaEvaluation (E i)
    (PacketFormula.transition t.sign t.band t.prefixValues truncation.terms.toList)
      ((A.test i).admittedRegion H t.sign t.band .fringe)
  /-- The differentiated estimate uses that same interval.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:46–77,101–109. -/
  estimate : ∀ i word, word ∈ R.derivatives → ∀ z,
    z ∈ ((A.test i).admittedRegion H t.sign t.band .fringe) →
      ‖(evaluation i).jet word z‖ ≤ K * Real.exp
        (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- A background source or transition requires an occurrence with a
valid owner. Source: 04-calculus.tex:95–109,128–133,141–158,1068–1076. -/
def RequestedBackgroundLabel {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m) : Prop :=
  ∃ u ∈ R.domainUses, u.sign = sign ∧ u.backgroundNode = some l ∧
    u.label = ⟨j.castSucc, α⟩ ∧ u.Owned

/-- A certified safe column includes the exceptional entering-collar windows.
The location is individual to a family member, and works simultaneously for
all labels and derivatives in the finite request.
Source: 03-separation.tex:149–172. -/
structure SafeColumn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  (E : PacketEvaluation C T) (H : RateThreshold m) (K u : ℝ)
    (backstep : ℝ := R.backstep) (collarWindowConstant : ℝ := R.collarWindowConstant) : Prop where
  /-- On the chosen column each requested occurrence has the improved growth bound.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  growth : ∀ sign (j : Fin m) (α : Space j.val),
    ∀ word ∈ R.derivatives, ∀ z, z ∈ (T.geometry.room sign j).belowSide → z.re = u →
      (T.workingAnchor - backstep ≤ z.re ∧ H.Ready T.path z.re) →
      T.MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re
  /-- The same improvement holds in the entering collar when the exceptional term requires it.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  entering : ∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val),
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
      T.path.enteringExceptional j →
    ∀ word ∈ R.derivatives, ∀ z,
      z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ (T.geometry.room sign j).domain →
      (T.workingAnchor - backstep ≤ z.re ∧ H.Ready T.path z.re) →
      T.MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      |T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
        T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re

  /-- A safe column improves the estimate where this occurrence is used.
  Source: 03-separation.tex:149–172 and 04-calculus.tex:95–109,141–158. -/
  background_growth : ∀ sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel R sign j α l → ∀ word ∈ R.derivatives, ∀ z,
      z ∈ (T.geometry.room sign j).belowSide → z.re = u →
      (T.workingAnchor - backstep ≤ z.re ∧ H.Ready T.path z.re) →
      T.BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re
  /-- A safe column improves the estimate where this occurrence is used.
  Source: 03-separation.tex:149–172 and 04-calculus.tex:95–109,141–158. -/
  background_entering : ∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val) l,
    RequestedBackgroundLabel R sign j α l →
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
      T.path.enteringExceptional j → ∀ word ∈ R.derivatives, ∀ z,
      z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ (T.geometry.room sign j).domain →
      (T.workingAnchor - backstep ≤ z.re ∧ H.Ready T.path z.re) →
      T.BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
      |T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
        T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
      logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re

/-- The finite collection of relevant raw labels or current backgrounds.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:95–109. -/
def RequestedSourceObject {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (R : PacketRequest m n k b)
    (sign : Bool) (j : Fin m) (a : PacketAtom C) : Prop :=
  (∃ α : Space j.val, a = .raw sign ⟨j.castSucc, α⟩ ∧
    R.RequestedMainLabel sign ⟨j.castSucc, α⟩) ∨
  (∃ l, a = .background sign j l) ∨
  (∃ l α, a = .backgroundRaw l sign ⟨j.castSucc, α⟩ ∧
    RequestedBackgroundLabel R sign j α l)

/-- Uniform finite-request estimates on the complete forward bands. Raw
growth holds on the band proper, at or below its side; the room above the
side is only used for the retained buffer.
Source: 03-separation.tex:91–205; 04-calculus.tex:90–158. -/
structure UniformPacketBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- One comparison list before the members covers every requested use,
  including the backward segment. Source: 03-separation.tex:91–112,1335–1354
  and 04-calculus.tex:46–77. -/
  coverage : ∀ i (z : ℂ), (A.test i).InWindow threshold z.re →
    (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z
  comparisons_diverge : ∀ i e, e ∈ threshold.comparisons →
    Tendsto (e.1.eval (A.test i).path) atTop atTop
  /-- Bound the requested jet on the part of its band where the label occurs.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  raw_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).mainRegion R threshold sign j α,
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re +
          constant * (A.test i).path.enteringExceptional j
  /-- The side bound applies where the occurrence lies in its owning fringe.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  side_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    ∀ word ∈ R.derivatives, ∀ z ∈ (A.test i).admittedRegion threshold sign j .fringe,
      (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re
  /-- Read the background coefficient at its actual occurrence.
  Source: 03-separation.tex:115–172 and 04-calculus.tex:95–109,141–158. -/
  background_raw_growth : ∀ i sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel R sign j α l → ∀ word ∈ R.derivatives, ∀ z,
    z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow threshold z.re →
    (A.test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re +
          constant * (A.test i).path.enteringExceptional j
  /-- Read the background coefficient at its actual occurrence.
  Source: 03-separation.tex:115–172 and 04-calculus.tex:95–109,141–158. -/
  background_raw_side : ∀ i sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel R sign j α l → ∀ word ∈ R.derivatives, ∀ z,
    z ∈ ((A.test i).geometry.room sign j).fringe → (A.test i).InWindow threshold z.re →
    (A.test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re
  /-- The current band backgrounds are bounded with all requested independent
  jets on the band proper. Initial backgrounds are ordinary coordinates or
  regular analytic functions of them, with no dependence on discarded free
  inputs (04-calculus.tex:95–100); backgrounds keep controlled real jets and
  complex Taylor realizations (04-calculus.tex:154); positive expressions have
  every fixed ordinary derivative bounded throughout the usable bands and their
  mixed free derivatives tend to zero (04-calculus.tex:198–202;
  05-elimination.tex:125–126). The bound is one constant for the family, as all
  assertions for a fixed finite request are uniform on controlled families
  (04-calculus.tex:59–62,229–231). -/
  background_jets : ∃ K : ℝ, ∀ i sign (j : Fin m) l, ∀ word ∈ R.derivatives, ∀ z,
    z ∈ ((A.test i).geometry.room sign j).belowSide → threshold.Ready (A.test i).path z.re →
      ‖((E i).background sign j l).jet word z‖ ≤ K
  /-- Every ready interval of the request's safe length after the common start of
  the rooms contains a safe column. Columns are asked only where the bands are: the
  source asks for them in every fixed-length interval far along the path
  (02-flags.tex:852–858; 03-separation.tex:149–172), and no room meets a column at
  or before the common start. -/
  safe_columns : ∀ i a, (A.test i).geometry.commonStart < a →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), threshold.Ready (A.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), SafeColumn (E i) threshold constant u
  transition : ∀ t ∈ R.transitions, UniformTransition A E t threshold constant
  joinPrecision : ℝ
  joinPrecision_positive : 0 < joinPrecision
  fringePrecision : ℝ
  fringePrecision_positive : 0 < fringePrecision
  background_join : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l z,
    z ∈ ((A.test i).geometry.room sign j).collar → threshold.Ready (A.test i).path z.re →
      ‖((E i).background sign j l).jet [] z -
        ((E i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      constant * Real.exp (-joinPrecision * (A.test i).path.joinCost j z.re)
  background_fringe : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l z,
    z ∈ ((A.test i).geometry.room sign j).fringe → threshold.Ready (A.test i).path z.re →
      ‖((E i).background sign j l).jet [] z -
        ((E i).background sign ⟨j.val + 1, h⟩ l).jet [] z‖ ≤
      constant * Real.exp (-fringePrecision *
        (((A.test i).geometry.determination sign j).scale j z).re)
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  sources : ∀ i sign (j : Fin m) a, RequestedSourceObject R sign j a →
    ∀ word ∈ R.derivatives, ∀ direction,
      SourceDecomposition (E i) sign j a word direction threshold
  source_count : ∀ i sign j a ha word hw direction,
    (sources i sign j a ha word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j a ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j a ha word hw direction).source q).precision
  source_prefactor : ∀ i sign j a ha word hw direction q,
    ((sources i sign j a ha word hw direction).source q).prefactor ≤ constant
  source_cost_lower : ∀ i sign j a ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j a ha word hw direction).source q).costLower

/-- A later finite request with the same numerical and order controls. It may
add labels, uses, derivative words and transitions, shrink the ordinary room
and raise the minimum side weight. Growth constants of the old labels and
words survive such an extension: deeper transitions, further words and a
narrower fringe only restrict estimates already proved. Source:
03-separation.tex:93–103,140–141; 04-calculus.tex:288–304. -/
structure PacketRequest.GrowthExtension {m n k : ℕ} {b : Space n}
    (L R : PacketRequest m n k b) : Prop where
  refines : L.Refines R
  retainedJoins : R.retainedJoins = L.retainedJoins
  derivatives : L.derivatives ⊆ R.derivatives
  maximumJoinEpsilon : R.maximumJoinEpsilon = L.maximumJoinEpsilon
  normalizations : R.normalizations = L.normalizations
  jetOrder : R.jetOrder = L.jetOrder
  taylorOrder : R.taylorOrder = L.taylorOrder
  backstep : R.backstep = L.backstep
  angularBufferPowers : R.angularBufferPowers = L.angularBufferPowers
  safeIntervalLength : R.safeIntervalLength = L.safeIntervalLength
  collarWindowConstant : R.collarWindowConstant = L.collarWindowConstant

/-- Raise only the minimum side weight of a finite request. -/
def PacketRequest.raiseSideWeight {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (W : ℝ) : PacketRequest m n k b :=
  { R with
    minimumSideWeight := max R.minimumSideWeight W
    minimumSideWeight_positive := lt_max_of_lt_left R.minimumSideWeight_positive }

/-- Growth of the raw labels and requested background raws of a finite
request `L`, for the derivative words of `L`, at one constant `K` and one
threshold `H`. Only the labels, uses and words of `L` enter; the family may
carry a larger request. Source: 03-separation.tex:93–103;
04-calculus.tex:288–304. -/
structure PacketLabelGrowthAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : PacketRequest m n k b) (H : RateThreshold m) (K : ℝ) : Prop where
  /-- Bound the requested jet on the part of its band where the label occurs.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  raw_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    ∀ word ∈ L.derivatives, ∀ z ∈ (A.test i).mainRegion L H sign j α,
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A.test i).geometry.determination sign j).scale j z).re +
          K * (A.test i).path.enteringExceptional j
  /-- The side bound applies where the occurrence lies in its owning fringe.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  side_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    ∀ word ∈ L.derivatives, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
      (A.test i).MainDemandAt L sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A.test i).geometry.determination sign j).scale j z).re
  /-- Read the background coefficient at its actual occurrence.
  Source: 03-separation.tex:115–172 and 04-calculus.tex:95–109,141–158. -/
  background_raw_growth : ∀ i sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel L sign j α l → ∀ word ∈ L.derivatives, ∀ z,
    z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow H z.re →
    (A.test i).BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A.test i).geometry.determination sign j).scale j z).re +
          K * (A.test i).path.enteringExceptional j
  /-- Read the background coefficient at its actual occurrence.
  Source: 03-separation.tex:115–172 and 04-calculus.tex:95–109,141–158. -/
  background_raw_side : ∀ i sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel L sign j α l → ∀ word ∈ L.derivatives, ∀ z,
    z ∈ ((A.test i).geometry.room sign j).fringe → (A.test i).InWindow H z.re →
    (A.test i).BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A.test i).geometry.determination sign j).scale j z).re

/-- Request-level growth of the labels of `L` on a controlled family, beyond
a numerical threshold built from the family's own comparison expressions.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
def PacketLabelGrowth {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : PacketRequest m n k b) (K : ℝ) : Prop :=
  ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    PacketLabelGrowthAt A E L H K

/-- Family-level bounds give request-level growth of every smaller request at
their own growth constant. Each demanded occurrence of the smaller request is
an occurrence of the larger one, with the same owner, region and time, since
`Refines` keeps the labels and the domain uses.
Source: 03-separation.tex:91–112,149–172; 04-calculus.tex:95–109,141–158,288–304. -/
theorem PacketLabelGrowth.of_uniformBounds {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R L : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (hL : L.Refines R) : PacketLabelGrowth A E L B.constant := by
  have huse : ∀ {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m},
      RequestedBackgroundLabel L sign j α l → RequestedBackgroundLabel R sign j α l := by
    intro sign j α l h
    rcases h with ⟨u, hu, hs, hb, hl⟩
    exact ⟨u, hL.2.2.2.1 u hu, hs, hb, hl⟩
  have hmain : ∀ {i : ι} {sign : Bool} {α : PacketLabel m} {z : ℂ},
      (A.test i).MainDemandAt L sign α z → (A.test i).MainDemandAt R sign α z := by
    intro i sign α z h
    rcases h with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
    · exact Or.inl ⟨j, p, hα, hL.1 hl, hz⟩
    · exact Or.inr ⟨v, hL.2.2.2.1 v hv, hrest⟩
  have hback : ∀ {i : ι} {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ},
      (A.test i).BackgroundDemandAt L l sign α z →
        (A.test i).BackgroundDemandAt R l sign α z := by
    intro i l sign α z h
    rcases h with ⟨v, hv, hrest⟩
    exact ⟨v, hL.2.2.2.1 v hv, hrest⟩
  refine ⟨B.threshold, B.threshold_expressions, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α word hw z hz
    exact B.raw_growth i sign j α word (hL.2.2.1 hw) z ⟨hz.1, hmain hz.2⟩
  · intro i sign j α word hw z hz hd
    exact B.side_growth i sign j α word (hL.2.2.1 hw) z hz (hmain hd)
  · intro i sign j α l hl word hw z hz hwin hd
    exact B.background_raw_growth i sign j α l (huse hl) word (hL.2.2.1 hw) z hz hwin
      (hback hd)
  · intro i sign j α l hl word hw z hz hwin hd
    exact B.background_raw_side i sign j α l (huse hl) word (hL.2.2.1 hw) z hz hwin
      (hback hd)

end Hilbert16.Blueprint
