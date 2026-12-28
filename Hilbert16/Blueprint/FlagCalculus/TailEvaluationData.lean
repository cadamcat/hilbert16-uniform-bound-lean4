import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Finite demands and actual evaluations of packet tails

The demanded tail labels and derivative words are separate from the ambient
packet test. Several fixed tail atlases can therefore be evaluated along one
original test with its own retained determinations.
Source: 03-separation.tex:91–205; 04-calculus.tex:93–127,239–241,315–402.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A local identity of independent-coordinate functions on a retained lift.
The target may be a smooth later-band function.
Source: 04-calculus.tex:95–109,356–390. -/
structure LocalPacketFormula (C : PacketCore Tag F n b)
    (g : LiftedFunction Tag (n + k)) (f : PacketFormula C) where
  local_formula : ∀ r x, x ∈ g.domain r →
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ g.domain r ∧
      (∀ a ∈ f.atoms, ∃ r' : a.function.Representative,
        a.function.tag r' = g.tag r ∧ W ⊆ a.function.domain r' ∧
          Set.EqOn (v a) (a.function.value r') W) ∧
      (∀ y ∈ W, f.RegularAt v y) ∧ Set.EqOn (g.value r) (f.eval v) W

/-- Only labels and transitions at or beyond the owning level are requested
from a tail. Its earlier coordinates are the fixed zero prefix. -/
def TailRequest (p : Fin m) (R : PacketRequest m n k b) : Prop :=
  (∀ sign α, (sign, α) ∈ R.labels → p.val ≤ α.1.val) ∧
    (∀ t ∈ R.transitions, p ≤ t.band ∧
      ∀ l : Fin t.band.val, l.val < p.val → t.prefixValues l = 0)

/-- The requested output labels of a tail, including both owning roots.
Additional labels introduced by preparation belong to the input demand, not
to the output obligations of a sum or product tail.
Source: 04-calculus.tex:95–127,245–313,356–390. -/
def requestedTailRequest (p : Fin m) (R : PacketRequest m n k b) :
    PacketRequest m n k b := by
  classical
  exact { R with labels := R.labels ∪ {(true, ⟨p.castSucc, 0⟩), (false, ⟨p.castSucc, 0⟩)} }

/-- A domain use of the kind a packet evaluation supplies: a label on its own
band's region, a child on its parent's owning fringe, or a terminal label.
Source: 03-separation.tex:106–109; 04-calculus.tex:93–109,141–158. -/
def TailUsesGuarded (R : PacketRequest m n k b) : Prop :=
  ∀ u ∈ R.domainUses, u.backgroundNode = none →
    u.owner.val = u.label.1.val ∨ (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨
      u.label.1.val = m

/-- A tail can choose its own backward allowance on the same path.
The ordinary and angular domains must actually include its start.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:34–77. -/
structure PacketTest.TailRoom {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (S : PacketRequest m n k b) : Prop where
  /-- Ordinary room from the new left endpoint. Source: 04-calculus.tex:34–57,766–786. -/
  ordinary : T.ordinary.start ≤ T.workingAnchor - S.backstep
  /-- The retained path covers this interval. Source: 02-flags.tex:288–295. -/
  path : T.path.start ≤ T.workingAnchor - S.backstep
  /-- The cut for the tail is no earlier than the original cut.
  Source: 03-separation.tex:91–120,1380–1392 and 04-calculus.tex:46–57. -/
  angles : T.geometry.commonStart ≤ T.workingAnchor - S.backstep

/-- Retain all the functions, lifts and working time. Cut the rooms on
the left at the backstep of the chosen tail request.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:34–77,766–786. -/
def PacketTest.onTail {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (S : PacketRequest m n k b) (h : T.TailRoom S) :
    PacketTest F n b { R with backstep := S.backstep, backstep_positive := S.backstep_positive } :=
  { T with
    geometry := T.geometry.restrictStart (T.workingAnchor - S.backstep) h.angles
    full_ordinary_range := fun _ _ _ hz _ =>
      T.room_ordinary_range (T.geometry.restrictStart_domain_subset _ h.angles hz)
    backstep_room := h.ordinary
    path_backstep := h.path
    geometry_backstep := rfl }

/-- Shortening the backward interval retains only occurrences already
present on the longer interval. The lateral sides have not moved.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109. -/
theorem PacketTest.ownerRegion_onTail_mono {R S S' : PacketRequest m n k b}
    (T : PacketTest F n b R) {h : T.TailRoom S} {h' : T.TailRoom S'}
    (hb : S'.backstep ≤ S.backstep) (sign : Bool) (j : Fin m) (r : PacketRegion) :
    (T.onTail S' h').ownerRegion sign j r ⊆ (T.onTail S h).ownerRegion sign j r := by
  have sub : ((T.onTail S' h').geometry.room sign j).domain ⊆
      ((T.onTail S h).geometry.room sign j).domain := by
    change ((T.geometry.restrictStart _ h'.angles).room sign j).domain ⊆
      ((T.geometry.restrictStart _ h.angles).room sign j).domain
    rw [T.geometry.restrictStart_domain _ h'.angles, T.geometry.restrictStart_domain _ h.angles]
    exact fun _ hz => ⟨hz.1, lt_of_le_of_lt (sub_le_sub_left hb _) hz.2⟩
  cases r <;> exact fun _ hz => ⟨sub hz.1, hz.2⟩

/-- Evaluation of a tail atlas along a test, for the labels and domain uses of
a finite demand `S`. Source: 04-calculus.tex:93–109,356–402. -/
structure TailEvalOn (S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) where
  /-- Availability is checked on this request's own backstep.
  Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:34–77. -/
  room : T.TailRoom S
  domain : Bool → PacketLabel m → Set ℂ
  /-- Tail atoms use open domains for their local smooth packet formulas.
  The openness is the standard open-domain convention for local smooth or analytic functions.
  Source: 03-separation.tex:67–76; 04-calculus.tex:95–100. -/
  domain_open : ∀ sign α, IsOpen (domain sign α)
  raw : ∀ sign α, LiftedEvaluation (V.raw sign α) (domain sign α) T.input
  lift : ∀ sign (j : Fin m) α, (raw sign ⟨j.castSucc, α⟩).lift = E.lift sign j
  /-- Terminal atoms of the tail retain the evaluation's terminal determination.
  Source: 04-calculus.tex:90–109,245–313,356–402. -/
  terminal_lift : ∀ sign (ν : Space m),
    (raw sign (PacketLabel.leaf m ν)).lift = E.terminalLift sign
  /-- The late comparisons for an individual path.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:34–42,73–77. -/
  coverageThreshold : RateThreshold m
  /-- A later start can be chosen on this very path.
  Source: 03-separation.tex:106–112 and 04-calculus.tex:73–77. -/
  coverage_ready : ∀ᶠ u in atTop, coverageThreshold.Ready T.path u
  /-- The active labels of this tail are covered on the actual test.
  Source: 03-separation.tex:91–119 and 04-calculus.tex:46–77,356–402. -/
  requested : ∀ sign (j : Fin m) α, (sign, ⟨j.castSucc, α⟩) ∈ S.labels →
    (T.onTail S room).admittedRegion coverageThreshold sign j .band ⊆ domain sign ⟨j.castSucc, α⟩
  /-- Tail uses keep the band's owner and the parent's owning fringe.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,356–402. -/
  domain_uses : ∀ u ∈ S.domainUses, u.backgroundNode = none →
    u.Owned →
    (T.onTail S room).admittedRegion coverageThreshold u.sign u.owner u.region ⊆ domain u.sign u.label

/-- A differentiated tail transition with the words of the demand `S`.
Each child retains its selected outer lift, while the parent and extracted
rate retain the current band's lift.
Source: 04-calculus.tex:101–109,315–402,1012–1073. -/
structure TailTransitionOn (S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : ∀ i, TailEvalOn S V (E i))
    (t : TransitionRequest m) (H : RateThreshold m) (K : ℝ) where
  truncation : PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget
  /-- The finite request fixes an upper ceiling for every retained child.
  Source: 04-calculus.tex:101–109,245–253,288–313,363–385. -/
  truncation_terms : ∀ a ∈ truncation.terms, a < max 0 t.budget + 1
  remainder : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ
  /-- All retained terms use the same ready owning fringe.
  Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,101–109,141–158. -/
  local_remainder : ∀ i z, z ∈ (((A.test i).onTail S (L i).room).admittedRegion H t.sign t.band .fringe) →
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
  estimate : ∀ i word, word ∈ S.derivatives → ∀ z,
    z ∈ (((A.test i).onTail S (L i).room).admittedRegion H t.sign t.band .fringe) →
      ‖remainder i word z‖ ≤ K * Real.exp
        (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- Tail defects as finite sums of supported packet sources.
Source: 04-calculus.tex:101–127,356–402. -/
structure TailSourcesOn {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (L : TailEvalOn S V E) (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m) where
  count : ℕ
  /-- The cutoff used by a tail term is evaluated along the retained input for this request.
  Source: 03-separation.tex:91–112,174–190 and 04-calculus.tex:93–100,115–122,407–415. -/
  cutoff : Fin count → ∀ c : C.Cutoff, Σ D : Set ℂ, LiftedEvaluation (C.cutoff c) D T.input
  /-- A term is supported at its local cutoff or on its selected join collar.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
  source : ∀ q : Fin count, PacketSource
    { E with cutoffDomain := fun c => (cutoff q c).1, cutoff := fun c => (cutoff q c).2 } sign j H
  /-- Use the open atom domain on the ready band, including its side.
  Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:46–77,101–127. -/
  domain : (T.onTail S L.room).mainRegion S H sign j α ⊆ L.domain sign ⟨j.castSucc, α⟩
  /-- The supported sum represents the defect on that same interval.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,356–402. -/
  exact_sum : ∀ z ∈ (T.onTail S L.room).mainRegion S H sign j α,
    liftedDefect (L.raw sign ⟨j.castSucc, α⟩) word direction z =
      ∑ q, (source q).value z
  root_count : j.val = 0 → count = 0

/-- The nonzero points of a tail source on the paid occurrence of its raw.
Source: 03-separation.tex:91–112,174–205 and 04-calculus.tex:407–452,456–465. -/
def TailSourcesOn.active {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {L : TailEvalOn S V E} {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : TailSourcesOn L sign j α word direction H) (q : Fin D.count) : Set ℂ :=
  {z ∈ (T.onTail S L.room).mainRegion S H sign j α | (D.source q).value z ≠ 0}

/-- Request-level growth of the tail labels and words of `L`, beyond a threshold
built from the family's own comparison expressions.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
def TailLabelGrowth (L S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {E : ∀ i, PacketEvaluation C (A.test i)}
    (Lev : ∀ i, TailEvalOn S V (E i)) (K : ℝ) : Prop :=
  ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    (∀ i sign (j : Fin m) α, ∀ word ∈ L.derivatives,
      ∀ z ∈ ((A.test i).onTail S (Lev i).room).mainRegion L H sign j α,
        logPlusNorm (((Lev i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          K * (((A.test i).geometry.determination sign j).scale j z).re +
            K * (A.test i).path.enteringExceptional j) ∧
    ∀ i sign (j : Fin m) α, ∀ word ∈ L.derivatives,
      ∀ z ∈ ((A.test i).onTail S (Lev i).room).admittedRegion H sign j .fringe,
        (A.test i).MainDemandAt L sign ⟨j.castSucc, α⟩ z →
        logPlusNorm (((Lev i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          K * (((A.test i).geometry.determination sign j).scale j z).re

/-- A tail request beginning at band `p` under the prefix `π`: labels at or
beyond band `p`, transitions at or beyond band `p` under the prefix `π`. With
`π = 0` this is `TailRequest p`. Source: 04-calculus.tex:101–127,356–390. -/
def PrefixTailRequest (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) : Prop :=
  (∀ sign α, (sign, α) ∈ R.labels → p.val ≤ α.1.val) ∧
    (∀ t ∈ R.transitions, p ≤ t.band ∧
      ∀ l : Fin t.band.val, (h : l.val < p.val) → t.prefixValues l = π ⟨l.val, h⟩)

end Hilbert16.Blueprint
