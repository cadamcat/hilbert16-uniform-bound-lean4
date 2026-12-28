import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.OwningSymbols.Working
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Quantitative packet tails on a finite demand

A tail beginning at band `p` is a fixed atlas whose band-`p` zero-prefix raw is
a given band function. Its estimates concern one finite demand `S` (labels,
domain uses, transitions and derivative words), but are made along any
controlled family of a larger request carrying the packet's differentiated
bounds. Several tails can therefore be estimated along one family, as in the
finite products and inverses of the derivative calculus. Raw growth holds on
the band at or below its side, and safe columns are those of simultaneous with those of the packet factors.
Source: 03-separation.tex:91–205; 04-calculus.tex:90–158,245–313,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A differentiated tail transition with the words of the demand `S`. Every
retained child is represented at the lift of its own evaluation, as the atoms of
a packet transition formula are. Source: 04-calculus.tex:315–402. -/
structure TailTransitionOn (S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : ∀ i, TailEvalOn S V (E i))
    (t : TransitionRequest m) (H : RateThreshold m) (K : ℝ) where
  truncation : PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget
  /-- Every retained child is below `max 0 budget + 1`, so the retained children are
  among those of the source truncation, which a request fixes before the family. -/
  truncation_terms : ∀ a ∈ truncation.terms, a < max 0 t.budget + 1
  remainder : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ
  /-- The same ready fringe supplies all retained terms.
  Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,101–109,356–402. -/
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
  /-- The estimate holds on that same interval.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:46–77,101–109. -/
  estimate : ∀ i word, word ∈ S.derivatives → ∀ z,
    z ∈ (((A.test i).onTail S (L i).room).admittedRegion H t.sign t.band .fringe) →
      ‖remainder i word z‖ ≤ K * Real.exp
        (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- Uniform label bounds of a tail on the finite demand `S`, along a family with
the packet's differentiated bounds `B`: everything except the transitions.
The finite demand sets the paid window. Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–402. -/
structure TailLabelBoundsOn (S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (L : ∀ i, TailEvalOn S V (E i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The common flag comparison must hold on S's own forward interval.
  Source: 02-flags.tex:470–487 and 04-calculus.tex:46–57,766–786. -/
  cap_control : FamilyCapControl (fun i => (A.test i).onTail S (L i).room)
  /-- One threshold covers all tail uses on the interval prescribed by S.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,356–402. -/
  coverage : ∀ i sign α (z : ℂ), ((A.test i).onTail S (L i).room).InWindow threshold z.re →
    (A.test i).MainDemandAt S sign α z → z ∈ (L i).domain sign α
  threshold_base : ∀ e ∈ B.threshold.comparisons, e ∈ threshold.comparisons
  /-- The estimate uses the time cut of this finite tail demand.
  Source: 03-separation.tex:91–112,149–172 and 04-calculus.tex:46–77. -/
  growth : ∀ i sign (j : Fin m) α, ∀ word ∈ S.derivatives,
    ∀ z ∈ ((A.test i).onTail S (L i).room).mainRegion S threshold sign j α,
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re +
          constant * (A.test i).path.enteringExceptional j
  /-- The estimate uses the time cut of this finite tail demand.
  Source: 03-separation.tex:91–112,149–172 and 04-calculus.tex:46–77. -/
  side_growth : ∀ i sign (j : Fin m) α, ∀ word ∈ S.derivatives,
    ∀ z ∈ ((A.test i).onTail S (L i).room).admittedRegion threshold sign j .fringe,
    (A.test i).MainDemandAt S sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re
  /-- All factors use the same selected column and entering collar.
  Source: 03-separation.tex:149–172 and 04-calculus.tex:46–77,245–313. -/
  safe_columns : ∀ i u, SafeColumn (E i) B.threshold B.constant u →
    TailColumnBound (L i) threshold constant u
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  /-- Decompose the differentiated defect wherever the tail label is requested, including an
  owned use.
  See 03-separation.tex:174–205 and 04-calculus.tex:101–109,407–429. -/
  sources : ∀ i sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ S.derivatives, ∀ direction,
      TailSourcesOn (L i) sign j α word direction threshold
  source_count : ∀ i sign j α ha word hw direction,
    (sources i sign j α ha word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j α ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j α ha word hw direction).source q).precision
  source_prefactor : ∀ i sign j α ha word hw direction q,
    ((sources i sign j α ha word hw direction).source q).prefactor ≤ constant
  source_cost : ∀ i sign j α ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j α ha word hw direction).source q).costLower
  /-- A common finite factor for the logarithmic losses of the fixed formulas.
  Source: 04-calculus.tex:407–415,435–448. -/
  lossFactor : ℝ
  lossFactor_nonnegative : 0 ≤ lossFactor
  /-- A common additive logarithmic loss for the fixed formulas.
  Source: 03-separation.tex:93–103; 04-calculus.tex:407–415,435–448. -/
  lossOffset : ℝ
  lossOffset_nonnegative : 0 ≤ lossOffset
  /-- Tail factors are loss-controlled wherever the packet's factors are: a tail
  function is a local formula in the packet's functions and current scales.
  At this point the hypotheses supply all numerical estimates.
  Source: 04-calculus.tex:407–415,455–489. -/
  losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ i sign (j : Fin m) z cost,
    z ∈ ((A.test i).geometry.room sign j).domain →
    NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData
      eta c i sign j z cost →
    (∀ sign' (j' l : Fin m), j' ≤ l →
      z ∈ ((A.test i).geometry.room sign' j').domain →
      |(((A.test i).geometry.determination sign' j').scale l z).re| +
        logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤ eta * cost + c) →
    ∀ sign' α, (A.test i).MainLossDemandAt S sign' α z →
    ∀ word ∈ S.derivatives, z ∈ (L i).lossDomain sign' α →
      logPlusNorm (((L i).raw sign' α).jet word z) ≤
        lossFactor * (eta * cost + c) + lossOffset
  /-- Later-band tail factors have the same fixed factor and offset at every
  numerical loss level. Source: 03-separation.tex:197–202; 04-calculus.tex:425–429. -/
  join_losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ i (j : Fin m) (z : ℂ),
    JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + c) →
    ∀ sign (l : Fin m) (α : Space l.val), j < l →
    (A.test i).MainDemandAt S sign ⟨l.castSucc, α⟩ z →
    ∀ word ∈ S.derivatives, z ∈ ((A.test i).geometry.room sign l).domain →
    z ∈ (L i).domain sign ⟨l.castSucc, α⟩ →
      logPlusNorm (((L i).raw sign ⟨l.castSucc, α⟩).jet word z) ≤
        lossFactor * (eta * (A.test i).path.joinCost j z.re + c) + lossOffset

/-- Uniform bounds of a tail on the finite demand `S`: label bounds and the
differentiated transitions of the demand. The transitions have their own
threshold, built from the family's comparison expressions, and constant.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–402. -/
structure TailBoundsOn (S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (L : ∀ i, TailEvalOn S V (E i)) extends
    TailLabelBoundsOn S V A E B L where
  transitionThreshold : RateThreshold m
  transitionThreshold_expressions : ∀ e ∈ transitionThreshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  transitionConstant : ℝ
  transition : ∀ t ∈ S.transitions,
    TailTransitionOn S V A E L t transitionThreshold transitionConstant

/-- The individual estimates and simultaneous safe columns of a finite
collection are for the same tail evaluations.
Source: 03-separation.tex:91–112,149–172; 04-calculus.tex:46–77,101–104,291–312. -/
structure JointTailBoundsOn (S : PacketRequest m n k b)
    {C : PacketCore Tag F n b} {ι : Type}
    (A : ControlledPacketTests F b S ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    {σ : Type} [Finite σ] (demand : σ → PacketRequest m n k b) (V : σ → PacketAtlas Tag F n b)
    (L : ∀ t i, TailEvalOn (demand t) (V t) (E i)) extends JointTailSafeColumnsOn S A E demand V L where
  tail : ∀ t, TailBoundsOn (demand t) (V t) A E B (L t)

/-- A demand of a tail under the prefix `π` of band `p`: labels at or beyond band `p`,
transitions at or beyond band `p` with a zero coordinate wherever `π` has one. Products
of tails under nonnegative prefixes keep it, and at the zero prefix it is `TailRequest p`.
Source: 04-calculus.tex:101–127,245–313,356–390. -/
def ZeroPrefixTailRequest (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) : Prop :=
  (∀ sign α, (sign, α) ∈ R.labels → p.val ≤ α.1.val) ∧
    (∀ t ∈ R.transitions, p ≤ t.band ∧
      ∀ (l : Fin t.band.val) (h : l.val < p.val), π ⟨l.val, h⟩ = 0 → t.prefixValues l = 0)

end Hilbert16.OwningSymbols

/-! Restrictions and conversions of the shared tail records. -/

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Cutting the room at the tail's backstep keeps the original side,
collar and fringe inequalities at every remaining point.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109. -/
theorem PacketTest.ownerRegion_onTail_subset {R S : PacketRequest m n k b}
    (T : PacketTest F n b R) (h : T.TailRoom S) (sign : Bool) (j : Fin m) (r : PacketRegion) :
    (T.onTail S h).ownerRegion sign j r ⊆ T.ownerRegion sign j r := by
  have sub : ((T.onTail S h).geometry.room sign j).domain ⊆
      (T.geometry.room sign j).domain :=
    fun _ hz => T.geometry.restrictStart_domain_subset _ h.angles hz
  cases r <;> exact fun _ hz => ⟨sub hz.1, hz.2⟩

/-- At a time strictly after the new cut, each original occurrence
lies in its own tail room. The sides and collar are unchanged.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109. -/
theorem PacketTest.mem_ownerRegion_onTail {R S : PacketRequest m n k b}
    (T : PacketTest F n b R) (h : T.TailRoom S) (s : Bool) (l : Fin m) (r : PacketRegion)
    {z : ℂ} (hcut : T.workingAnchor - S.backstep < z.re) (hm : z ∈ T.ownerRegion s l r) :
    z ∈ (T.onTail S h).ownerRegion s l r := by
  have mem (hmem : z ∈ (T.geometry.room s l).domain) :
      z ∈ ((T.onTail S h).geometry.room s l).domain := by
    change z ∈ ((T.geometry.restrictStart _ h.angles).room s l).domain
    rw [T.geometry.restrictStart_domain _ h.angles]
    exact ⟨hmem, hcut⟩
  cases r <;> exact ⟨mem hm.1, hm.2⟩

/-- At a point of a retained room, the common cut leaves every occurrence
at that point in its own room, including a use on another band.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109,356–402. -/
theorem PacketTest.mainDemandAt_onTail {R S L : PacketRequest m n k b}
    (T : PacketTest F n b R) (h : T.TailRoom S) {side sign : Bool} {j : Fin m}
    {α : PacketLabel m} {z : ℂ} (hz : z ∈ ((T.onTail S h).geometry.room side j).domain)
    (hd : T.MainDemandAt L sign α z) : (T.onTail S h).MainDemandAt L sign α z := by
  have hcut : T.workingAnchor - S.backstep < z.re :=
    ((T.geometry.restrictStart_domain _ h.angles side j).le hz).2
  have same := fun s l r => T.mem_ownerRegion_onTail h s l r hcut
  rcases hd with ⟨l, p, e, hl, hm⟩ | ⟨v, hv, hb, hs, he, ho, hm⟩
  · exact Or.inl ⟨l, p, e, hl, same _ _ _ hm⟩
  · exact Or.inr ⟨v, hv, hb, hs, he, ho, same _ _ _ hm⟩

theorem PrefixTailRequest.toZero {p : Fin m} {π : Space p.val} {R : PacketRequest m n k b}
    (h : PrefixTailRequest p π R) : Hilbert16.OwningSymbols.ZeroPrefixTailRequest p π R :=
  ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun l hl hz => ((h.2 t ht).2 l hl).trans hz⟩⟩

/-- A smaller demand uses a subset of the labels and uses and a shorter or equal
backward interval. Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:34–77. -/
def TailEvalOn.restrict {S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} (hl : S'.labels ⊆ S.labels)
    (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses) (hb : S'.backstep ≤ S.backstep)
    (L : TailEvalOn S V E) : TailEvalOn S' V E where
  room := {
    ordinary := L.room.ordinary.trans (sub_le_sub_left hb _)
    path := L.room.path.trans (sub_le_sub_left hb _)
    angles := L.room.angles.trans (sub_le_sub_left hb _) }
  coverageThreshold := L.coverageThreshold
  coverage_ready := L.coverage_ready
  domain := L.domain
  domain_open := L.domain_open
  raw := L.raw
  lift := L.lift
  terminal_lift := L.terminal_lift
  requested := fun sign j α h _ hz => L.requested sign j α (hl h)
    ⟨T.ownerRegion_onTail_mono hb _ _ _ hz.1, (sub_le_sub_left hb T.workingAnchor).trans hz.2.1, hz.2.2⟩
  domain_uses := fun u h hn ho _ hz => L.domain_uses u (hu u h) hn ho
    ⟨T.ownerRegion_onTail_mono hb _ _ _ hz.1, (sub_le_sub_left hb T.workingAnchor).trans hz.2.1, hz.2.2⟩

/-- Request-level growth restricts with the evaluations. -/
theorem TailLabelGrowth.restrict {L S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {Lev : ∀ i, TailEvalOn S V (E i)} (hl : S'.labels ⊆ S.labels)
    (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses) {K : ℝ}
    (hb : S'.backstep ≤ S.backstep) (h : TailLabelGrowth L S V A Lev K) :
    TailLabelGrowth L S' V A (fun i => (Lev i).restrict hl hu hb) K := by
  obtain ⟨H, hH, growth, side⟩ := h
  refine ⟨H, hH, ?_, ?_⟩
  · intro i sign j α w hw z hz
    exact growth i sign j α w hw z
      (PacketTest.mainRegion_mono ((A.test i).ownerRegion_onTail_mono hb)
        (sub_le_sub_left hb _) (fun _ h => h) hz)
  · intro i sign j α w hw z hz
    exact side i sign j α w hw z
      ⟨(A.test i).ownerRegion_onTail_mono hb sign j .fringe hz.1,
        (sub_le_sub_left hb (A.test i).workingAnchor).trans hz.2.1, hz.2.2⟩

end Hilbert16.Blueprint

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem ZeroPrefixTailRequest.toTailRequest {p : Fin m} {R : PacketRequest m n k b}
    (h : ZeroPrefixTailRequest p 0 R) : TailRequest p R :=
  ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun l hl => (h.2 t ht).2 l hl rfl⟩⟩

theorem TailRequest.toPrefix {p : Fin m} {R : PacketRequest m n k b} (h : TailRequest p R) :
    PrefixTailRequest p 0 R :=
  ⟨fun sign α hα => (h.1 sign α hα), fun t ht => ⟨(h.2 t ht).1, fun l hl => (h.2 t ht).2 l hl⟩⟩

open Classical in
/-- The requested part of a tail request: its labels with the two root labels, and
everything else of the request. A tail is evaluated and estimated there; its demand,
which a family must carry, may contain further finite demands.
Source: 04-calculus.tex:101–127,245–313. -/
def tailRequested (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with labels := R.labels ∪ {(true, ⟨p.castSucc, π⟩), (false, ⟨p.castSucc, π⟩)} }

theorem tailRequested_refines (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    R.Refines (tailRequested p π R) :=
  ⟨Finset.subset_union_left, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

theorem tailRequested_root (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b)
    (sign : Bool) : (sign, ⟨p.castSucc, π⟩) ∈ (tailRequested p π R).labels := by
  classical
  simp only [tailRequested]
  cases sign <;> simp

/-- The selected root labels remain available when continuing at the same prefix.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–127. -/
theorem tailRequested_heldDemandsKept (p : Fin m) (π : Space p.val)
    {R Q : PacketRequest m n k b} (kept : WordsItemsKept R Q) :
    WordsItemsKept (tailRequested p π R) (tailRequested p π Q) := by
  refine ⟨kept.1, ?_, kept.2.uses, kept.2.normalizations, ?_, kept.2.earlierTransitions⟩
  · intro j hj l mem touches
    rcases Finset.mem_union.mp mem with listed | root
    · exact Finset.mem_union_left _ (kept.2.labels j hj l listed touches)
    · exact Finset.mem_union_right _ root
  · intro j hj t mem before fresh
    exact Finset.mem_union_left _ (kept.2.transitions j hj t mem before fresh)

/-- At the zero prefix the requested part is the shared requested tail request. -/
theorem tailRequested_zero (p : Fin m) (R : PacketRequest m n k b) :
    tailRequested p 0 R = requestedTailRequest p R := rfl

/-- A quantitative tail of the band function `root` at the label `⟨p, π⟩`:
a fixed atlas whose raw there is `root`, whose exponents carry the prefix `π`
before band `p`, and, for each prefix tail request, a finite demand. The tail is
evaluated along every test of a request refining the demand, and has tail bounds
along every controlled family of such a request with the packet's
differentiated bounds. Source: 04-calculus.tex:101–127,356–402. -/
structure PacketTailCore (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) (root : Bool → LiftedFunction Tag (n + k)) where
  atlas : PacketAtlas Tag F n b
  root_eq : ∀ sign, atlas.raw sign ⟨p.castSucc, π⟩ = root sign
  prefix_support : ∀ sign ν, (atlas.tree.array sign).coeff ν ≠ 0 →
    ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩
  /-- Every non-terminal tail raw is a finite local formula in the packet's atoms, so
  that its germs are fixed by the retained determinations (coherence) and its jets by
  those of the atoms; terminal raws agree with their ordinary coefficients where those
  are defined (`terminal_identity`).
  Source: 04-calculus.tex:93–109,223–241,356–390. -/
  formula : ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (atlas.raw sign α) f
  demand : ∀ R : PacketRequest m n k b, PrefixTailRequest p π R → PacketRequest m n k b
  demand_refines : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    (tailRequested p π R).Refines (demand R hR)
  demand_guarded : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    TailUsesGuarded R → TailUsesGuarded (demand R hR)
  /-- The demand adds finite demands and orders only, as a loose preparation. -/
  demand_loose : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    RequestControlsLoose (demand R hR) R
  demand_raiseSideWeight : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : ℝ), demand (R.raiseSideWeight W) hR = (demand R hR).raiseSideWeight W
  /-- Every required transition is generated by a transition at
  the same band. Keeping that input entry keeps the generated entry.
  Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
  demand_transitions : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
    (hR : PrefixTailRequest p π R),
    TransitionOrigins L.transitions R.transitions
      (demand L hL).transitions (demand R hR).transitions
  demand_growthExtension : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
    (hR : PrefixTailRequest p π R), L.GrowthExtension R →
      (demand L hL).GrowthExtension (demand R hR)
  /-- The demand is monotone in the request: the demand of a later request refines the
  earlier one's (a preparation by the demand is monotone, the `prepare_refines` clause of a
  room-fit sidecar). Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,101–127. -/
  demand_mono : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
    (hR : PrefixTailRequest p π R), L.Refines R → (demand L hL).Refines (demand R hR)
  /-- The demand reads only the shape of the request: requests with the same labels, domain
  uses, transitions and words have demands with the same shape (its room cuts may differ).
  Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
  demand_sameShape : ∀ (L L' : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
    (hL' : PrefixTailRequest p π L'), L.SameGrowthShape L' → (demand L hL).SameGrowthShape (demand L' hL')
  /-- The demand fits item by item on lists of its own (`DemandItemFits`): the base
  terminal labels, requirements and base item domains that the demand of a later request adds are
  base domains of items the later request adds, and its room cuts are idle on a room inside those
  lists. The lists are chosen with the tail, before any request.
  Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
  demand_itemFits : ∃ X : ItemDomainLists m n b, ∀ (L R : PacketRequest m n k b)
    (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R), L.Refines R →
      DemandItemFits C X L R (demand L hL) (demand R hR)
  /-- The demand of an item-free request (`PacketRequest.ItemFree` over the two roots, `PacketRequest.rootPair`)
  adds only domains of one finite list of neighbourhoods of the germ point, chosen with the tail
  before any request (`DemandFloor`): the coefficient
  domains of the terminal labels it may use beyond the request, its new ordinary domain
  requirements and the domains the core lists for its new items. Its room cuts are idle on every
  room inside the request's room whose closure lies in that list. The request's labels are
  restricted to the tail's roots; the floor bounds any additional domains and room cuts introduced
  by its demand.
  Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
  demand_floor : ∃ Lst : List (Set (ComplexSpace n)),
    (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
    (∀ U ∈ Lst, IsOpen U) ∧
    ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E), E.ItemFree (PacketRequest.rootPair p π) →
      DemandFloor C Lst E (demand E hE)
  /-- Along every test of a request refining the demand, the tail is evaluated on
  the requested labels and uses (the demand may carry further finite demands for
  the factors of its construction). -/
  evaluate : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b), (demand R hR).Refines W →
    ∀ (T : PacketTest F n b W) (E : PacketEvaluation C T), TailEvalOn (tailRequested p π R) atlas E
  /-- Forgetting demands at an unchanged backstep preserves the evaluated domains.
  Source: 03-separation.tex:91–112, 04-calculus.tex:93–109,356–390. -/
  evaluate_weaken : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W W' : PacketRequest m n k b) (hW : (demand R hR).Refines W) (hW' : (demand R hR).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep)
    (T : PacketTest F n b W') (E : PacketEvaluation C T),
    (evaluate R hR W hW (T.weaken h) (E.weaken h)).domain = (evaluate R hR W' hW' T E).domain
  /-- Request-level growth constants of the tail labels. -/
  growth : PacketRequest m n k b → ℝ → ℝ
  growth_raiseSideWeight : ∀ (L : PacketRequest m n k b) (W K : ℝ),
    growth (L.raiseSideWeight W) K = growth L K
  /-- The growth constants read only the shape of the smaller request.
  Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
  growth_sameShape : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
    ∀ K, growth L K = growth L' K
  growthOfBase : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b) (hW : (demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (L : PacketRequest m n k b) (hL : PrefixTailRequest p π L) (K : ℝ), L.GrowthExtension R →
    PacketLabelGrowth A E (demand L hL) K →
      TailLabelGrowth L (tailRequested p π R) atlas A
        (fun a => evaluate R hR W hW (A.test a) (E a)) (growth L K)
  /-- The side weight that absorbs the tail's logarithmic losses. -/
  sideNeed : PacketRequest m n k b → ℝ → ℝ
  sideNeed_raiseSideWeight : ∀ (R : PacketRequest m n k b) (W K : ℝ),
    sideNeed (R.raiseSideWeight W) K = sideNeed R K
  /-- Along every controlled family of such a request with the packet's
  differentiated bounds, on which the demanded labels grow at `K`, and whose
  side weight pays `sideNeed`, the evaluations have tail bounds. -/
  bounds : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R), TailUsesGuarded R →
    ∀ (W : PacketRequest m n k b) (hW : (demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (demand R hR) K → sideNeed R K ≤ R.minimumSideWeight →
      Nonempty (TailBoundsOn (tailRequested p π R) atlas A E B
        (fun a => evaluate R hR W hW (A.test a) (E a)))

/-- The demands of a tail keep the jet and Taylor orders of the request, so that
the demands of the children of one band have a common order and a stable join.
Source: 04-calculus.tex:101–127,245–313. -/
def PacketTailCore.KeepsOrders {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π root) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    (T.demand R hR).jetOrder = R.jetOrder ∧ (T.demand R hR).taylorOrder = R.taylorOrder

/-- The tail of the owning symbol `D log W_i`, with nonnegative owning exponents.
Source: 04-calculus.tex:356–390. -/
structure SymbolTail (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) extends
    PacketTailCore C D i 0
      (fun sign => Hilbert16.PacketCalculus.owningDerivativeFunction C sign i slot) where
  nonneg : ∀ sign ν, (atlas.tree.array sign).coeff ν ≠ 0 → 0 ≤ exponentCoordinates m ν i
  /-- The zero prefix below the band is a branch of the tree (`OwningDerivativeSymbol.zero_reachable`).
  Source: 03-separation.tex:62–76; 04-calculus.tex:356–390. -/
  zero_reachable : ∀ sign (j : Fin m), j < i → (0 : ℝ) ∈ atlas.tree.children sign j 0
  keeps : toPacketTailCore.KeepsOrders

end Hilbert16.OwningSymbols
