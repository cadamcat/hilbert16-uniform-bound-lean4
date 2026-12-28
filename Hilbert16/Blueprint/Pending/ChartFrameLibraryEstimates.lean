import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.NumericalColumn.CommonColumns
import Hilbert16.Blueprint.NumericalColumn.CrossLossEvent
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.NumericalRestriction
/-! # Joint estimates of the chart-frame library -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {Cr : RealFlagCoordinates F n b}

/-- The data of a packet in the chart frame of `E` that the frame library reads: packet data whose
plans have no comparisons and keep the join controls of the request, bounds and column certificates
on the controlled families of its planned requests, and label growth on families with the chart rooms
from a jet order and a side weight that its plans carry.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:34–42,90–158`. -/
structure ChartFrameMember (E : OneRateLayers.FlagChartExtension Cr) (hE : FlagChartRegular E)
    (core : PacketCore (OneRateLayers.FlagLift F) F n b) where
  data : PacketData core
  cutoff_values : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s
  comparisons : ∀ R : PacketRequest m n k b, (data.plan R).comparisons = []
  /-- A later request of a planned request whose ordinary room lies in the planned room and fits
  it there (`OrdinaryRoomFits` at the planned request with that room) is planned on that same room.
  For a chart dispersal this is `Hilbert16.OneRateLayers.ChartDispersal.plan_keeps`.
  Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77`. -/
  plan_keeps : ∀ R₀ R', LaterRequestExtension (data.plan R₀).working R' →
    R'.ordinary.larger ⊆ (data.plan R₀).working.ordinary.larger →
    OrdinaryRoomFits core ((data.plan R₀).working.withRoom R'.ordinary) R' →
    (data.plan R').working.ordinary = R'.ordinary
  /-- For such a request the plan adds no requirement that its room does not fit. For a chart
  dispersal this is `Hilbert16.OneRateLayers.ChartDispersal.plan_fits`.
  Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
  plan_fits : ∀ R₀ R', LaterRequestExtension (data.plan R₀).working R' →
    R'.ordinary.larger ⊆ (data.plan R₀).working.ordinary.larger →
    OrdinaryRoomFits core ((data.plan R₀).working.withRoom R'.ordinary) R' →
    OrdinaryRoomFits core ((data.plan R₀).working.withRoom R'.ordinary) (data.plan R').working
  /-- A chart plan adds no transition. A terminal label the plan adds, other than the
  label of a domain use the request already lists, is a window child, below the
  budget, of a transition of the request: on this core's tree at that transition's
  prefix, or on a background tree at the zero prefix. A terminal domain use the
  plan adds is such a child or a fixed use of every plan. A non-terminal addition
  (a zero-prefix band label, a transition parent, an own-band copy) carries no
  terminal coefficient domain.
  Source: `04-calculus.tex:34–39,147–158`; `03-separation.tex:91–112`. -/
  plan_items :
    ∀ R : PacketRequest m n k b,
      (∀ t ∈ (data.plan R).working.transitions, t ∈ R.transitions) ∧
      (∀ x ∈ (data.plan R).working.labels, x ∉ R.labels →
        x.2.1 = Fin.last m →
        (∀ u ∈ R.domainUses, (u.sign, u.label) ≠ x) →
        ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
          ((t.sign = x.1 ∧ a ∈ core.tree.children x.1 t.band t.prefixValues ∧
              x.2 = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m, a ∈ (core.backgroundAtlas l).tree.children x.1 j 0 ∧
              x.2 = PacketLabel.child j 0 a)) ∧
      (∀ u ∈ (data.plan R).working.domainUses, u ∉ R.domainUses →
        u.label.1 = Fin.last m →
        (∀ L, u ∈ (data.plan L).working.domainUses) ∨
        ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
          ((t.sign = u.sign ∧ a ∈ core.tree.children u.sign t.band t.prefixValues ∧
              u.label = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m, a ∈ (core.backgroundAtlas l).tree.children u.sign j 0 ∧
              u.label = PacketLabel.child j 0 a))
  plan_joinControls : ∀ R,
    (data.plan R).working.retainedJoins = R.retainedJoins ∧
    (∀ j ∈ R.retainedJoins,
      (data.plan R).working.maximumJoinEpsilon j = R.maximumJoinEpsilon j) ∧
    ∀ r ∈ (data.plan R).working.normalizations, r ∉ R.normalizations →
      ∀ j ∈ R.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0
  /-- The member's plan keeps all items already paid at the selected joins.
  Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
  plan_held : PreparationKeepsHeld core (fun R => (data.plan R).working)
  growthBound : PacketRequest m n k b → ℝ
  growthBound_sameShape : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
    growthBound R = growthBound R'
  growthJetOrder : ℕ
  growthJetOrder_le_plan : ∀ R : PacketRequest m n k b,
    growthJetOrder ≤ (data.plan R).working.jetOrder
  growthSideWeight : ℝ
  growthSideWeight_le_plan : ∀ R : PacketRequest m n k b,
    growthSideWeight ≤ (data.plan R).working.minimumSideWeight
  chart_bounds : ChartFrameFamilyBounds E hE core data.plan
  columnStructure : NumericalChartFrameColumnStructure E hE core data.plan
  coverageBox : Set (ComplexSpace n)
  plan_coverageBox : ∀ R, (data.plan R).working.ordinary.larger ⊆ coverageBox
  growth : ChartFrameLabelGrowth E hE core coverageBox growthJetOrder growthSideWeight growthBound

/-- At every band a chart plan uses only transitions in the input
request. The original entry itself witnesses its origin and refinement
of the second request puts that entry back in its plan.
Source: `03-separation.tex:91–112,132–147,1107–1115`,
`04-calculus.tex:101–158,291–313`. -/
theorem ChartFrameMember.preparationKeepsJoins
    {E : OneRateLayers.FlagChartExtension Cr} {hE : FlagChartRegular E}
    {core : PacketCore (OneRateLayers.FlagLift F) F n b} (M : ChartFrameMember E hE core) :
    PreparationKeepsJoins (fun R => (M.data.plan R).working) := by
  intro R
  obtain ⟨joins, eps, norm⟩ := M.plan_joinControls R
  exact ⟨joins, eps, norm, fun L t ht =>
    ⟨t, (M.plan_items L).1 t ht, rfl, (M.data.plan R).refines.2.2.2.2.2.2.1 t⟩⟩

/-- A chart-frame packet whose plans have no comparisons as a library member. -/
def ChartFramePacket.toMember {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model Cr} {word : List (Fin a)} {E : OneRateLayers.FlagChartExtension Cr}
    {V : Set (Space k)} (Q : ChartFramePacket A word E V)
    (hQ : ∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) (hE : FlagChartRegular E) :
    ChartFrameMember E hE Q.core where
  data := Q.data
  cutoff_values := Q.cutoff_values
  comparisons := hQ
  plan_keeps := Q.plan_keeps
  plan_fits := Q.plan_fits
  plan_items := Q.plan_items
  plan_joinControls := Q.plan_joinControls
  plan_held := Q.plan_held
  growthBound := Q.growthBound
  growthBound_sameShape := Q.growthBound_sameShape
  growthJetOrder := Q.growthJetOrder
  growthJetOrder_le_plan := Q.growthJetOrder_le_plan
  growthSideWeight := Q.growthSideWeight
  growthSideWeight_le_plan := Q.growthSideWeight_le_plan
  chart_bounds := Q.chart_bounds
  columnStructure := Q.columnStructure
  coverageBox := Q.coverageBox
  plan_coverageBox := Q.plan_coverageBox
  growth := Q.growth

/-- A core realized in a chart frame carries the data of a library member. -/
theorem ChartFrameRealized.nonempty_member {E : OneRateLayers.FlagChartExtension Cr}
    {V : Set (Space k)} {core : PacketCore (OneRateLayers.FlagLift F) F n b}
    (h : ChartFrameRealized E V core) (hE : FlagChartRegular E) :
    Nonempty (ChartFrameMember E hE core) := by
  obtain ⟨_, _, _, _, _, Q, rfl, hQ, -, -, -⟩ := h
  exact ⟨Q.toMember hQ hE⟩

namespace ChartFrameLibraryVerification

/-! ## Shared recipe abbreviations indexed by `Option (Option β)` -/

private abbrev memberSrc {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (o : Option β) : SeededFrameAtom Q₀.core :=
  chartFrameSource E Q₀.regular (Option.elim o (FrameAtom.context Q₀.core) Y)

private abbrev memberAtom {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (idx : Option (Option β)) : FrameAtom Q₀.core :=
  Option.elim idx (FrameAtom.context Q₀.core) (fun o => (memberSrc Q₀ Y o).toFrameAtom)

private abbrev memberRecipe {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (idx : Option (Option β)) :
    SeedRecipe (memberSrc Q₀ Y) prepare refines (memberAtom Q₀ Y idx) :=
  SeedRecipe.withContext (SeedRecipe.context (memberSrc Q₀ Y) prepare refines none)
    (fun o => SeedRecipe.base (memberSrc Q₀ Y) prepare refines o) idx

private theorem memberRooms {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {O : PacketRequest m n k b} {κ : Type} (A : ControlledPacketTests F b O κ)
    (idx : Option (Option β))
    (E_e : ∀ x : Fin (memberRecipe Q₀ Y prepare refines idx).sourceCount,
      ∀ i, PacketEvaluation
        (memberSrc Q₀ Y ((memberRecipe Q₀ Y prepare refines idx).source x)).core (A.test i))
    (hGood : ∀ x i,
      (memberSrc Q₀ Y ((memberRecipe Q₀ Y prepare refines idx).source x)).Good
        O (A.test i) (E_e x i)) :
    ∀ i, OneRateLayers.ChartTestRooms E (A.test i) := by
  cases idx with
  | none => exact fun i => (hGood ⟨0, Nat.zero_lt_one⟩ i).2
  | some _ => exact fun i => (hGood ⟨0, Nat.zero_lt_one⟩ i).2

/-- Read the growth of each chart member on its requested occurrences.
See 03-separation.tex:149–172 and 07-regular.tex:528–566,574–639. -/
private theorem memberGrowth {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (M : ∀ o : Option β,
      ChartFrameMember E Q₀.regular (Option.elim o (FrameAtom.context Q₀.core) Y).core)
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (hprepare : ∀ o R, ((M o).data.plan R).working.Refines (prepare R))
    {R' O : PacketRequest m n k b} (hPO : (prepare R').Refines O)
    (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} (A : ControlledPacketTests F b O κ)
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (hrm : ∀ i, OneRateLayers.ChartTestRooms E ((A.weaken hPO' rfl).test i))
    (hbg : ∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (Ev_e i))
    (covered : PacketFamilyCoverage (A.weaken hPO' rfl) Ev_e)
    (L : PacketRequest m n k b) (hL : L.Refines (R'.frameOverlay O)) :
    PacketLabelGrowth (A.weaken hPO' rfl) Ev_e L
      (Option.elim idx (M none).growthBound (fun o => (M o).growthBound) L) := by
  cases idx with
  | none =>
    have hWO : ((M none).data.plan R').working.Refines O := (hprepare none R').trans hPO
    exact (M none).growth (R'.frameOverlay O) κ (A.weaken hPO' rfl) Ev_e L
      (((M none).growthJetOrder_le_plan R').trans hWO.2.2.2.2.2.2.2.2.1)
      (((M none).growthSideWeight_le_plan R').trans hWO.2.2.2.2.1)
      (hWO.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((M none).plan_coverageBox R'))
      hrm hbg hL.growthDemand (.of_full hL.growthDemand covered)
  | some o =>
    have hWO : ((M o).data.plan R').working.Refines O := (hprepare o R').trans hPO
    exact (M o).growth (R'.frameOverlay O) κ (A.weaken hPO' rfl) Ev_e L
      (((M o).growthJetOrder_le_plan R').trans hWO.2.2.2.2.2.2.2.2.1)
      (((M o).growthSideWeight_le_plan R').trans hWO.2.2.2.2.1)
      (hWO.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((M o).plan_coverageBox R'))
      hrm hbg hL.growthDemand (.of_full hL.growthDemand covered)

/-! ## Step (vi): re-tagging cutoffs to the context's lifts (`cutoff_values`, `hcutoff`) -/

private def retagCutoffEval {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    (Ev : PacketEvaluation core T) (target : core.Cutoff → Tag) :
    PacketEvaluation core T :=
  { Ev with
    cutoff := fun c =>
      { lift := target c
        jet := (Ev.cutoff c).jet
        locally_represented := fun z hz => by
          obtain ⟨W, s, hW, hzW, _, hloc⟩ := (Ev.cutoff c).locally_represented z hz
          obtain ⟨r, hr_tag, hr_dom⟩ := htag c (target c)
          refine ⟨W, r, hW, hzW, hr_tag, fun w hw => ?_⟩
          obtain ⟨hw_dom, hw_jet⟩ := hloc w hw
          exact ⟨hr_dom s hw_dom, fun word => by rw [hw_jet word, hval c s r]⟩ } }

private theorem retagCutoffEval_atom_domain {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    (Ev : PacketEvaluation core T) (target : core.Cutoff → Tag) (a : PacketAtom core) :
    a.domain (retagCutoffEval hval htag Ev target) = a.domain Ev := by
  cases a <;> rfl

private theorem retagCutoffEval_atom_jet {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    (Ev : PacketEvaluation core T) (target : core.Cutoff → Tag) (a : PacketAtom core)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (a.evaluation (retagCutoffEval hval htag Ev target)).jet word z =
      (a.evaluation Ev).jet word z := by
  cases a <;> rfl

private theorem retagCutoffEval_region {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {j : Fin m}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    (Ev : PacketEvaluation core T) (target : core.Cutoff → Tag) (sign : Bool)
    (mech : SourceMechanism core j) :
    mech.region (retagCutoffEval hval htag Ev target) sign = mech.region Ev sign := by
  cases mech <;> rfl

private def retagFormulaEvaluation {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    {Ev : PacketEvaluation core T} {target : core.Cutoff → Tag}
    {f : PacketFormula core} {S : Set ℂ} (FE : FormulaEvaluation Ev f S) :
    FormulaEvaluation (retagCutoffEval hval htag Ev target) f S where
  atom_domains := fun a ha => by
    rw [retagCutoffEval_atom_domain hval htag Ev target a]
    exact FE.atom_domains a ha
  jet := FE.jet
  local_formula := fun z hz => by
    obtain ⟨W, v, hW, hzW, hreps, hreg, hjet⟩ := FE.local_formula z hz
    refine ⟨W, v, hW, hzW, ?_, hreg, hjet⟩
    intro a ha
    obtain ⟨s, hstag, hWdom, heq⟩ := hreps a ha
    cases a with
    | raw sign α => exact ⟨s, hstag, hWdom, heq⟩
    | backgroundRaw l sign α => exact ⟨s, hstag, hWdom, heq⟩
    | background sign j l => exact ⟨s, hstag, hWdom, heq⟩
    | logarithm sign j l => exact ⟨s, hstag, hWdom, heq⟩
    | cutoff c =>
      obtain ⟨r, hr_tag, hr_dom⟩ := htag c (target c)
      refine ⟨r, hr_tag, hWdom.trans (hr_dom s), ?_⟩
      intro x hx
      exact (heq hx).trans (congrFun (hval c s r) x)

private theorem retagSafeColumn {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    {Ev : PacketEvaluation core T} {target : core.Cutoff → Tag} {H : RateThreshold m} {K u : ℝ}
    (hc : SafeColumn Ev H K u) :
    SafeColumn (retagCutoffEval hval htag Ev target) H K u where
  growth := hc.growth
  entering := hc.entering
  background_growth := hc.background_growth
  background_entering := hc.background_entering

/-- Change the tags of the uniform bounds along the given identification.
Formal detail (no source line, bookkeeping). -/
private def retagUniformBounds {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    {Ev : ∀ i, PacketEvaluation core (A.test i)} (target : ι → core.Cutoff → Tag)
    (B : DifferentiatedPacketBounds A Ev) :
    UniformPacketBounds A (fun i => retagCutoffEval hval htag (Ev i) (target i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := B.coverage
  comparisons_diverge := B.comparisons_diverge
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := fun i a ha hready => by
    obtain ⟨u, hu, hc⟩ := B.safe_columns i a ha hready
    exact ⟨u, hu, retagSafeColumn hval htag hc⟩
  transition := fun t ht =>
    let old := B.transition t ht
    { truncation := old.truncation
      truncation_terms := old.truncation_terms
      evaluation := fun i => retagFormulaEvaluation hval htag (old.evaluation i)
      estimate := old.estimate }
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hword direction =>
    let old := B.sources i sign j a ha word hword direction
    { count := old.count
      source := fun q =>
        { mechanism := (old.source q).mechanism
          value := (old.source q).value
          support := fun z hz => by
            rw [retagCutoffEval_region hval htag (Ev i) (target i) sign (old.source q).mechanism]
            exact (old.source q).support hz
          cost := (old.source q).cost
          costLower := (old.source q).costLower
          costLower_positive := (old.source q).costLower_positive
          cost_comparison := (old.source q).cost_comparison
          cost_positive := (old.source q).cost_positive
          prefactor := (old.source q).prefactor
          prefactor_positive := (old.source q).prefactor_positive
          precision := (old.source q).precision
          precision_positive := (old.source q).precision_positive
          estimate := (old.source q).estimate }
      atom_domain := fun z hz => by
        rw [retagCutoffEval_atom_domain hval htag (Ev i) (target i) a]
        exact old.atom_domain hz
      exact_sum := fun z hz => by
        have hdef : liftedDefect (a.evaluation (retagCutoffEval hval htag (Ev i) (target i)))
            word direction z = liftedDefect (a.evaluation (Ev i)) word direction z := by
          cases direction with
          | independent j0 =>
            simp only [liftedDefect, retagCutoffEval_atom_jet]
          | path =>
            simp only [liftedDefect]
            have hfun : (a.evaluation (retagCutoffEval hval htag (Ev i) (target i))).jet word =
                (a.evaluation (Ev i)).jet word :=
              funext (retagCutoffEval_atom_jet hval htag (Ev i) (target i) a word)
            rw [hfun]
        exact hdef.trans (old.exact_sum z hz)
      root_count := old.root_count }
  source_count := B.source_count
  source_precision := B.source_precision
  source_prefactor := B.source_prefactor
  source_cost_lower := B.source_cost_lower

private def retagSourceIndex {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    {Ev : ∀ i, PacketEvaluation core (A.test i)} (target : ι → core.Cutoff → Tag)
    (B : DifferentiatedPacketBounds A Ev)
    (s : PacketSourceIndex (retagUniformBounds hval htag target B)) :
    PacketSourceIndex B.toUniformPacketBounds where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- Change the tags of the differentiated bounds along the same identification.
Formal detail (no source line, bookkeeping). -/
private def retagBounds {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    {Ev : ∀ i, PacketEvaluation core (A.test i)} (target : ι → core.Cutoff → Tag)
    (B : DifferentiatedPacketBounds A Ev) :
    DifferentiatedPacketBounds A (fun i => retagCutoffEval hval htag (Ev i) (target i)) where
  toUniformPacketBounds := retagUniformBounds hval htag target B
  fixedSourceLossData :=
    { normalization := fun i sign r hr =>
        retagFormulaEvaluation hval htag (B.normalization i sign r hr)
      joinWeight := B.joinWeight
      joinWeight_nonnegative := B.joinWeight_nonnegative
      joinReserve := B.joinReserve
      joinReserve_positive := B.joinReserve_positive
      joinReserve_lt_one := B.joinReserve_lt_one
      join_precision_room := fun s j hjoin =>
        B.join_precision_room (retagSourceIndex hval htag target B s) j hjoin }
  sourceLossEvent := fun eta heta => by
    obtain ⟨K₀, H₀, hfam, htail⟩ := B.sourceLossEvent eta heta
    refine ⟨K₀, H₀, hfam, fun K H hK hH => ?_⟩
    obtain ⟨hK0, hbounds⟩ := htail K H hK hH
    refine ⟨hK0, fun hbase => ?_⟩
    have hB := hbounds hbase
    exact
      { cost_large := fun s z hz hr =>
          hB.cost_large (retagSourceIndex hval htag target B s) z hz hr
        cutoff_raw_loss := fun s hj sign α w hw z hz hr hdem hd =>
          hB.cutoff_raw_loss (retagSourceIndex hval htag target B s) hj sign α w hw z hz hr hdem hd
        cutoff_background_raw_loss := fun s hj sign j α l hl w hw z hz hr hdem hd =>
          hB.cutoff_background_raw_loss (retagSourceIndex hval htag target B s)
            hj sign j α l hl w hw z hz hr hdem hd
        cutoff_background_loss := fun s hj l w hw z hz hr =>
          hB.cutoff_background_loss (retagSourceIndex hval htag target B s) hj l w hw z hz hr
        cutoff_rule_loss := fun s c r hr' hd hl cos hc hm w hw z hz hr =>
          hB.cutoff_rule_loss (retagSourceIndex hval htag target B s)
            c r hr' hd hl cos hc hm w hw z hz hr
        cutoff_normalization_loss := fun s hj r hr' hb w hw z hz hr =>
          hB.cutoff_normalization_loss (retagSourceIndex hval htag target B s)
            hj r hr' hb w hw z hz hr
        cutoff_scale_loss := fun s hj sign j l hjl z hz hr hrm =>
          hB.cutoff_scale_loss (retagSourceIndex hval htag target B s) hj sign j l hjl z hz hr hrm
        join_normalization_loss := fun s j hj r hr' hb w hw z hz hr hcol =>
          hB.join_normalization_loss (retagSourceIndex hval htag target B s)
            j hj r hr' hb w hw z hz hr hcol
        later_join_normalization_loss := fun s j hj r hr' hlt w hw z hz hr hd =>
          hB.later_join_normalization_loss (retagSourceIndex hval htag target B s)
            j hj r hr' hlt w hw z hz hr hd
        join_factor_loss := fun s j hj z hz hr =>
          hB.join_factor_loss (retagSourceIndex hval htag target B s) j hj z hz hr }
  background_transition := fun l sign j t ht hm =>
    let old := B.background_transition l sign j t ht hm
    { truncation := old.truncation
      cutoff_positive := old.cutoff_positive
      truncation_terms := old.truncation_terms
      evaluation := fun i => retagFormulaEvaluation hval htag (old.evaluation i)
      estimate := old.estimate
      zero_child := old.zero_child }
  background_label_transition := fun l sign j α t ht hα hreq =>
    let old := B.background_label_transition l sign j α t ht hα hreq
    { truncation := old.truncation
      truncation_terms := old.truncation_terms
      evaluation := fun i => retagFormulaEvaluation hval htag (old.evaluation i)
      estimate := old.estimate }
  differentiated_background_join := B.differentiated_background_join

private theorem retagCrossControl {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (hval : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s)
    (htag : ∀ c (t : Tag), ∃ r, (core.cutoff c).tag r = t ∧
      ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r)
    {Ev : ∀ i, PacketEvaluation core (A.test i)} (target : ι → core.Cutoff → Tag)
    (B : DifferentiatedPacketBounds A Ev)
    (hcc : NumericalChartFrameCrossControl A B) :
    NumericalChartFrameCrossControl A (retagBounds hval htag target B) := by
  obtain ⟨henter, ⟨kappa, c0, hkappa, hc0, hcut, hjoin⟩⟩ := hcc
  refine ⟨?_, ⟨kappa, c0, hkappa, hc0, hcut, hjoin⟩⟩
  intro epsilon heps
  obtain ⟨K₀, H₀, hH₀, htail⟩ := henter epsilon heps
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ?_⟩
  obtain ⟨hK0, hbounds⟩ := htail K H hK hH
  refine ⟨hK0, fun hbase => ?_⟩
  obtain ⟨h1, h2⟩ := hbounds hbase
  exact ⟨fun s hnone => h1 (retagSourceIndex hval htag target B s) hnone,
    fun s j₀ hsome => h2 (retagSourceIndex hval htag target B s) j₀ hsome⟩

private def seedEvalA {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (idx : Option (Option β))
    (E_e : ∀ x : Fin (memberRecipe Q₀ Y prepare refines idx).sourceCount,
      ∀ i, PacketEvaluation
        (memberSrc Q₀ Y ((memberRecipe Q₀ Y prepare refines idx).source x)).core (A.test i)) :
    ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i) :=
  match idx, E_e with
  | none, E_e => fun i => (E_e ⟨0, Nat.zero_lt_one⟩ i).weaken hPO'
  | some _, E_e => fun i => (E_e ⟨0, Nat.zero_lt_one⟩ i).weaken hPO'

private theorem seedEvalA_lift {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {R' O : PacketRequest m n k b} (hPO : (prepare R').Refines O)
    (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (E_e : ∀ x : Fin (memberRecipe Q₀ Y prepare refines idx).sourceCount,
      ∀ i, PacketEvaluation
        (memberSrc Q₀ Y ((memberRecipe Q₀ Y prepare refines idx).source x)).core (A.test i))
    (hE_e : ∀ x i sign j, (E_e x i).lift sign j = (E_ctx i).lift sign j)
    (i : κ) (sign : Bool) (j : Fin m) :
    (seedEvalA Q₀ Y prepare refines hPO' idx E_e i).lift sign j =
      ((memberRecipe Q₀ Y prepare refines idx).target R' O hPO (A.test i) (E_ctx i)
        (fun x => E_e x i) (fun x => hE_e x i)).lift sign j := by
  cases idx with
  | none => exact hE_e ⟨0, Nat.zero_lt_one⟩ i sign j
  | some _ => rfl

private theorem seedEvalA_cert {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} (Y : β → FrameAtom Q₀.core)
    (M : ∀ o : Option β,
      ChartFrameMember E Q₀.regular (Option.elim o (FrameAtom.context Q₀.core) Y).core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (hprepare : ∀ o R, ((M o).data.plan R).working.Refines (prepare R))
    {R' O : PacketRequest m n k b} (hPO : (prepare R').Refines O)
    (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} (A : ControlledPacketTests F b O κ)
    (idx : Option (Option β))
    (E_e : ∀ x : Fin (memberRecipe Q₀ Y prepare refines idx).sourceCount,
      ∀ i, PacketEvaluation
        (memberSrc Q₀ Y ((memberRecipe Q₀ Y prepare refines idx).source x)).core (A.test i))
    (hGood : ∀ x i,
      (memberSrc Q₀ Y ((memberRecipe Q₀ Y prepare refines idx).source x)).Good
        O (A.test i) (E_e x i)) :
    NumericalChartFrameColumnCertificate (A.weaken hPO' rfl)
      (seedEvalA Q₀ Y prepare refines hPO' idx E_e)
      (fun _ Ev' => ChartFrameBackgroundEvaluation E Q₀.regular Ev') := by
  have hrm := memberRooms Q₀ Y prepare refines A idx E_e hGood
  cases idx with
  | none =>
    have hWO : ((M none).data.plan R').working.Refines O := (hprepare none R').trans hPO
    have hQO := PacketRequest.frameOverlay_refines_right hWO
    have hPQ := PacketRequest.frameOverlay_mono_left O ((M none).data.plan R').refines
    have hcov : A.Covers ((M none).data.plan R').comparisons := by
      rw [(M none).comparisons R']; intro x hx; cases hx
    have hbg0 : ∀ i, ChartFrameBackgroundEvaluation E Q₀.regular
        ((E_e ⟨0, Nat.zero_lt_one⟩ i).weaken hQO) :=
      fun i => RequestBoundsRestriction.background_weaken hQO (hGood ⟨0, Nat.zero_lt_one⟩ i).1
    exact RequestBoundsRestriction.restrict_certificate A hPO' hPQ rfl rfl rfl rfl
      ((M none).columnStructure R' O hWO κ A hcov hrm _ hbg0) (fun _ _ h => RequestBoundsRestriction.background_weaken hPQ h)
  | some o =>
    have hWO : ((M o).data.plan R').working.Refines O := (hprepare o R').trans hPO
    have hQO := PacketRequest.frameOverlay_refines_right hWO
    have hPQ := PacketRequest.frameOverlay_mono_left O ((M o).data.plan R').refines
    have hcov : A.Covers ((M o).data.plan R').comparisons := by
      rw [(M o).comparisons R']; intro x hx; cases hx
    have hbg0 : ∀ i, ChartFrameBackgroundEvaluation E Q₀.regular
        ((E_e ⟨0, Nat.zero_lt_one⟩ i).weaken hQO) :=
      fun i => RequestBoundsRestriction.background_weaken hQO (hGood ⟨0, Nat.zero_lt_one⟩ i).1
    exact RequestBoundsRestriction.restrict_certificate A hPO' hPQ rfl rfl rfl rfl
      ((M o).columnStructure R' O hWO κ A hcov hrm _ hbg0) (fun _ _ h => RequestBoundsRestriction.background_weaken hPQ h)

private def retagMemberEval {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i)) :
    ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i) :=
  match idx, Ev_e with
  | none, Ev_e => fun i => retagCutoffEval Q₀.cutoff_values hcutoff (Ev_e i)
      (fun c => (((E_ctx i).weaken hPO').cutoff c).lift)
  | some _, Ev_e => Ev_e

private def retagMemberBounds {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (D_e : DifferentiatedPacketBounds (A.weaken hPO' rfl) Ev_e) :
    DifferentiatedPacketBounds (A.weaken hPO' rfl)
      (retagMemberEval Q₀ hcutoff Y hPO' E_ctx idx Ev_e) :=
  match idx, Ev_e, D_e with
  | none, _, D_e => retagBounds Q₀.cutoff_values hcutoff
      (fun i c => (((E_ctx i).weaken hPO').cutoff c).lift) D_e
  | some _, _, D_e => D_e

private theorem retagMemberEval_lift {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (i : κ) :
    (retagMemberEval Q₀ hcutoff Y hPO' E_ctx idx Ev_e i).lift = (Ev_e i).lift := by
  cases idx <;> rfl

private theorem retagMemberEval_bg {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (i : κ) (hbg : ChartFrameBackgroundEvaluation E Q₀.regular (Ev_e i)) :
    ChartFrameBackgroundEvaluation E Q₀.regular
      (retagMemberEval Q₀ hcutoff Y hPO' E_ctx idx Ev_e i) := by
  cases idx <;> exact hbg

private theorem retagMemberBounds_cc {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (D_e : DifferentiatedPacketBounds (A.weaken hPO' rfl) Ev_e)
    (hcc : NumericalChartFrameCrossControl (A.weaken hPO' rfl) D_e) :
    NumericalChartFrameCrossControl (A.weaken hPO' rfl)
      (retagMemberBounds Q₀ hcutoff Y hPO' E_ctx idx Ev_e D_e) := by
  cases idx with
  | none =>
    exact retagCrossControl Q₀.cutoff_values hcutoff
      (fun i c => (((E_ctx i).weaken hPO').cutoff c).lift) D_e hcc
  | some _ => exact hcc

private theorem retagMemberBounds_cut {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (D_e : DifferentiatedPacketBounds (A.weaken hPO' rfl) Ev_e)
    (hcut : ∀ src : PacketSourceIndex D_e.toUniformPacketBounds, src.term.mechanism.joinIndex = none)
    (src : PacketSourceIndex
      (retagMemberBounds Q₀ hcutoff Y hPO' E_ctx idx Ev_e D_e).toUniformPacketBounds) :
    src.term.mechanism.joinIndex = none := by
  cases idx with
  | none =>
    exact hcut (retagSourceIndex Q₀.cutoff_values hcutoff
      (fun i c => (((E_ctx i).weaken hPO').cutoff c).lift) D_e src)
  | some _ => exact hcut src

private theorem retagMemberBounds_thresh {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (D_e : DifferentiatedPacketBounds (A.weaken hPO' rfl) Ev_e) :
    (retagMemberBounds Q₀ hcutoff Y hPO' E_ctx idx Ev_e D_e).threshold = D_e.threshold := by
  cases idx <;> rfl

private theorem retagMemberBounds_const {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (D_e : DifferentiatedPacketBounds (A.weaken hPO' rfl) Ev_e) :
    (retagMemberBounds Q₀ hcutoff Y hPO' E_ctx idx Ev_e D_e).constant = D_e.constant := by
  cases idx <;> rfl

private theorem retagMemberEval_safe {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    {R' O : PacketRequest m n k b} (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β))
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (D_e : DifferentiatedPacketBounds (A.weaken hPO' rfl) Ev_e)
    (i : κ) (u : ℝ) (hs : SafeColumn (Ev_e i) D_e.threshold D_e.constant u) :
    SafeColumn (retagMemberEval Q₀ hcutoff Y hPO' E_ctx idx Ev_e i)
      (retagMemberBounds Q₀ hcutoff Y hPO' E_ctx idx Ev_e D_e).threshold
      (retagMemberBounds Q₀ hcutoff Y hPO' E_ctx idx Ev_e D_e).constant u := by
  cases idx with
  | none => exact retagSafeColumn Q₀.cutoff_values hcutoff hs
  | some _ => exact hs

private theorem retagMemberEval_keeps {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} (Y : β → FrameAtom Q₀.core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {R' O : PacketRequest m n k b} (hPO : (prepare R').Refines O)
    (hPO' : (R'.frameOverlay O).Refines O)
    {κ : Type} {A : ControlledPacketTests F b O κ}
    (E_ctx : ∀ i, PacketEvaluation Q₀.core (A.test i))
    (idx : Option (Option β)) (hidx : idx = none)
    (E_e : ∀ x : Fin (memberRecipe Q₀ Y prepare refines idx).sourceCount,
      ∀ i, PacketEvaluation
        (memberSrc Q₀ Y ((memberRecipe Q₀ Y prepare refines idx).source x)).core (A.test i))
    (hE_e : ∀ x i sign j, (E_e x i).lift sign j = (E_ctx i).lift sign j)
    (Ev_e : ∀ i, PacketEvaluation (memberAtom Q₀ Y idx).core ((A.weaken hPO' rfl).test i))
    (i : κ) (c : (memberAtom Q₀ Y idx).core.Cutoff) :
    ((retagMemberEval Q₀ hcutoff Y hPO' E_ctx idx Ev_e i).cutoff c).lift =
      (((memberRecipe Q₀ Y prepare refines idx).target R' O hPO (A.test i) (E_ctx i)
        (fun x => E_e x i) (fun x => hE_e x i)).cutoff c).lift := by
  subst hidx
  rfl

/-- Complete proof of `chartFrameLibrary_estimates` given cutoff tag/domain coverage `hcutoff`
on `Q₀.core.cutoff` alongside `Q₀.cutoff_values`. -/
theorem chartFrameLibrary_estimates_of_cutoff_tags {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)} (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcutoff : ∀ c (t : OneRateLayers.FlagLift F), ∃ r, (Q₀.core.cutoff c).tag r = t ∧
      ∀ s, (Q₀.core.cutoff c).domain s ⊆ (Q₀.core.cutoff c).domain r)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (M : ∀ o : Option β,
      ChartFrameMember E Q₀.regular (Option.elim o (FrameAtom.context Q₀.core) Y).core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (hprepare : ∀ o R, ((M o).data.plan R).working.Refines (prepare R))
    (s : ℕ) (index : Fin s → Option (Option β)) :
    RecipeOverlayFrameEstimates Q₀.data
      (fun o : Option β => chartFrameSource E Q₀.regular
        (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines s
      (fun e => Option.elim (index e) (FrameAtom.context Q₀.core)
        (fun o : Option β => (chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)).toFrameAtom))
      (fun e => SeedRecipe.withContext
        (SeedRecipe.context (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines none)
        (fun o => SeedRecipe.base (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines o) (index e))
      (fun e => Option.elim (index e) (M none).growthBound (fun o => (M o).growthBound))
      (fun e => index e = none) := by
  intro R' O hPO _ κ A E_ctx E₀ hGood hE₀
  have hRO : R'.Refines O := (refines R').trans hPO
  have hPO' : (R'.frameOverlay O).Refines O := PacketRequest.frameOverlay_refines_right hRO
  let A_P := A.weaken hPO' rfl
  let Ev_seed : ∀ e i, PacketEvaluation (memberAtom Q₀ Y (index e)).core (A_P.test i) :=
    fun e => seedEvalA Q₀ Y prepare refines hPO' (index e) (E₀ e)
  have hcert : ∀ e, NumericalChartFrameColumnCertificate A_P (Ev_seed e)
      (fun _ Ev' => ChartFrameBackgroundEvaluation E Q₀.regular Ev') :=
    fun e => seedEvalA_cert Q₀ Y M prepare refines hprepare hPO hPO' A (index e) (E₀ e) (hGood e)
  obtain ⟨Ev', D, H, hlift, hgood, hcc, hcut, Hc, Ht, Hready, Hsafe⟩ :=
    exists_common_columns_of_numerical_certificates A_P Ev_seed
      (fun _ _ Ev' => ChartFrameBackgroundEvaluation E Q₀.regular Ev') hcert
  let EvFinal : ∀ e i, PacketEvaluation (memberAtom Q₀ Y (index e)).core (A_P.test i) :=
    fun e => retagMemberEval Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e)
  let DFinal : ∀ e, DifferentiatedPacketBounds A_P (EvFinal e) :=
    fun e => retagMemberBounds Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e) (D e)
  have hFinal_cc : ∀ e, NumericalChartFrameCrossControl A_P (DFinal e) :=
    fun e => retagMemberBounds_cc Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e) (D e) (hcc e)
  have hFinal_cut : ∀ e (src : PacketSourceIndex (DFinal e).toUniformPacketBounds),
      src.term.mechanism.joinIndex = none :=
    fun e => retagMemberBounds_cut Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e) (D e) (hcut e)
  refine ⟨{
    evaluation := EvFinal
    same_lifts := fun e i sign j => by
      have hl1 := congrFun (congrFun
        (retagMemberEval_lift Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e) i) sign) j
      have hl2 := congrFun (congrFun (hlift e i) sign) j
      exact (hl1.trans hl2).trans
        (seedEvalA_lift Q₀ Y prepare refines hPO hPO' E_ctx (index e) (E₀ e) (hE₀ e) i sign j)
    good_evaluation := fun _ _ => trivial
    growthBound := fun e => Option.elim (index e) (M none).growthBound (fun o => (M o).growthBound)
    growth := fun e L hL =>
      memberGrowth Q₀ Y M hprepare hPO hPO' A (index e) (EvFinal e)
        (fun i => RequestBoundsRestriction.chartRooms_weaken hPO'        (memberRooms Q₀ Y prepare refines A (index e) (E₀ e) (hGood e) i))
        (fun i => retagMemberEval_bg Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e) i (hgood e i))
        (.of_bounds (DFinal e).toUniformPacketBounds) L hL
    bounds := DFinal
    commonThreshold := H
    common_threshold_expressions := Hc
    common_comparisons_diverge := Ht
    bounds_ready := fun e i u hu => by
      rw [retagMemberBounds_thresh Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e) (D e)]
      exact Hready e i u hu
    crossJoinWeight := fun _ _ => 0
    crossJoinWeight_nonnegative := fun _ _ => le_rfl
    cross_loss := fun e e' =>
      numericalCrossLossEvent_of_cutoff A_P (DFinal e) (DFinal e')
        (hFinal_cc e).2 (hFinal_cc e').1 (DFinal e').sourceLossEvent (hFinal_cut e')
    cross_join_room := fun _ e' src j hj =>
      absurd (hj.symm.trans (hFinal_cut e' src)) (Option.some_ne_none j)
    common_join_room := ⟨0, le_rfl, fun _ _ => le_rfl, fun e' src j hj =>
      absurd (hj.symm.trans (hFinal_cut e' src)) (Option.some_ne_none j)⟩
    common_safe_columns := fun i a ha hready => by
      obtain ⟨u, hu, hs⟩ := Hsafe i a ha hready
      exact ⟨u, hu, fun e =>
        retagMemberEval_safe Q₀ hcutoff Y hPO' E_ctx (index e) (Ev' e) (D e) i u (hs e)⟩
  }, fun _ => rfl, fun e he i c =>
    retagMemberEval_keeps Q₀ hcutoff Y prepare refines hPO hPO' E_ctx
      (index e) he (E₀ e) (hE₀ e) (Ev' e) i c⟩

end ChartFrameLibraryVerification

/- Proof sketch. `RecipeOverlayFrameEstimates` and `SeedRecipe.target` read the frame overlay
`R'.frameOverlay O`.
Fix `R'`, a planned context request `O` with `prepare R' ⊑ O`, a family `A` of `O` and the seeds. Write
`P := R'.frameOverlay O` and `W o := ((M o).data.plan R').working`; `hprepare` and `refines` give
`W o ⊑ prepare R' ⊑ O` and `R' ⊑ W o`.
- Growth: member `o` grows on families of every request of jet order at least
  `(M o).growthJetOrder ≤ (W o).jetOrder ≤ (prepare R').jetOrder ≤ O.jetOrder = P.jetOrder`, so
  `(M o).growth` applies on the family weakened to `P` (growth demands from `Refines.growthDemand`),
  at `(M o).growthBound`; the context recipe's source is `none`. Side weight likewise:
  `(M o).growthSideWeight ≤ (W o).minimumSideWeight ≤ (prepare R').minimumSideWeight ≤
  O.minimumSideWeight = P.minimumSideWeight` (`Refines`, `frameOverlay_refines_right`). The chart rooms of
  every test of the family come from the seed condition of the member's source (`chartFrameSource`,
  FlagCalculus/FramePackage.lean: `Good` is a chart-frame background evaluation with the chart rooms).
- (iii) Per-member numerical certificates: `(M o).columnStructure R' O (hprepare o R' |>.trans hPO) A`
  on the family weakened to `(W o).frameOverlay O`, then restricted to `P` by `frameOverlay_mono_left O
  (refines' : R' ⊑ W o)` (Taylor order `O`'s on both: `rfl`): evaluations by `PacketEvaluation.weaken`,
  bounds by the request-bound restriction (FramePolynomial/RequestBoundsRestriction.lean: the same
  sources with their mechanisms, active sets, costs, thresholds, normalizations and numerical event),
  the numerical entering event and the scalar control of the restricted bounds from those of the
  original ones at the same points, sweeps and pre-start safety on the same tests.
- (iv) The cross clause for every ordered pair `(e, e')`: the bounds of `e'` have only cutoff sources
  (the certificates' cutoff fact, retained by `exists_common_columns_of_numerical_certificates`), so
  `numericalCrossLossEvent_of_cutoff` (NumericalColumn/CrossLossEvent.lean) with the scalar control of
  `e`, the numerical entering event of `e'` and `(bounds e').sourceLossEvent` gives the numerical
  cross-loss event of `e` at the sources of `e'` at join weight `0`. Take `crossJoinWeight e e' := 0` and
  common weight `w := 0`: `cross_join_room` and `common_join_room` follow because a join index cannot be
  both `none` and `some j`. Retain the same bounds and source decompositions; no contour or join epsilon
  changes.
- (v) The common threshold and the common safe columns: `exists_common_columns_of_numerical_certificates`
  (NumericalColumn/CommonColumns.lean) on the family weakened to `P`.
- (vi) The context members (`index e = none`) keep the cutoff branches of the given context evaluation `E`
  (`RecipeOverlayFrameEstimates`' last conjunct): re-tag the cutoffs of a context member's re-evaluation
  to the lifts of `E`, each on a representative with the largest domain (`ChartFramePacket.cutoff_tags`
  of `Q₀`); the cutoff values do not depend on the representative (`cutoff_values`), so the bounds, their
  numerical control and the safe columns carry over with the same sources and thresholds.
Source: `02-flags.tex:842–880`; `03-separation.tex:93–103,149–204`; `04-calculus.tex:95–127,280–313`. -/
/-- **Joint estimates of the chart-frame library**: for library members (the context `none` and the
packets `Y x`) whose planned working requests are refined by the preparation, every finite tuple of
base packets and the context has joint frame estimates at the overlays of the context's planned
requests, at the members' growth constants.
Source: `02-flags.tex:842–880`; `03-separation.tex:93–103,149–204`; `04-calculus.tex:95–127,280–313`. -/
theorem chartFrameLibrary_estimates {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)} (Q₀ : ChartFramePacket A₀ word₀ E V)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (M : ∀ o : Option β,
      ChartFrameMember E Q₀.regular (Option.elim o (FrameAtom.context Q₀.core) Y).core)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (hprepare : ∀ o R, ((M o).data.plan R).working.Refines (prepare R))
    (s : ℕ) (index : Fin s → Option (Option β)) :
    RecipeOverlayFrameEstimates Q₀.data
      (fun o : Option β => chartFrameSource E Q₀.regular
        (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines s
      (fun e => Option.elim (index e) (FrameAtom.context Q₀.core)
        (fun o : Option β => (chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)).toFrameAtom))
      (fun e => SeedRecipe.withContext
        (SeedRecipe.context (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines none)
        (fun o => SeedRecipe.base (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y)) prepare refines o) (index e))
      (fun e => Option.elim (index e) (M none).growthBound (fun o => (M o).growthBound))
      (fun e => index e = none) :=
  ChartFrameLibraryVerification.chartFrameLibrary_estimates_of_cutoff_tags Q₀ Q₀.cutoff_tags Y M
    prepare refines hprepare s index

end Hilbert16.Blueprint
