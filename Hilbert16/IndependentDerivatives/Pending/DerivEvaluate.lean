import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.Pending.DerivEvaluation
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedEvaluation
/-!
# Evaluations of the derivative core

Along a test of the prepared request, the derivative core is evaluated by the
derivative tail's evaluation for its raws and by the packet's evaluation for
everything else. Source: 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The input of a test is continuous where its ordinary test and path are defined. -/
theorem deriv_input_continuousOn {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    ContinuousOn T.input (T.ordinary.domain ∩ T.path.domain) := by
  have ho := T.ordinary.holomorphic.continuousOn.mono (Set.inter_subset_left :
    T.ordinary.domain ∩ T.path.domain ⊆ T.ordinary.domain)
  have hf := T.path.freeLog_analytic.continuousOn.mono (Set.inter_subset_right :
    T.ordinary.domain ∩ T.path.domain ⊆ T.path.domain)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [PacketTest.input, Fin.append_left, Function.comp_def] using
      (continuous_apply i).comp_continuousOn ho
  · intro i
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using
      Complex.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

/-- Transport a lifted evaluation along an equality of lifted functions. -/
def LiftedEvaluation.transport {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d}
    (hgh : g = h) {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation h D input) : LiftedEvaluation g D input :=
  hgh.symm ▸ V

theorem LiftedEvaluation.transport_lift {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d}
    (hgh : g = h) {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation h D input) :
    (LiftedEvaluation.transport hgh V).lift = V.lift := by
  cases hgh
  rfl

theorem LiftedEvaluation.transport_jet {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d}
    (hgh : g = h) {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation h D input) (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (LiftedEvaluation.transport hgh V).jet word z = V.jet word z := by
  cases hgh
  rfl

/-- An open domain covering all points in the base domain where representatives
with the given lift exist. -/
def derivRawDomain (g : LiftedFunction Tag (n + k)) (lift : Tag)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) : Set ℂ :=
  ⋃ (r : { r : g.Representative // g.tag r = lift }),
    ((T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹' (g.domain r.val))

theorem isOpen_derivRawDomain (g : LiftedFunction Tag (n + k)) (lift : Tag)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    IsOpen (derivRawDomain g lift T) := by
  apply isOpen_iUnion
  intro r
  exact (deriv_input_continuousOn T).isOpen_inter_preimage
    (T.ordinary.domain_open.inter T.path.domain_open) (g.domain_open r.val)

/-- Evaluation of a lifted function on `derivRawDomain` via local coverage. -/
def derivRawEvaluation (g : LiftedFunction Tag (n + k)) (lift : Tag)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    LiftedEvaluation g (derivRawDomain g lift T) T.input := by
  refine evaluationOfLocalCoverage g (derivRawDomain g lift T) T.input lift ?_
  intro w hw
  obtain ⟨r, hw_r⟩ := Set.mem_iUnion.mp hw
  refine ⟨(T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹' (g.domain r.val), r.val, ?_, hw_r, r.property, ?_⟩
  · exact (deriv_input_continuousOn T).isOpen_inter_preimage
      (T.ordinary.domain_open.inter T.path.domain_open) (g.domain_open r.val)
  · intro z hz
    exact hz.1.2

/-- Any existing evaluation on a domain inside the base domain lands in `derivRawDomain`. -/
theorem subset_derivRawDomain {g : LiftedFunction Tag (n + k)} {lift : Tag}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : Set ℂ} (V : LiftedEvaluation g U T.input) (hlift : V.lift = lift) :
    U ∩ (T.ordinary.domain ∩ T.path.domain) ⊆ derivRawDomain g lift T := by
  intro z hz
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ := V.locally_represented z hz.1
  have htag' : g.tag r = lift := htag.trans hlift
  have hmem : z ∈ (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹' (g.domain r) :=
    ⟨hz.2, (hlocal z ⟨hzW, hz.1⟩).1⟩
  exact Set.mem_iUnion.mpr ⟨⟨r, htag'⟩, hmem⟩

/-- Room domains lie in the intersection of the ordinary and path domains. -/
theorem room_subset_domain {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain ⊆ T.ordinary.domain ∩ T.path.domain :=
  fun z hz => ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩

/-- Domain use regions lie in the intersection of the ordinary and path domains. -/
theorem region_subset_domain {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (u : PacketDomainUse m) :
    (match u.region with
      | .band => (T.geometry.room u.sign u.owner).domain
      | .collar => (T.geometry.room u.sign u.owner).collar
      | .fringe => (T.geometry.room u.sign u.owner).fringe) ⊆
      T.ordinary.domain ∩ T.path.domain := by
  intro z hz
  apply room_subset_domain T u.sign u.owner
  cases hu : u.region with
  | band => simpa only [hu] using hz
  | collar => exact (show z ∈ (T.geometry.room u.sign u.owner).collar by simpa only [hu] using hz).1
  | fringe => exact (show z ∈ (T.geometry.room u.sign u.owner).fringe by simpa only [hu] using hz).1

open private zeroOff zeroOff_jet_out from Hilbert16.OwningSymbols.Pending.DerivEvaluation

/-- For an individual evaluation, keep both lists of comparisons and start
at the working anchor or later. This is strictly after the guarded tail cut.
The family estimates use the original tests on their own backward intervals.
The total jet outside its open raw domain is extended by zero.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,356–402. -/
def derivEvaluation {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hraw : core.raw = T'.atlas.raw)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas)
    (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hfirst : core.firstBand = C.firstBand)
    (hcut : core.Cutoff = C.Cutoff) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c))
    (R O : PacketRequest m n k b) (hPO : (rootPrepare hm T' R).Refines O) (T : PacketTest F n b O)
    (E : PacketEvaluation C T) :
    PacketEvaluation core (T.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO))) where
  domain sign α :=
    (T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E).domain sign α
  domain_open sign α :=
    (T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E).domain_open sign α
  raw sign α :=
    zeroOff (LiftedEvaluation.transport (congrFun (congrFun hraw sign) α)
      ((T'.evaluate (guardedPart R) (rootTailRequest hm _) O
        ((rootPrepare_demand hm T' R).trans hPO) T E).raw sign α))
  coverageThreshold :=
    let L := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E
    ⟨(.sinceAnchor, T.workingAnchor - T.path.anchor) ::
      (L.coverageThreshold.comparisons ++ E.coverageThreshold.comparisons)⟩
  coverage_ready := by
    let L := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E
    filter_upwards [L.coverage_ready, E.coverage_ready, Filter.eventually_ge_atTop T.workingAnchor]
      with u hu hv hw
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      change T.workingAnchor - T.path.anchor ≤ u - T.path.anchor
      exact (sub_le_sub_iff_right T.path.anchor).mpr hw
    · exact (List.mem_append.mp he).elim (hu e) (hv e)
  requested_band := by
    intro sign j α hlabel z hz
    let L := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E
    have ref := PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)
    have anchor : T.workingAnchor ≤ z.re := by
      have hb := hz.2.2 _ List.mem_cons_self
      change T.workingAnchor - T.path.anchor ≤ z.re - T.path.anchor at hb
      exact (sub_le_sub_iff_right T.path.anchor).mp hb
    have strict := (sub_lt_self T.workingAnchor R.backstep_positive).trans_le anchor
    exact L.requested sign j α (Finset.mem_union_left _ (guardedPart_label hlabel))
      ⟨T.mem_ownerRegion_onTail L.room sign j .band strict
        (T.ownerRegion_weaken_subset ref sign j .band hz.1),
        strict.le, fun e he => hz.2.2 e (List.mem_cons_of_mem _ (List.mem_append_left _ he))⟩
  lift := E.lift
  root_lifts := by
    show E.lift true core.firstBand = E.lift false core.firstBand
    rw [hfirst, E.root_lifts]
  raw_lift := by
    intro sign j α
    let L := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E
    exact LiftedEvaluation.transport_lift (congrFun (congrFun hraw sign) ⟨j.castSucc, α⟩) _ |>.trans (L.lift sign j α)
  terminalLift := E.terminalLift
  raw_terminal_lift := by
    intro sign ν
    let L := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E
    exact LiftedEvaluation.transport_lift (congrFun (congrFun hraw sign) (PacketLabel.leaf m ν)) _
      |>.trans (L.terminal_lift sign ν)
  background sign j l :=
    LiftedEvaluation.transport (congrFun (congrFun (congrFun hbackground sign) j) l)
      ((E.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO))).background sign j l)
  logarithm sign j l :=
    LiftedEvaluation.transport (congrFun (congrFun (congrFun hlog sign) j) l)
      ((E.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO))).logarithm sign j l)
  background_lift sign j l :=
    LiftedEvaluation.transport_lift (congrFun (congrFun (congrFun hbackground sign) j) l) _ |>.trans
      (E.background_lift sign j l)
  logarithm_lift sign j l :=
    LiftedEvaluation.transport_lift (congrFun (congrFun (congrFun hlog sign) j) l) _ |>.trans
      (E.logarithm_lift sign j l)
  background_identity sign j l z hz :=
    (LiftedEvaluation.transport_jet (congrFun (congrFun (congrFun hbackground sign) j) l) _ [] z).trans
      ((E.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO))).background_identity sign j l z hz)
  logarithm_identity sign j l z hz :=
    (LiftedEvaluation.transport_jet (congrFun (congrFun (congrFun hlog sign) j) l) _ [] z).trans
      ((E.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO))).logarithm_identity sign j l z hz)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    LiftedEvaluation.transport (by rw [hbatlas]) (E.backgroundRaw l sign α)
  backgroundRaw_lift l sign j α :=
    LiftedEvaluation.transport_lift (by rw [hbatlas]) _ |>.trans (E.backgroundRaw_lift l sign j α)
  backgroundRaw_terminal_lift l sign ν :=
    LiftedEvaluation.transport_lift (by rw [hbatlas]) _ |>.trans
      (E.backgroundRaw_terminal_lift l sign ν)
  background_zero_prefix := (E.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO))).background_zero_prefix
  background_zero_value l sign j word z hz :=
    (LiftedEvaluation.transport_jet (by rw [hbatlas]) _ word z).trans
      (((E.weaken (PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO))).background_zero_value l sign j word z hz).trans
        (LiftedEvaluation.transport_jet (congrFun (congrFun (congrFun hbackground sign) j) l) _ word z).symm)
  requested_domains := by
    intro u hu ho
    have ref := PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)
    cases hbg : u.backgroundNode <;> simp only [hbg]
    · intro z hz
      let L := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
        ((rootPrepare_demand hm T' R).trans hPO) T E
      have hu_guarded : u ∈ (guardedPart R).domainUses :=
        mem_guardedPart.mpr ⟨hu, hbg, ho⟩
      have anchor : T.workingAnchor ≤ z.re := by
        have hb := hz.2.2 _ List.mem_cons_self
        change T.workingAnchor - T.path.anchor ≤ z.re - T.path.anchor at hb
        exact (sub_le_sub_iff_right T.path.anchor).mp hb
      have strict := (sub_lt_self T.workingAnchor R.backstep_positive).trans_le anchor
      exact L.domain_uses u hu_guarded hbg ho
        ⟨T.mem_ownerRegion_onTail L.room u.sign u.owner u.region strict
          (T.ownerRegion_weaken_subset ref u.sign u.owner u.region hz.1),
          strict.le, fun e he => hz.2.2 e (List.mem_cons_of_mem _ (List.mem_append_left _ he))⟩
    · intro z hz
      have hE := E.requested_domains u (ref.2.2.2.1 u hu) ho
      simp only [hbg] at hE
      exact hE ⟨T.ownerRegion_weaken_subset ref u.sign u.owner u.region hz.1, hz.2.1,
        fun e he => hz.2.2 e (List.mem_cons_of_mem _ (List.mem_append_right _ he))⟩
  cutoffDomain c := E.cutoffDomain (cast hcut c)
  cutoff c := LiftedEvaluation.transport (hcutoff c) (E.cutoff (cast hcut c))

/-- The derivative evaluation retains the lifted determinations of the source cutoffs.
Source: 04-calculus.tex:95–109,223–241,356–402. -/
theorem derivEvaluate_with_zero
    {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hraw : core.raw = T'.atlas.raw)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hfirst : core.firstBand = C.firstBand)
    (hcut : core.Cutoff = C.Cutoff) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c)) :
    ∃ ev, DerivEvaluateSpec hm T' core hcut ev ∧
      (∀ R O hPO T E, (ev R O hPO T E).terminalLift = E.terminalLift) ∧ DerivEvaluateDomains hm T' core ev ∧
      (∀ R O hPO T E sign α word z, z ∉ (ev R O hPO T E).domain sign α →
        ((ev R O hPO T E).raw sign α).jet word z = 0) ∧
      ∀ R O hPO T E c, ((ev R O hPO T E).cutoff c).lift = (E.cutoff (cast hcut c)).lift := by
  refine ⟨derivEvaluation hm T' core hraw hbatlas hbackground hlog hfirst hcut hcutoff, ?_,
    fun R O hPO T E => rfl, fun R O hPO T E sign α => rfl,
    fun R O hPO T E sign α word z hz => zeroOff_jet_out _ word hz,
    fun R O hPO T E c => LiftedEvaluation.transport_lift (hcutoff c) (E.cutoff (cast hcut c))⟩
  refine ⟨fun R O hPO T E => rfl, ?_, ?_, ?_, ?_⟩
  · intro R O hPO T E sign α
    have hraw_fun : core.raw sign α = T'.atlas.raw sign α := congrFun (congrFun hraw sign) α
    refine ⟨LiftedEvaluation.transport_lift hraw_fun _, ?_⟩
    intro word z hz _
    let L := T'.evaluate (guardedPart R) (rootTailRequest hm _) O
      ((rootPrepare_demand hm T' R).trans hPO) T E
    change (zeroOff (LiftedEvaluation.transport hraw_fun (L.raw sign α))).jet word z = _
    exact (ite_eq_left hz).trans (LiftedEvaluation.transport_jet hraw_fun (L.raw sign α) word z)
  · intro R O hPO T E l sign α
    refine ⟨rfl, fun word z => ?_⟩
    exact LiftedEvaluation.transport_jet (by rw [hbatlas]) (E.backgroundRaw l sign α) word z
  · intro R O hPO T E sign j l word z
    have ref := PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)
    exact ⟨LiftedEvaluation.transport_jet (congrFun (congrFun (congrFun hbackground sign) j) l)
        ((E.weaken ref).background sign j l) word z,
      LiftedEvaluation.transport_jet (congrFun (congrFun (congrFun hlog sign) j) l)
        ((E.weaken ref).logarithm sign j l) word z⟩
  · intro R O hPO T E c
    refine ⟨rfl, fun word z => ?_⟩
    exact LiftedEvaluation.transport_jet (hcutoff c) (E.cutoff (cast hcut c)) word z

/-- The derivative evaluation retains the lifted determinations of the source cutoffs.
Source: 04-calculus.tex:95–109,223–241,356–402. -/
theorem derivEvaluate_exists_with_cutoff_lifts
    {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hraw : core.raw = T'.atlas.raw)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hfirst : core.firstBand = C.firstBand)
    (hcut : core.Cutoff = C.Cutoff) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c)) :
    ∃ ev, DerivEvaluateSpec hm T' core hcut ev ∧
      (∀ R O hPO T E, (ev R O hPO T E).terminalLift = E.terminalLift) ∧ DerivEvaluateDomains hm T' core ev ∧
      ∀ R O hPO T E c, ((ev R O hPO T E).cutoff c).lift = (E.cutoff (cast hcut c)).lift := by
  obtain ⟨ev, hs, ht, hd, _, hc⟩ := derivEvaluate_with_zero hm T' core hraw hbatlas
    hbackground hlog hfirst hcut hcutoff
  exact ⟨ev, hs, ht, hd, hc⟩

/-- The derivative core has evaluations from the derivative tail and the packet.
Source: 04-calculus.tex:95–127,356–402. -/
theorem derivEvaluate_exists {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hraw : core.raw = T'.atlas.raw)
    (hbatlas : core.backgroundAtlas = C.backgroundAtlas) (hbackground : core.background = C.background)
    (hlog : core.logarithm = C.logarithm) (hfirst : core.firstBand = C.firstBand)
    (hcut : core.Cutoff = C.Cutoff) (hcutoff : ∀ c, core.cutoff c = C.cutoff (cast hcut c)) :
    ∃ ev, DerivEvaluateSpec hm T' core hcut ev ∧
      (∀ R O hPO T E, (ev R O hPO T E).terminalLift = E.terminalLift) ∧ DerivEvaluateDomains hm T' core ev := by
  obtain ⟨ev, hspec, hterm, hdom, _⟩ :=
    derivEvaluate_exists_with_cutoff_lifts hm T' core hraw hbatlas hbackground hlog hfirst hcut hcutoff
  exact ⟨ev, hspec, hterm, hdom⟩

end Hilbert16.IndependentDerivatives

