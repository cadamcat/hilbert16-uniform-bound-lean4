import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.SectionAnswers
import Hilbert16.CleanRoom.SectionRoomFits
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionTest
/-! # Coherence on the zero section

A plan of the section core gives an old plan of the thickened request: its working request is the
thickening of the working request in the room of the thickened request, with the same comparisons
and truncations. A family of the working request is a family of the pulled-back old working request
and pushes to the old one; its evaluations push with the old cutoffs read on the empty domain, and
its jet equivalences push. A pulled atom of the section has the germ of the old atom at the section
of the input, composed with the section; the visible cutoff has one value for every representative.
Thickening is injective, so the coherence of one old plan at two thickened requests gives the
coherence of every plan of the section core at the two requests.
Source: `04-calculus.tex:95–109,223–241,663–694,927–939,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-! ### Thickening is injective -/

theorem thickenOrdinaryRoom_injective : Function.Injective (thickenOrdinaryRoom (n := n)) := by
  intro O O' h
  have hs : O.slack = O'.slack := by
    have h' := congrArg OrdinaryRoom.slack h
    exact h'
  have hsm : O.smaller = O'.smaller := by
    rw [← pullback_thicken_smaller O, ← pullback_thicken_smaller O', h]
  have hl : O.larger = O'.larger := by
    rw [← pullback_thicken_larger O, ← pullback_thicken_larger O', h]
  cases O
  cases O'
  simp only at hs hsm hl
  subst hs hsm hl
  rfl

theorem thickenPacketRequest_injective :
    Function.Injective (thickenPacketRequest (m := m) (n := n) (k := k)) := by
  intro R R' h
  obtain ⟨l, j, u, w, wp, e, ep, d, dp, t, no, jo, ta, bs, bp, ab, sf, sp, cw, cp, o, rq⟩ := R
  obtain ⟨l', j', u', w', wp', e', ep', d', dp', t', no', jo', ta', bs', bp', ab', sf', sp', cw', cp', o', rq'⟩ := R'
  have h1 : l = l' := congrArg PacketRequest.labels h
  have h2 : j = j' := congrArg PacketRequest.retainedJoins h
  have h3 : u = u' := congrArg PacketRequest.domainUses h
  have h4 : w = w' := congrArg PacketRequest.minimumSideWeight h
  have h5 : e = e' := congrArg PacketRequest.maximumJoinEpsilon h
  have h6 : t = t' := congrArg PacketRequest.transitions h
  have h7 : no = no' := congrArg PacketRequest.normalizations h
  have h8 : jo = jo' := congrArg PacketRequest.jetOrder h
  have h9 : ta = ta' := congrArg PacketRequest.taylorOrder h
  have h10 : bs = bs' := congrArg PacketRequest.backstep h
  have h11 : ab = ab' := congrArg PacketRequest.angularBufferPowers h
  have h12 : sf = sf' := congrArg PacketRequest.safeIntervalLength h
  have h13 : cw = cw' := congrArg PacketRequest.collarWindowConstant h
  have hd0 : d.map ⟨embedZeroSectionWord n k, embedZeroSectionWord_injective n k⟩ =
      d'.map ⟨embedZeroSectionWord n k, embedZeroSectionWord_injective n k⟩ :=
    congrArg PacketRequest.derivatives h
  have h14 : d = d' := Finset.map_injective _ hd0
  have h15 : o = o' := thickenOrdinaryRoom_injective (congrArg PacketRequest.ordinary h)
  have hr0 : rq.map (complexOrdinaryProjection n ⁻¹' ·) = rq'.map (complexOrdinaryProjection n ⁻¹' ·) :=
    congrArg PacketRequest.ordinaryDomainRequirements h
  have hinj : Function.Injective fun U : Set (ComplexSpace n) => complexOrdinaryProjection n ⁻¹' U := by
    intro U U' hU
    rw [← section_preimage_projection U, ← section_preimage_projection U']
    exact congrArg _ hU
  have h16 : rq = rq' := List.map_injective_iff.mpr hinj hr0
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rfl

/-! ### Old plans of thickened requests -/

/-- The same finite child set, read on the old tree. -/
def thickenPrefixTruncation {T : PacketTree m (n + 1) 0} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (P : PrefixTruncation (pullbackTree T) sign j α M) : PrefixTruncation T sign j α M where
  cutoff := P.cutoff
  deeper := P.deeper
  terms := P.terms
  exact_terms a := by simpa [pullbackTree] using P.exact_terms a

/-- The thickening of a request in a thickened room. -/
abbrev liftWorking (Q : PacketRequest m n k (0 : Space n)) (O : OrdinaryRoom n 0) :
    PacketRequest m (n + 1) k (0 : Space (n + 1)) :=
  (thickenPacketRequest Q).withRoom (thickenOrdinaryRoom O)

theorem thicken_refines {R Q : PacketRequest m n k (0 : Space n)} (h : R.Refines Q) :
    (thickenPacketRequest R).Refines (liftWorking Q R.ordinary) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, h14⟩ := h
  refine ⟨h1, h2, Finset.map_subset_map.mpr h3, h4, h5, h6, h7, h8, h9, h10, h11, subset_rfl, subset_rfl,
    fun U hU => ?_⟩
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
  exact List.mem_map_of_mem (h14 V hV)

theorem _root_.Hilbert16.Blueprint.PlannedPacketRequest.larger_subset {C : PacketCore Tag F n (0 : Space n)} {R : PacketRequest m n k (0 : Space n)}
    (P : PlannedPacketRequest C R) : P.working.ordinary.larger ⊆ R.ordinary.larger := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := P.refines
  exact h

variable {K : PacketCore Tag F (n + 1) 0}

/-- The old plan of a thickened request from a plan of the section core. -/
def thickPlan {R : PacketRequest m n k (0 : Space n)} (P : PlannedPacketRequest (sectionCore K) R) :
    PlannedPacketRequest K (thickenPacketRequest R) where
  working := liftWorking P.working R.ordinary
  refines := thicken_refines P.refines
  comparisons := P.comparisons
  comparisons_clockFree := P.comparisons_clockFree
  buffer_requests := P.buffer_requests
  safe_interval := P.safe_interval
  collar_window := P.collar_window
  truncation t ht := thickenPrefixTruncation (T := K.tree) (P.truncation t ht)
  truncation_terms t ht := P.truncation_terms t ht
  child_use t ht a ha := P.child_use t ht a ha
  backgroundTruncation l sign j t ht matchAt :=
    thickenPrefixTruncation (T := (K.backgroundAtlas l).tree) (P.backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms l sign j t ht matchAt := P.backgroundTruncation_terms l sign j t ht matchAt
  background_child_use l sign j t ht matchAt a ha := P.background_child_use l sign j t ht matchAt a ha

/-! ### Families and evaluations -/

section Push

variable {Q : PacketRequest m n k (0 : Space n)} {O : OrdinaryRoom n 0}

/-- A test of a request as a test of the pulled-back thickening in a larger room. -/
def _root_.Hilbert16.Blueprint.PacketTest.retype (T : PacketTest F n (0 : Space n) Q) (h : Q.ordinary.larger ⊆ O.larger) :
    PacketTest F n (0 : Space n) (pullbackPacketRequest (liftWorking Q O)) :=
  { T with
    full_ordinary_range := fun sign j z hz hre => by
      obtain ⟨hdom, hval⟩ := T.full_ordinary_range sign j z hz hre
      refine ⟨hdom, ?_⟩
      change T.ordinary.value z ∈ (pullbackOrdinaryRoom (thickenOrdinaryRoom O)).larger
      rw [pullback_thicken_larger]
      exact h hval }

/-- A family of a request as a family of the pulled-back thickening in a larger room. -/
def _root_.Hilbert16.Blueprint.ControlledPacketTests.retype {ι : Type} (A : ControlledPacketTests F (0 : Space n) Q ι)
    (h : Q.ordinary.larger ⊆ O.larger) :
    ControlledPacketTests F (0 : Space n) (pullbackPacketRequest (liftWorking Q O)) ι :=
  { A with test := fun i => (A.test i).retype h }

/-- The thickened family. -/
abbrev thickenFamily {ι : Type} (A : ControlledPacketTests F (0 : Space n) Q ι) (h : Q.ordinary.larger ⊆ O.larger) :
    ControlledPacketTests F (0 : Space (n + 1)) (liftWorking Q O) ι :=
  pushControlledTests (A.retype h)

theorem thickenFamily_input {ι : Type} (A : ControlledPacketTests F (0 : Space n) Q ι) (h : Q.ordinary.larger ⊆ O.larger)
    (i : ι) (z : ℂ) : ((thickenFamily A h).test i).input z = complexZeroSection n k ((A.test i).input z) :=
  sectionPacketTest_input ((A.test i).retype h) z

/-- An evaluation of the section core along a test, with the old cutoffs read on the empty domain, pushed to the old
core along the thickened test. -/
def pushEvaluation {T : PacketTest F n (0 : Space n) Q} (h : Q.ordinary.larger ⊆ O.larger)
    (E : PacketEvaluation (sectionCore K) T) : PacketEvaluation K (sectionPacketTest (T.retype h)) :=
  pushPacketEvaluation (C := K) (W := liftWorking Q O) (T := T.retype h)
    { E with
      cutoffDomain := fun _ => ∅
      cutoff := fun c =>
        { lift := (E.cutoff c).lift
          jet := fun _ _ => 0
          locally_represented := fun _ hz => hz.elim } }

/-- The current background and the zero-prefix background raw of a pushed evaluation have the same jets. -/
theorem push_background_zero_jet {D D' : Set ℂ} {base : ℂ → ComplexSpace (n + k)}
    {input : ℂ → ComplexSpace ((n + 1) + k)} (hin : input = fun z => complexZeroSection n k (base z))
    (sign : Bool) (j l : Fin m)
    (Eb : LiftedEvaluation ((K.background sign j l).linearPullback (complexZeroSection n k)) D base)
    (Er : LiftedEvaluation (((K.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩).linearPullback (complexZeroSection n k))
      D' base)
    (hlift : Eb.lift = Er.lift) {z : ℂ} (hz : z ∈ D) (hz' : z ∈ D') (word : List (ComplexDerivativeSlot ((n + 1) + k))) :
    (pushSectionLiftedEvaluation hin Er).jet word z = (pushSectionLiftedEvaluation hin Eb).jet word z := by
  have hRaw := pushSectionLiftedEvaluation_jet hin Er word z
  have hBack := pushSectionLiftedEvaluation_jet hin Eb word z
  have hbase : K.background sign j l = (K.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩ :=
    K.background_raw_identity sign j l
  have hlift' : Eb.lift = (castLiftedEvaluation
      (congrArg (LiftedFunction.linearPullback (complexZeroSection n k)) hbase.symm) Er).lift := by
    rw [castLiftedEvaluation_lift]
    exact hlift
  have hagree := pushJet_agree_domains Eb
    (castLiftedEvaluation (congrArg (LiftedFunction.linearPullback (complexZeroSection n k)) hbase.symm) Er)
    hlift' word hz hz'
  rw [pushJet_cast hbase.symm Er word z] at hagree
  exact (hRaw.trans hagree.symm).trans hBack.symm

/-- A flag atom evaluation of the section core along a test, with the old cutoffs read on the empty domain, pushed to
the old core along the thickened test. -/
def pushFlagAtoms {T : PacketTest F n (0 : Space n) Q} (h : Q.ordinary.larger ⊆ O.larger)
    (E : PacketFlagAtomEvaluation (sectionCore K) T) : PacketFlagAtomEvaluation K (sectionPacketTest (T.retype h)) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore K).background sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from
        E.background sign j l)
  logarithm sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore K).logarithm sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from
        E.logarithm sign j l)
  background_lift sign j l := E.background_lift sign j l
  logarithm_lift sign j l := E.logarithm_lift sign j l
  background_identity sign j l z hz := by
    have h' := pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore K).background sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from
        E.background sign j l) [] hz
    simp only [List.map_nil] at h'
    rw [h']
    exact E.background_identity sign j l z hz
  logarithm_identity sign j l z hz := by
    have h' := pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore K).logarithm sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from
        E.logarithm sign j l) [] hz
    simp only [List.map_nil] at h'
    rw [h']
    exact E.logarithm_identity sign j l z hz
  cutoffDomain _ := ∅
  cutoff c :=
    { lift := (E.cutoff c).lift
      jet := fun _ _ => 0
      locally_represented := fun _ hz => hz.elim }
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation (((pullbackCore K).backgroundAtlas l).raw sign α) (E.backgroundRawDomain l sign α)
          (T.retype h).input from E.backgroundRaw l sign α)
  backgroundRaw_lift l sign j α := E.backgroundRaw_lift l sign j α
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift l sign ν := E.backgroundRaw_terminal_lift l sign ν
  background_zero_prefix l sign j := E.background_zero_prefix l sign j
  background_zero_value l sign j word z hz :=
    push_background_zero_jet (funext (sectionPacketTest_input (T.retype h))) sign j l
      (E.background sign j l) (E.backgroundRaw l sign ⟨j.castSucc, 0⟩)
      ((E.background_lift sign j l).trans (E.backgroundRaw_lift l sign j (0 : Space j.val)).symm) hz
      (E.background_zero_prefix l sign j hz) word

end Push

/-! ### Germs and jets -/

/-- A representative of a pulled function at a point gives one of the old function at the section of the point. -/
def pushRepresentative {g : LiftedFunction Tag ((n + 1) + k)} {lift : Tag} {x : ComplexSpace (n + k)}
    {y : ComplexSpace ((n + 1) + k)} (hy : y = complexZeroSection n k x)
    (r : RepresentativeAt (g.linearPullback (complexZeroSection n k)) lift x) : RepresentativeAt g lift y where
  representative := r.representative
  contains := by
    rw [hy]
    exact r.contains
  same_lift := r.same_lift

theorem germ_pull (g : LiftedFunction Tag ((n + 1) + k)) {x : ComplexSpace (n + k)} {ρ ρ' : g.Representative}
    (h : g.value ρ =ᶠ[𝓝 (complexZeroSection n k x)] g.value ρ') :
    (g.linearPullback (complexZeroSection n k)).value ρ =ᶠ[𝓝 x]
      (g.linearPullback (complexZeroSection n k)).value ρ' :=
  h.comp_tendsto ((complexZeroSection n k).continuous.tendsto x)

theorem germ_pull_at (g : LiftedFunction Tag ((n + 1) + k)) {x : ComplexSpace (n + k)} {y : ComplexSpace ((n + 1) + k)}
    (hy : y = complexZeroSection n k x) {ρ ρ' : g.Representative} (h : g.value ρ =ᶠ[𝓝 y] g.value ρ') :
    (g.linearPullback (complexZeroSection n k)).value ρ =ᶠ[𝓝 x]
      (g.linearPullback (complexZeroSection n k)).value ρ' := by
  subst hy
  exact germ_pull g h

theorem testsJet_push {W W' : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {T : PacketTest F n (0 : Space n) (pullbackPacketRequest W)} {T' : PacketTest F n (0 : Space n) (pullbackPacketRequest W')}
    {order : ℕ} {z : ℂ} (h : TestsJetEquivalent order T T' z) :
    TestsJetEquivalent order (sectionPacketTest T) (sectionPacketTest T') z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun a ha i => ?_⟩
  · change complexOrdinarySection n (T.ordinary.value z) = complexOrdinarySection n (T'.ordinary.value z)
    rw [h2]
  · refine Fin.lastCases ?_ (fun c => ?_) i
    · change realJet a (fun u => ((thickenOrdinaryTest T.ordinary).real_reference u (Fin.last n) : ℂ)) z.re =
        realJet a (fun u => ((thickenOrdinaryTest T'.ordinary).real_reference u (Fin.last n) : ℂ)) z.re
      rw [thickenOrdinary_realJet_last, thickenOrdinary_realJet_last]
    · change realJet a (fun u => ((thickenOrdinaryTest T.ordinary).real_reference u c.castSucc : ℂ)) z.re =
        realJet a (fun u => ((thickenOrdinaryTest T'.ordinary).real_reference u c.castSucc : ℂ)) z.re
      rw [thickenOrdinary_realJet_cast, thickenOrdinary_realJet_cast]
      exact h3 a ha c

/-! ### Coherence of a pair of plans -/

/-- The coherence of a core at two planned requests. -/
def PairCoherent {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) {R R' : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (P' : PlannedPacketRequest C R') : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b P.working ι) (A' : ControlledPacketTests F b P'.working ι')
    (E : ∀ i, PacketEvaluation C (A.test i)) (E' : ∀ i, PacketEvaluation C (A'.test i)),
    A.Covers P.comparisons → A'.Covers P'.comparisons →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketAtom C),
      order ≤ P.working.jetOrder → order ≤ P'.working.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

/-- The flag coherence of a core at two planned requests. -/
def PairFlagCoherent {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) {R R' : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (P' : PlannedPacketRequest C R') : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b P.working ι) (A' : ControlledPacketTests F b P'.working ι')
    (E : ∀ i, PacketFlagAtomEvaluation C (A.test i)) (E' : ∀ i, PacketFlagAtomEvaluation C (A'.test i)),
    A.Covers P.comparisons → A'.Covers P'.comparisons →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketFlagAtom C),
      order ≤ P.working.jetOrder → order ≤ P'.working.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

theorem pairCoherent_of_eq {b : Space n} {C : PacketCore Tag F n b} {order : ℕ}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (h : PacketCoherence C order plan)
    {X X' : PacketRequest m n k b} {P : PlannedPacketRequest C X} {P' : PlannedPacketRequest C X'}
    (e : plan X = P) (e' : plan X' = P') : PairCoherent C order P P' ∧ PairFlagCoherent C order P P' := by
  subst e
  subst e'
  exact ⟨h.identifies X X', h.identifies_flag X X'⟩

/-- The coherence of the old thickened plans at two requests gives that of the plans of the section core. -/
theorem pairCoherent_section {order : ℕ} {R R' : PacketRequest m n k (0 : Space n)}
    {P : PlannedPacketRequest (sectionCore K) R} {P' : PlannedPacketRequest (sectionCore K) R'}
    (h : PairCoherent K order (thickPlan P) (thickPlan P')) : PairCoherent (sectionCore K) order P P' := by
  intro ι ι' A A' E E' hc hc'
  obtain ⟨H, H', hH, hH', hold⟩ := h ι ι' (thickenFamily A P.larger_subset) (thickenFamily A' P'.larger_subset)
    (fun i => pushEvaluation P.larger_subset (E i)) (fun i => pushEvaluation P'.larger_subset (E' i)) hc hc'
  refine ⟨H, H', hH, hH', fun i i' z a ho ho' hz hz' hjet hlift hd hd' hr hr' r r' => ?_⟩
  have hin := thickenFamily_input A P.larger_subset i z
  have hin' := thickenFamily_input A' P'.larger_subset i' z
  have hjet' := testsJet_push (W := liftWorking P.working R.ordinary) (W' := liftWorking P'.working R'.ordinary)
    (T := (A.test i).retype P.larger_subset) (T' := (A'.test i').retype P'.larger_subset) hjet
  cases a with
  | raw sign α =>
    have hg := hold i i' z (.raw sign α) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pushRepresentative hin r) (pushRepresentative hin' r')
    exact germ_pull_at (K.raw sign α) hin hg
  | backgroundRaw l sign α =>
    have hg := hold i i' z (.backgroundRaw l sign α) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pushRepresentative hin r) (pushRepresentative hin' r')
    exact germ_pull_at ((K.backgroundAtlas l).raw sign α) hin hg
  | background sign j l =>
    have hg := hold i i' z (.background sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pushRepresentative hin r) (pushRepresentative hin' r')
    exact germ_pull_at (K.background sign j l) hin hg
  | logarithm sign j l =>
    have hg := hold i i' z (.logarithm sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pushRepresentative hin r) (pushRepresentative hin' r')
    exact germ_pull_at (K.logarithm sign j l) hin hg
  | cutoff c => exact Filter.EventuallyEq.rfl

/-- The flag coherence of the old thickened plans at two requests gives that of the plans of the section core. -/
theorem pairFlagCoherent_section {order : ℕ} {R R' : PacketRequest m n k (0 : Space n)}
    {P : PlannedPacketRequest (sectionCore K) R} {P' : PlannedPacketRequest (sectionCore K) R'}
    (h : PairFlagCoherent K order (thickPlan P) (thickPlan P')) : PairFlagCoherent (sectionCore K) order P P' := by
  intro ι ι' A A' E E' hc hc'
  obtain ⟨H, H', hH, hH', hold⟩ := h ι ι' (thickenFamily A P.larger_subset) (thickenFamily A' P'.larger_subset)
    (fun i => pushFlagAtoms P.larger_subset (E i)) (fun i => pushFlagAtoms P'.larger_subset (E' i)) hc hc'
  refine ⟨H, H', hH, hH', fun i i' z a ho ho' hz hz' hjet hlift hd hd' hr hr' r r' => ?_⟩
  have hin := thickenFamily_input A P.larger_subset i z
  have hin' := thickenFamily_input A' P'.larger_subset i' z
  have hjet' := testsJet_push (W := liftWorking P.working R.ordinary) (W' := liftWorking P'.working R'.ordinary)
    (T := (A.test i).retype P.larger_subset) (T' := (A'.test i').retype P'.larger_subset) hjet
  cases a with
  | backgroundRaw l sign α =>
    have hg := hold i i' z (.backgroundRaw l sign α) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pushRepresentative hin r) (pushRepresentative hin' r')
    exact germ_pull_at ((K.backgroundAtlas l).raw sign α) hin hg
  | background sign j l =>
    have hg := hold i i' z (.background sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pushRepresentative hin r) (pushRepresentative hin' r')
    exact germ_pull_at (K.background sign j l) hin hg
  | logarithm sign j l =>
    have hg := hold i i' z (.logarithm sign j l) ho ho' hz hz' hjet' hlift hd hd' hr hr'
      (pushRepresentative hin r) (pushRepresentative hin' r')
    exact germ_pull_at (K.logarithm sign j l) hin hg
  | cutoff c => exact Filter.EventuallyEq.rfl

/-! ### Coherence -/

/-- The coherence of a core at one order holds for its zero section at the same order. -/
theorem coherence_section {order : ℕ}
    (hK : ∀ plan : ∀ R : PacketRequest m (n + 1) k (0 : Space (n + 1)), PlannedPacketRequest K R,
      PacketCoherence K order plan) :
    ∀ plan : ∀ R : PacketRequest m n k (0 : Space n), PlannedPacketRequest (sectionCore K) R,
      PacketCoherence (sectionCore K) order plan := by
  classical
  intro plan
  have pair : ∀ R R' : PacketRequest m n k (0 : Space n),
      PairCoherent (sectionCore K) order (plan R) (plan R') ∧
        PairFlagCoherent (sectionCore K) order (plan R) (plan R') := by
    intro R R'
    let base : ∀ X : PacketRequest m (n + 1) k (0 : Space (n + 1)), PlannedPacketRequest K X :=
      fun X => (initialSourcePlan K X).choose
    let old : ∀ X : PacketRequest m (n + 1) k (0 : Space (n + 1)), PlannedPacketRequest K X := fun X =>
      if h1 : X = thickenPacketRequest R then h1 ▸ thickPlan (plan R)
      else if h2 : X = thickenPacketRequest R' then h2 ▸ thickPlan (plan R') else base X
    have e1 : old (thickenPacketRequest R) = thickPlan (plan R) := by
      simp only [old, dif_pos]
    have e2 : old (thickenPacketRequest R') = thickPlan (plan R') := by
      by_cases hRR : R' = R
      · subst hRR
        exact e1
      · have hne : thickenPacketRequest R' ≠ thickenPacketRequest R := fun e =>
          hRR (thickenPacketRequest_injective e)
        simp only [old, dif_neg hne, dif_pos]
    obtain ⟨hc, hf⟩ := pairCoherent_of_eq (hK old) e1 e2
    exact ⟨pairCoherent_section hc, pairFlagCoherent_section hf⟩
  exact ⟨fun R R' => (pair R R').1, fun R R' => (pair R R').2⟩

/-- A coherent core has a coherent zero section. -/
theorem coherent_section (h : JointGrowth.Coherent K) : JointGrowth.Coherent (sectionCore K) := by
  obtain ⟨order, hK⟩ := h
  exact ⟨order, coherence_section hK⟩

#print axioms thickenPacketRequest_injective
#print axioms thickPlan
#print axioms pushEvaluation
#print axioms pushFlagAtoms
#print axioms pairCoherent_section
#print axioms pairFlagCoherent_section
#print axioms coherence_section
#print axioms coherent_section

end Hilbert16.CleanRoom.SectionLaw
